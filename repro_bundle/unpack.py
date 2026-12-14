"""Verify the frozen GtzCjs archive and prepare a new standalone Lake project.

Only the Python standard library is needed. This tool performs no network access.
"""
import argparse
import hashlib
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ARCHIVE = '2e4b3c5dd229d76822c1262131804953243e60b3c5aab9449f2d3ab1b1f587b3'
PATCH = 'c7e948abe6829cbccb169babe62269b20954baddd8486e420756afee34171bb3'
FILES = {'lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'GtzCjs.lean'}
FILES |= {'GtzCjs/' + mod + '.lean' for mod in (
    'Defs', 'Caratheodory', 'RankTwo', 'SchurCjs', 'Duality', 'Audit')}
FINAL = {
    'GtzCjs/SchurCjs.lean': 'dbe688b6c840b47e464deb967831bc4dbd7e9693043aba2e1c0c43bc740a8303',
    'GtzCjs/Duality.lean': '48a031fe0d9f66fbe9b076c7d1a6f510508dde5ed03932c5e4b824b37a5b9c39',
}


def checked(data, expected, name):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f'SHA-256 mismatch for {name}')
    return data


def archive_files():
    raw = (HERE / 'lean_gtz_sources.txt').read_bytes()
    checked(raw, ARCHIVE, 'lean_gtz_sources.txt')
    matches = re.finditer(
        rb'=== BEGIN FILE: ([^ ]+) \(SHA256: ([0-9a-f]{64})\) ===\n'
        rb'(.*?)\n=== END FILE: \1 ===', raw, re.S)
    files = {}
    for match in matches:
        name = match[1].decode('ascii')
        if name not in FILES or name in files:
            raise ValueError(f'Unexpected file {name}')
        files[name] = checked(match[3], match[2].decode('ascii'), name)
    if files.keys() != FILES:
        raise ValueError('Missing source file')
    return files


def patched(files):
    """Apply the three frozen unified-diff hunks at their original offsets."""
    diff = (HERE / 'lean_gtz_v433.patch').read_bytes()
    checked(diff, PATCH, 'lean_gtz_v433.patch')
    modified = set()
    for part in diff.split(b'--- a/')[1:]:
        name, _, hunks = part.partition(b'\n')
        name = name.decode('ascii')
        if name in modified or name not in FINAL:
            raise ValueError('Unexpected patch target')
        original = files[name].splitlines(keepends=True)
        changed = original.copy()
        hunks = re.split(rb'(?m)^@@ -(\d+),\d+ \+\d+,\d+ @@[^\n]*\n', hunks)
        for pos in reversed(range(1, len(hunks), 2)):
            offset = int(hunks[pos]) - 1
            body = hunks[pos + 1].splitlines(keepends=True)
            before = [s[1:] for s in body if s[:1] in (b' ', b'-')]
            after = [s[1:] for s in body if s[:1] in (b' ', b'+')]
            if original[offset:offset + len(before)] != before:
                raise ValueError(f'Patch context mismatch in {name}')
            changed[offset:offset + len(before)] = after
        files[name] = checked(b''.join(changed), FINAL[name], name)
        modified.add(name)
    if modified != FINAL.keys():
        raise ValueError('Incomplete patch')
    files['lean-toolchain'] = b'leanprover/lean4:v4.33.1\n'
    files['lakefile.toml'] = files['lakefile.toml'].replace(
        b'rev = "v4.32.0"', b'rev = "0df444a360eaa60ab8c11dca51a86af692955474"')
    # Never carry a lockfile from the other toolchain into the new project.
    del files['lake-manifest.json']
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('version', choices=['4.32.0', '4.33.1'])
    parser.add_argument('output', type=Path, nargs='?',
                        help='New directory to create. Omit for verification only.')
    args = parser.parse_args()
    files = archive_files()
    if args.version == '4.33.1':
        files = patched(files)
    print(f'Verified original archive and ten hashes. Prepared {len(files)} files for {args.version}.')
    if args.output is None:
        return
    args.output.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        dest = args.output / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open('xb') as f:
            f.write(data)
        if dest.read_bytes() != data:
            raise OSError(f'Write verification failed for {name}')
    print(f'Written and read back {len(files)} files under {args.output}.')


if __name__ == '__main__':
    main()

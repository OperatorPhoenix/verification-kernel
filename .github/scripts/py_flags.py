#!/usr/bin/env python3
"""Emit Python version-aware isolated execution flags (`-I -B -O -X utf8` on 3.10; `-I -P -B -O -X utf8` on 3.11+)."""
from __future__ import annotations

import sys


def main() -> int:
    if sys.version_info >= (3, 11):
        print("-I -P -B -O -X utf8")
    else:
        print("-I -B -O -X utf8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

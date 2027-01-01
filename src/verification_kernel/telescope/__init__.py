"""Event tapes and earliest-event locator (FM.184) without torch runtime dependencies."""
from __future__ import annotations

from . import tape
from .tape import EVENT_STATUS, EarliestEvent, Tape, TapeEvent, build_tape, earliest_event

__all__ = [
    "tape",
    "TapeEvent",
    "Tape",
    "EarliestEvent",
    "EVENT_STATUS",
    "build_tape",
    "earliest_event",
]

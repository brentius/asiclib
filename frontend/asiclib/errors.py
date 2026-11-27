"""Errors. The frontend fails closed: anything outside the supported subset is
an explicit error with the offending cell or net named, never a silent guess."""


class ASIClibError(Exception):
    """A user-facing failure (bad configuration, missing tool, tool failure)."""


class Unsupported(ASIClibError):
    """The design uses something outside the supported subset."""

# Move ASIClib to another machine

With Git and Python 3.11 or newer installed, run these commands in a new
projects directory with space for the archive and expanded workspace.

    git clone --single-branch --branch migration https://github.com/brentius/asiclib.git ASIClib
    cd ASIClib
    python migration/restore.py

This restores the local files from the original checkout, including build
outputs, scratch work, and caches. It puts the other worktree snapshots in
the sibling ASIClib-worktrees folder, restores the Metronome and ns_mu inputs,
and imports the saved Git branches under migration/. Use a fresh projects
directory if you already have sibling client checkouts with files you need
to keep. The restore checks file hashes and stops at a conflicting file.

The root and ASAP7 ignore-rule files are named gitignore.txt in this branch.
Git treats them as ordinary text files.

Set up the tools for the new computer using the [development guide](../docs/DEVELOPMENT.md).
The old build outputs are archived for reference. The toolchains and packages
installed by development setup are specific to the new machine.

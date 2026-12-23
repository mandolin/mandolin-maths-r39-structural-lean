# R(3,9) upper bound: rooted structural route B (private)
The 143 source files are recorded in the repaired R39-FinalB-source-manifest.csv. The former 142-source archive manifest missed a transitive public import. Replay computes the full topological order from the source before building.
The result is R39DoubleLedger.actual_no_36_from_published_bounds. It assumes
the indicated lower-order Ramsey bounds plus the four scoped 19--22-vertex
edge bounds (37,44,51,59). These are not reproved here. No 35-vertex witness
or first-formalization claim is made.

For an ordinary build, install the fixed toolchain and fetch the pinned
Mathlib revision and its cache, then run lake build R39. To rebuild all
143 local sources sequentially into a fresh output without copying any
old R39 object, use Replay.ps1 with the path to a compatible, already
installed Mathlib dependency project. No network, checkout, or write to
that dependency project is requested by the replay script.


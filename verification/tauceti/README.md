# Tau Ceti quality checks

The source and header checks come from [TauCetiTools](https://github.com/TauCetiProject/TauCetiTools/tree/0488189646deb8d92a66e9f7cb920b0a92809703)
under Apache-2.0, via the quality scripts of an earlier project of the same maintainer. The
environment, module, and axiom checks use that project's small-library adapters, with
the module root changed to `PWExtremals`. No findings are added to a baseline.

Run `bash verification/quality.sh` from the project. The source and environment checks
apply to the modular library. The generated Comparator source has a separate build
and axiom check.

# Privacy

## This repository

This repository holds specifications, documentation, a small demo script, a verification pack and prototype code. It does not collect personal data. GitHub processes data about people who contribute or interact here, under [GitHub's privacy statement](https://docs.github.com/site-policy/privacy-policies/github-privacy-statement).

## The framework as designed

PoHT is a specification for recording and verifying structured, hash-linked records. The code in this repository runs locally and sends nothing anywhere. It does not need personal data.

If someone builds a system on PoHT, they decide what goes into the records. The design points to follow are:

- Record hashes and references where possible, not raw personal data.
- Keep personal data out of append-only logs, because entries cannot be removed once written.
- Keep access to any stored records limited to those who need it.

## Applicable law

Anyone who deploys a system built on PoHT must follow the data protection law of the country where it runs. In South Africa, where the author is based, that includes the Protection of Personal Information Act (POPIA). GDPR applies where European personal data is involved.

Each deployer is responsible for its own privacy policy and legal compliance.

## Contact

Privacy questions: chris@forus.coop

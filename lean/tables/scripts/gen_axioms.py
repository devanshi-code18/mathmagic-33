#!/usr/bin/env python3
"""Write scripts/Axioms.lean: #print axioms for every exported theorem."""
import re, glob, os
mods, thms = ["NoisyTournaments", "NoisyTournaments.Friedman"], []
core = ["NoisyTournament.isOptimal_dp","NoisyTournament.isOptimalR_dp","NoisyTournament.isOptimalW_dp",
        "NoisyTournament.isOptimal_netDP","NoisyTournament.isOptimal_hDP","NoisyTournament.vb_R","NoisyTournament.vb_W",
        "NoisyTournament.hDP_relabel_R","NoisyTournament.hDP_relabel_W","NoisyTournament.hDP_W_one",
        "NoisyTournament.success_eq_hStratVal","NoisyTournament.stratVal_eq_netStratVal",
        "NoisyTournament.Impl.checkTables_sound","NoisyTournament.Impl.verifyRoots_sound",
        "NoisyTournament.Impl.verifyRootsPar_sound","NoisyTournament.Impl.phiFast_spec",
        "NoisyTournament.Impl.leafRFast_spec","NoisyTournament.Impl.successW_extract","NoisyTournament.Impl.successR_extract","NoisyTournament.isOptimal_atMost","NoisyTournament.hDP_R_one","NoisyTournament.Impl.phiRFast_spec","NoisyTournament.success_pad","NoisyTournament.exists_depth_eq"]
thms += core + ["NoisyTournament.Impl.leafR_eq", "NoisyTournament.Impl.leafW_eq",
                "NoisyTournament.Impl.hStratValA_eq",
                "NoisyTournament.Tables.friedmanR_exact", "NoisyTournament.Tables.friedmanW_exact"]
for d, ns in [("NoisyTournaments/Tables", "NoisyTournament.Tables"), ("NoisyTournaments/Tables/Ext", "NoisyTournament.Tables.Ext"),
              ("NoisyTournaments/Strategies", "NoisyTournament.Strategies")]:
    for f in sorted(glob.glob(d + "/*.lean")):
        if not os.path.exists(f.replace(".lean", ".olean")) and False: pass
        m = f[:-5].replace("/", ".")
        mods.append(m)
        for line in open(f):
            mm = re.match(r"theorem (\S+)", line)
            if mm: thms.append(ns + "." + mm.group(1))
out = "\n".join("import " + m for m in mods) + "\n\n" + "\n".join("#print axioms " + t for t in thms) + "\n"
open("scripts/Axioms.lean", "w").write(out)
print(len(mods), "modules", len(thms), "theorems")

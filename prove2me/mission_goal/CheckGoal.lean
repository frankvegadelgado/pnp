import Solutions.Sol_PNPMission_p_eq_np_of_gap_hardness

-- This type is the one published for mission goal 32205016-de4c-5b3e-8cb5-703d26d7e548.
example : PNPMission.GapHardness → PNPMission.PEqNP := solution

#print axioms PNPMission.PairProjection.computable
#print axioms PNPMission.PairProjection.inNP_of_preimage
#print axioms PNPMission.gapHardness_assembly
#print axioms PNPMission.FormulaRepair.computable
#print axioms PNPMission.FormulaRepair.repair_spec
#print axioms PNPMission.FormulaRepair.cookLevin_wellFormed
#print axioms PNPMission.ImageTest.encodedImage_assembly
#print axioms PNPMission.Extract.extract_spec
#print axioms PNPMission.Extract.computable
#print axioms PNPMission.Pairing.pairing_closed
#print axioms PNPMission.NaeFst.computable
#print axioms PNPMission.Counter.cnt_inP
#print axioms PNPMission.Threshold.naeThreshold_assembly
#print axioms PNPMission.Lookup.computable
#print axioms PNPMission.Lookup.spec
#print axioms PNPMission.ImageTest.encoded_image_threshold_of_bhpz
-- The local platform theorem interfaces intentionally expose their outstanding dependencies here.
#print axioms solution

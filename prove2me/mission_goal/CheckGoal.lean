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
#print axioms PNPMission.Counter.cnt_inP
#print axioms PNPMission.Threshold.cntA_naeVerdicts
#print axioms PNPMission.Threshold.verdictThreshold
#print axioms PNPMission.ImageTest.encoded_image_threshold_of_bhpz
#print axioms PNPMission.BHPZLink.core_of_parts
#print axioms PNPMission.BHPZLink.bhpz_of_parts
#print axioms PNPMission.Link.Pairing.pairing_closed
#print axioms PNPMission.Link.OccValue.computable
#print axioms PNPMission.Link.OccValue.spec
#print axioms PNPMission.Link.NaeFst.computable
#print axioms PNPMission.Link.SatStage1.computable
#print axioms PNPMission.Link.SatProof.sat_in_np_of_parts
#print axioms PNPMission.Link.Checker.computable
#print axioms PNPMission.Link.Checker.chk_spec
#print axioms PNPMission.Link.CLConv.computable
#print axioms PNPMission.Link.CLTrans.computable
#print axioms PNPMission.Link.CLTrans.trans_spec
#print axioms PNPMission.Link.CLHard.cook_levin_hardness_proof
-- The two mission children are proved from the open parts below.
#print axioms PNPMission.bhpz_verdicts
#print axioms PNPMission.sat_np_complete
-- The local platform theorem interfaces intentionally expose their outstanding dependencies here.
#print axioms solution

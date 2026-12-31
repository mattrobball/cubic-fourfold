module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The degree-zero base-change square of a base change can be filled with the
comparison `iT` of the pulled-back family whenever the derived comparison, both
degree-zero pullback comparisons and the ordinary comparison are isomorphisms:
take `iT` to be the inverse of the ordinary side followed by the derived side. -/
theorem degreeZeroBaseChangeSquare_exists_iso
    {DC DM DCT DT ModC ModM ModCT ModT : Type*} [Category DC] [Category DM]
    [Category DCT] [Category DT] [Category ModC] [Category ModM] [Category ModCT]
    [Category ModT]
    {Rπ : DC ⥤ DM} {Lg : DM ⥤ DT} {Lr : DC ⥤ DCT} {RT : DCT ⥤ DT}
    {push : ModC ⥤ ModM} {gstar : ModM ⥤ ModT} {rstar : ModC ⥤ ModCT} {pushT : ModCT ⥤ ModT}
    {bc : Rπ ⋙ Lg ⟶ Lr ⋙ RT} {ord : push ⋙ gstar ⟶ rstar ⋙ pushT}
    {sC : ModC ⥤ DC} {sM : ModM ⥤ DM} {sCT : ModCT ⥤ DCT} {sT : ModT ⥤ DT} {F : ModC}
    {iF : sM.obj (push.obj F) ≅ Rπ.obj (sC.obj F)}
    {cmpR : Lr.obj (sC.obj F) ⟶ sCT.obj (rstar.obj F)}
    {cmpG : Lg.obj (sM.obj (push.obj F)) ⟶ sT.obj (gstar.obj (push.obj F))}
    [IsIso (bc.app (sC.obj F))] [IsIso cmpR] [IsIso cmpG] [IsIso (ord.app F)] :
    ∃ iT : sT.obj (pushT.obj (rstar.obj F)) ≅ RT.obj (sCT.obj (rstar.obj F)),
      DegreeZeroBaseChangeSquare bc ord sC sM sCT sT F iF cmpR cmpG iT := by
  let A := Lg.mapIso iF ≪≫ asIso (bc.app (sC.obj F)) ≪≫ RT.mapIso (asIso cmpR)
  let B := asIso cmpG ≪≫ sT.mapIso (asIso (ord.app F))
  refine ⟨B.symm ≪≫ A, ?_⟩
  refine ⟨?_⟩
  have hA : A.hom = Lg.map iF.hom ≫ bc.app (sC.obj F) ≫ RT.map cmpR := rfl
  have hB : B.hom = cmpG ≫ sT.map (ord.app F) := rfl
  have hBA : (B.symm ≪≫ A).hom = B.inv ≫ A.hom := rfl
  calc Lg.map iF.hom ≫ bc.app (sC.obj F) ≫ RT.map cmpR
      = A.hom := hA.symm
    _ = B.hom ≫ B.inv ≫ A.hom := (Iso.hom_inv_id_assoc B A.hom).symm
    _ = cmpG ≫ sT.map (ord.app F) ≫ B.inv ≫ A.hom := by rw [hB, Category.assoc]
    _ = cmpG ≫ sT.map (ord.app F) ≫ (B.symm ≪≫ A).hom := by rw [← hBA]

end HodgeAtoms.Stack

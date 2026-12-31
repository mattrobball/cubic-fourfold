module

public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.truncated_arrow
public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.Concepts.cotangent_cochain_map_of_derivation.api

public section

open CategoryTheory PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The two terms of the corrected cotangent complex after canonical truncation
present the map classified by the derivation, including its differential. -/
theorem cotangentCochainMapOfDerivation_truncated_arrow
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {M : SheafOfModules.{w} (ringCatSheaf B)} (d : Derivation' M.val φ.hom) :
    let T := ((CochainComplex.mappingCocone
      (cotangentCochainMapOfDerivation φ d)).truncLE 1).truncGE 0
    ∃ (a : T.X 0 ≅ (sheafDifferentialPair φ).1) (b : T.X 1 ≅ M),
      T.d 0 1 ≫ b.hom = a.hom ≫ ((sheafDifferentialPair_universal φ M).2 d).choose := by
  rw [cotangentCochainMapOfDerivation_eq]
  let e := (cotangentDegreeZeroAugmentation_existsUnique φ).choose
  let m := ((sheafDifferentialPair_universal φ M).2 d).choose
  have he : IsIso (HomologicalComplex.homologyMap e 0) := by
    exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ 0) e).mp
      (cotangentDegreeZeroAugmentation_existsUnique φ).choose_spec.2.1
  have hk : (cotangentCochainComplexOfSheafMap φ).IsStrictlyLE 0 := by
    unfold cotangentCochainComplexOfSheafMap
    infer_instance
  obtain ⟨a, b, hab⟩ := mappingCocone_truncated_arrow_iso e he
    (fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi)
    (fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi)
    ((CochainComplex.singleFunctor _ 0).map m)
  refine ⟨a ≪≫ HomologicalComplex.singleObjXSelf _ 0 _,
    b ≪≫ HomologicalComplex.singleObjXSelf _ 0 M, ?_⟩
  dsimp only [Iso.trans_hom]
  rw [← Category.assoc, hab]
  simp only [CochainComplex.singleFunctor, HomologicalComplex.single_map_f_self,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.right_kan_extension_precomp_fully_faithful

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor
open TauCeti.SheafOfModules (ringCatSheaf)

namespace CategoryTheory.Sheaf

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- The native derived module pullback is also the total left derived functor of the
degreewise module pullback computed using the cochain-complex localization. -/
@[blueprint "ringed_topos_total_left_pullback_on_cochains"]
theorem ringedToposTotalLeftPullback_onCochains
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    letI := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    (ringedToposTotalLeftPullback R S φ).IsLeftDerivedFunctor
      (ringedToposPullbackCochainComparison R S φ)
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) := by
  let A := SheafOfModules.{w} (ringCatSheaf R)
  let B := SheafOfModules.{w} (ringCatSheaf S)
  let c := ComplexShape.up ℤ
  let P := modulePullback R S φ
  let hAdd : P.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let := hAdd
  let H := P.mapHomotopyCategory c ⋙ DerivedCategory.Qh (C := B)
  let Qh := DerivedCategory.Qh (C := A)
  let q := HomotopyCategory.quotient A c
  let W := HomotopyCategory.quasiIso A c
  let LF := ringedToposTotalLeftPullback R S φ
  let : H.HasLeftDerivedFunctor W :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
  let α : Qh ⋙ LF ⟶ H := H.totalLeftDerivedCounit Qh W
  have : LF.IsRightKanExtension α :=
    (H.totalLeftDerived Qh W).isLeftDerivedFunctor_iff_isRightKanExtension α W |>.mp inferInstance
  have hh :
      ((whiskeringLeft _ _ (DerivedCategory B)).obj q).FullyFaithful :=
    FullyFaithful.ofFullyFaithful _
  let α' := (associator q Qh LF).hom ≫ whiskerLeft q α
  have : LF.IsRightKanExtension α' :=
    HodgeAtoms.isRightKanExtension_precomp_of_fullyFaithful α q hh
  let eQ := DerivedCategory.quotientCompQhIso A
  let αQ := whiskerRight eQ.inv LF ≫ α'
  have : LF.IsRightKanExtension αQ := by
    constructor
    let e := rightExtensionEquivalenceOfIso₁ eQ (q ⋙ H)
    have hp : PreservesLimitsOfSize.{0, 0} e.functor :=
      e.symm.toAdjunction.rightAdjoint_preservesLimits
    have hp' : PreservesLimitsOfShape (Discrete PEmpty.{1}) e.functor :=
      hp.preservesLimitsOfShape
    have hp'' : PreservesLimit (Functor.empty _) e.functor := hp'.preservesLimit
    exact ⟨IsTerminal.isTerminalObj e.functor (RightExtension.mk LF α')
      (isUniversalOfIsRightKanExtension LF α')⟩
  let δ : q ⋙ H ⟶ P.mapHomologicalComplex c ⋙ DerivedCategory.Q (C := B) :=
    (associator q (P.mapHomotopyCategory c) DerivedCategory.Qh).inv ≫
      whiskerRight (P.mapHomotopyCategoryFactors c).hom DerivedCategory.Qh ≫
      (associator (P.mapHomologicalComplex c) (HomotopyCategory.quotient B c)
        DerivedCategory.Qh).hom ≫
      whiskerLeft (P.mapHomologicalComplex c) (DerivedCategory.quotientCompQhIso B).hom
  have : IsIso δ := by
    dsimp only [δ]
    infer_instance
  have hcomparison : ringedToposPullbackCochainComparison R S φ = αQ ≫ δ := by
    unfold ringedToposPullbackCochainComparison
    dsimp only [αQ, α', δ]
    simp only [Category.assoc]
    rfl
  rw [hcomparison]
  exact ⟨inferInstance⟩

end CategoryTheory.Sheaf

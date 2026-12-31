module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_total_left_pullback_on_cochains

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For exact module pullback, the derived-to-degreewise comparison is invertible
at every cochain complex. -/
@[blueprint "relative_cech_pullback_single_comparison_iso"]
theorem relativeCechPullbackSingleComparisonIso
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (hlim : PreservesFiniteLimits (modulePullback R S φ))
    (hcolim : PreservesFiniteColimits (modulePullback R S φ))
    (M : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    IsIso ((ringedToposPullbackCochainComparison R S φ).app M) := by
  let P := modulePullback R S φ
  obtain ⟨hAdd, -, -⟩ := modulePullback_preserves_kflat_and_quasi_iso R S φ
  let _ : P.Additive := hAdd
  let _ : PreservesFiniteLimits P := hlim
  let _ : PreservesFiniteColimits P := hcolim
  let _ : P.PreservesHomology := Functor.preservesHomologyOfExact P
  let c := ComplexShape.up ℤ
  let Pc := P.mapHomologicalComplex c
  let W := HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) c
  have hInverts : W.IsInvertedBy (Pc ⋙ DerivedCategory.Q) := by
    intro K₁ K₂ d hd
    let _ : QuasiIso d := hd
    have hmap : QuasiIso (Pc.map d) := inferInstance
    exact Localization.inverts DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) c) (Pc.map d) hmap
  let L := ringedToposTotalLeftPullback R S φ
  let cmp : DerivedCategory.Q ⋙ L ⟶ Pc ⋙ DerivedCategory.Q :=
    ringedToposPullbackCochainComparison R S φ
  let _ : L.IsLeftDerivedFunctor cmp W := ringedToposTotalLeftPullback_onCochains R S φ
  have : IsIso cmp := Functor.isIso_of_isLeftDerivedFunctor_of_inverts L cmp hInverts
  exact inferInstanceAs (IsIso (cmp.app M))

end HodgeAtoms.Stack

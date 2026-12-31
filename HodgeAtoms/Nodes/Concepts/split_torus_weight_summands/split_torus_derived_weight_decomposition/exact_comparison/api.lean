module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- If ordinary pullback is exact, its cochain comparison is invertible,
as can be tested after applying all homology functors. -/
theorem isIso_pullbackCochainComparison_of_exact
    (φ : Sheaf.RingedToposMorphism R S)
    [Limits.PreservesFiniteLimits (Sheaf.modulePullback R S φ)]
    [Limits.PreservesFiniteColimits (Sheaf.modulePullback R S φ)]
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    IsIso ((Sheaf.ringedToposPullbackCochainComparison R S φ).app X) := by
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro n
  obtain ⟨i, hi⟩ := exact_pullback_homology_comparison φ n
  unfold IsDerivedPullbackHomologyComparison at hi
  obtain ⟨h, he⟩ := hi
  have hx := he X
  dsimp only at hx
  have hcomp := IsIso.of_isIso_fac_left hx
  let F := Sheaf.modulePullback R S φ
  let _ : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let X' := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X
  let k := (DerivedCategory.homologyFunctorFactors (SheafOfModules.{w} (ringCatSheaf S)) n).hom.app X'
  exact IsIso.of_isIso_fac_right (f := k) (hh := hcomp) rfl

end HodgeAtoms.Stack

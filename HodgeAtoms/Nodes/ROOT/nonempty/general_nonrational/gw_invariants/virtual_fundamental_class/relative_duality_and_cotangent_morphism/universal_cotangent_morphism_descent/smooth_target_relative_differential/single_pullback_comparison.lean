module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

set_option maxHeartbeats 1200000 in
@[blueprint "ringed_topos_single_pullback_comparison"]
def ringedToposSinglePullbackComparison
    (g : Sheaf.RingedToposMorphism R S) (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    (Sheaf.ringedToposTotalLeftPullback R S g).obj ((DerivedCategory.singleFunctor _ n).obj M) ⟶
      (DerivedCategory.singleFunctor _ n).obj ((Sheaf.modulePullback R S g).obj M) := by
  let F := Sheaf.modulePullback R S g
  let H := Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S g
  letI : F.Additive := H.choose
  exact derivedSingleCochainComparison F (Sheaf.ringedToposTotalLeftPullback R S g)
    (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R S g) n M

end HodgeAtoms.Stack

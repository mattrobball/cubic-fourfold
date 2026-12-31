module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
local notation "cochain" => ComplexShape.up ℤ
local notation "Lφ" => ringedToposTotalLeftPullback R S φ

/-- The total left derived pullback comparison on cochains, transported from the
homotopy category along the canonical quotient isomorphisms. -/
@[blueprint "ringed_topos_pullback_cochain_comparison"]
def ringedToposPullbackCochainComparison :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R)) ⋙ Lφ ⟶
      (modulePullback R S φ).mapHomologicalComplex cochain ⋙ DerivedCategory.Q := by
  let ModR := SheafOfModules.{w} (ringCatSheaf R)
  let ModS := SheafOfModules.{w} (ringCatSheaf S)
  let F := modulePullback R S φ
  letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let FH := F.mapHomotopyCategory cochain
  let q := HomotopyCategory.quotient ModR cochain
  let QhR := DerivedCategory.Qh (C := ModR)
  let QhS := DerivedCategory.Qh (C := ModS)
  letI : (FH ⋙ QhS).HasLeftDerivedFunctor (HomotopyCategory.quasiIso ModR cochain) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose_spec.2
  let ε : QhR ⋙ Lφ ⟶ FH ⋙ QhS :=
    (FH ⋙ QhS).totalLeftDerivedCounit QhR (HomotopyCategory.quasiIso ModR cochain)
  exact Functor.whiskerRight (DerivedCategory.quotientCompQhIso ModR).inv Lφ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft q ε ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (F.mapHomotopyCategoryFactors cochain).hom QhS ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (DerivedCategory.quotientCompQhIso ModS).hom

end CategoryTheory.Sheaf

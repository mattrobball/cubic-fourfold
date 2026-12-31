module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- Transport a degree-one evaluation equality along an arbitrary coefficient morphism
when both sides share the same right-hand side. -/
public theorem affineObstruction_square_transport (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {I M : SheafOfModules.{w} (ringCatSheaf R)} {B : SheafOfModules.{w} (ringCatSheaf S)}
    (k : (modulePullback R S φ).obj I ⟶ B) (v : (modulePullback R S φ).obj M ⟶ B)
    (u : I ⟶ M) (hu : (modulePullback R S φ).map u ≫ v = k)
    (x : L ⟶ ((DerivedCategory.singleFunctor _ 0).obj I)⟦(1 : ℤ)⟧)
    (ξ : L ⟶ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (r : (ringedToposTotalLeftPullback R S φ).obj L ⟶
      (DerivedCategory.singleFunctor _ (-1)).obj B) :
    let P := ringedToposTotalLeftPullback R S φ
    let a := (DerivedCategory.singleFunctors (SheafOfModules.{w} (ringCatSheaf R))).shiftIso 1 (-1) 0 (by decide)
    (∀ t, t = ξ ↔ P.map (t ≫ a.hom.app M) ≫ ringedToposSinglePullbackComparison φ (-1) M ≫
      (DerivedCategory.singleFunctor _ (-1)).map v = r) →
    P.map (x ≫ a.hom.app I) ≫ ringedToposSinglePullbackComparison φ (-1) I ≫
      (DerivedCategory.singleFunctor _ (-1)).map k = r →
    x ≫ ((DerivedCategory.singleFunctor _ 0).map u)⟦(1 : ℤ)⟧' = ξ := by
  intro P a ht hx
  let A := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)
  let D := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)
  let U := (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0) ⋙
    shiftFunctor _ (1 : ℤ)
  let aI : U.obj I ⟶ A.obj I := a.hom.app I
  let aM : U.obj M ⟶ A.obj M := a.hom.app M
  let C_I := ringedToposSinglePullbackComparison φ (-1) I
  let C_M := ringedToposSinglePullbackComparison φ (-1) M
  have ha : U.map u ≫ aM = aI ≫ A.map u := a.hom.naturality u
  have hn : P.map (A.map u) ≫ C_M = C_I ≫ D.map ((modulePullback R S φ).map u) :=
    ringedToposSinglePullbackComparison_naturality φ (-1) u
  have hcollapse : P.map (A.map u) ≫ C_M ≫ D.map v = C_I ≫ D.map k := by
    rw [← Category.assoc (P.map (A.map u)), hn, Category.assoc, ← D.map_comp, hu]
  have h : x ≫ U.map u = ξ := by
    apply (ht _).mpr
    have harg : (x ≫ U.map u) ≫ aM = (x ≫ aI) ≫ A.map u := by
      rw [Category.assoc, ha, ← Category.assoc]
    rw [harg, P.map_comp, Category.assoc, hcollapse, hx]
  change x ≫ U.map u = ξ
  exact h

end HodgeAtoms.Stack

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
/-- Transport a degree-one evaluation test along a commuting coefficient square. -/
public theorem affineObstruction_evaluation_transport (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {T : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))}
    {I M : SheafOfModules.{w} (ringCatSheaf R)} {B N : SheafOfModules.{w} (ringCatSheaf S)}
    (k : (modulePullback R S φ).obj I ⟶ B) (v : (modulePullback R S φ).obj M ⟶ N)
    (u : I ≅ M) (e : B ≅ N) (hu : (modulePullback R S φ).map u.hom ≫ v = k ≫ e.hom)
    (z : (ringedToposTotalLeftPullback R S φ).obj L ≅ T)
    (x : L ⟶ ((DerivedCategory.singleFunctor _ 0).obj I)⟦(1 : ℤ)⟧)
    (y : T ⟶ ((DerivedCategory.singleFunctor _ 0).obj B)⟦(1 : ℤ)⟧)
    (ξ : L ⟶ ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧) :
    let P := ringedToposTotalLeftPullback R S φ
    let a := (DerivedCategory.singleFunctors (SheafOfModules.{w} (ringCatSheaf R))).shiftIso 1 (-1) 0 (by decide)
    let b := (DerivedCategory.singleFunctors (SheafOfModules.{w} (ringCatSheaf S))).shiftIso 1 (-1) 0 (by decide)
    (∀ t, t = x ↔ P.map (t ≫ a.hom.app I) ≫ ringedToposSinglePullbackComparison φ (-1) I ≫
      (DerivedCategory.singleFunctor _ (-1)).map k = z.hom ≫ y ≫ b.hom.app B) →
    y ≫ ((DerivedCategory.singleFunctor _ 0).map e.hom)⟦(1 : ℤ)⟧' =
      z.inv ≫ P.map (ξ ≫ a.hom.app M) ≫ ringedToposSinglePullbackComparison φ (-1) M ≫
        (DerivedCategory.singleFunctor _ (-1)).map v ≫ b.inv.app N →
    x ≫ ((DerivedCategory.singleFunctor _ 0).map u.hom)⟦(1 : ℤ)⟧' = ξ := by
  intro P a b ht hy
  let A := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)
  let D := DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)
  let U := (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R)) 0) ⋙
    shiftFunctor _ (1 : ℤ)
  have ha : U.map u.inv ≫ a.hom.app I = a.hom.app M ≫ A.map u.inv := a.hom.naturality u.inv
  have hb : ((DerivedCategory.singleFunctor _ 0).map e.hom)⟦(1 : ℤ)⟧' ≫ b.hom.app N =
      b.hom.app B ≫ D.map e.hom := b.hom.naturality e.hom
  have hv : (modulePullback R S φ).map u.inv ≫ k ≫ e.hom = v := by
    rw [← hu, ← Functor.map_comp_assoc, u.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hn : P.map (A.map u.inv) ≫ ringedToposSinglePullbackComparison φ (-1) I =
      ringedToposSinglePullbackComparison φ (-1) M ≫ D.map ((modulePullback R S φ).map u.inv) :=
    ringedToposSinglePullbackComparison_naturality φ (-1) u.inv
  have h : ξ ≫ U.map u.inv = x := by
    apply (ht _).mpr
    apply (cancel_mono (D.map e.hom)).mp
    change (P.map ((ξ ≫ U.map u.inv) ≫ a.hom.app I) ≫ _ ≫ D.map k) ≫ _ =
      (z.hom ≫ y ≫ b.hom.app B) ≫ D.map e.hom
    rw [Category.assoc ξ, ha, ← Category.assoc ξ, P.map_comp, Category.assoc,
      Category.assoc, Category.assoc, ← Category.assoc (P.map (A.map u.inv)), hn,
      Category.assoc (ringedToposSinglePullbackComparison φ (-1) M),
      ← D.map_comp, ← D.map_comp, Category.assoc, hv]
    rw [Category.assoc y, ← hb, ← Category.assoc y, hy]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id, Iso.hom_inv_id_assoc]
    rfl
  change x ≫ U.map u.hom = ξ
  rw [← h, Category.assoc, ← U.map_comp, u.inv_hom_id, U.map_id]
  exact Category.comp_id ξ

end HodgeAtoms.Stack

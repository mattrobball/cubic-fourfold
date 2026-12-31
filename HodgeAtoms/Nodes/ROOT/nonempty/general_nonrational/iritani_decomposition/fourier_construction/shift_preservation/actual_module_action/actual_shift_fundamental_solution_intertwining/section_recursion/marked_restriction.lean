module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_path
public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option cleanup.letToHave false in
theorem seidelMarkedRestriction {M U : StackInGroupoids.{0}} {X V Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hX : IsDeligneMumford (schemeStack X)) (hV : IsDeligneMumford (schemeStack V))
    (hY : IsDeligneMumford (schemeStack Y))
    {g : St (schemeStack X) ⟶ St M} {σ : St M ⟶ St U}
    {F : St U ⟶ St (schemeStack Y)} {ev : St M ⟶ St (schemeStack Y)}
    {z : St (schemeStack X) ⟶ St (schemeStack V)} {f : St (schemeStack V) ⟶ St U}
    {c : St (schemeStack V) ⟶ St (schemeStack Y)}
    {j : St (schemeStack X) ⟶ St (schemeStack Y)}
    (θ : ev ≅ σ ≫ F) (α : g ≫ σ ≅ z ≫ f) (η : c ≅ f ≫ F)
    (δ : j ≅ g ≫ ev) (γ : j ≅ z ≫ c)
    {π : St U ⟶ St M} {t : St (schemeStack V) ⟶ St (schemeStack X)}
    (r : σ ≫ π ≅ 𝟙 _) (β : 𝟙 (St (schemeStack X)) ≅ z ≫ t)
    (μ : f ≫ π ≅ t ≫ g) (hg : Subsingleton (g ⟶ g))
    (K : DerivedCategory (DifferentialStackModules (schemeStack Y)))
    {E : DerivedCategory (DifferentialStackModules M)}
    {B : DerivedCategory (DifferentialStackModules (schemeStack X))}
    (k : (dmStackDerivedPullback F hY hU).obj K ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (x : (dmStackDerivedPullback g hM hX).obj E ⟶ B)
    (w : (dmStackDerivedPullback c hY hV).obj K ⟶ (dmStackDerivedPullback t hX hV).obj B) :
    let u := (dmDerivedPullbackIdentityIso M hM).symm.app
        ((dmStackDerivedPullback ev hY hM).obj K) ≪≫
      ((dmDerivedPullbackCompIso ev (𝟙 (St M)) hY hM hM).app K).symm ≪≫
      (dmEtaleDerivedTwoMorphism hY hM (Bicategory.leftUnitor ev ≪≫ θ)).app K ≪≫
      (dmDerivedPullbackCompIso F σ hY hU hM).app K
    let b := dmEtaleDerivedTwoMorphism hY hV η ≪≫ dmDerivedPullbackCompIso F f hY hU hV
    let D := dmEtaleDerivedTwoMorphism hY hX δ ≪≫ dmDerivedPullbackCompIso ev g hY hM hX
    let C := dmEtaleDerivedTwoMorphism hY hX γ ≪≫ dmDerivedPullbackCompIso c z hY hV hX
    let n := (dmDerivedPullbackCompIso π σ hM hU hM).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hM r ≪≫ dmDerivedPullbackIdentityIso M hM
    let v := (dmDerivedPullbackIdentityIso (schemeStack X) hX).symm ≪≫
      dmEtaleDerivedTwoMorphism hX hX β ≪≫ dmDerivedPullbackCompIso t z hX hV hX
    let e := (dmDerivedPullbackCompIso π f hM hU hV).symm ≪≫
      dmEtaleDerivedTwoMorphism hM hV μ ≪≫ dmDerivedPullbackCompIso g t hM hX hV
    let S := dmStackDerivedPullback σ hU hM
    let G := dmStackDerivedPullback g hM hX
    let P := dmStackDerivedPullback f hU hV
    let H := dmStackDerivedPullback z hV hX
    let T := dmStackDerivedPullback t hX hV
    (P.map k ≫ e.hom.app E) ≫ T.map x = b.inv.app K ≫ w →
    D.hom.app K ≫ G.map (u.hom ≫ S.map k ≫ n.hom.app E) ≫ x =
      C.hom.app K ≫ H.map w ≫ v.inv.app B := by
  intro u b D C n v e S G P H T hx
  have ht := seidelMarkedTest hM hU hX hV r α β μ hg k x
  have hp := seidelMarkedPath hM hU hX hV hY θ α η δ γ K
  dsimp only at ht hp
  rw [hx] at ht
  rw [G.map_comp, Category.assoc, ht, ← Category.assoc (G.map u.hom),
    ← Category.assoc, hp, Category.assoc, ← Category.assoc (H.map _),
    ← H.map_comp, Iso.hom_inv_id_app_assoc b]
end HodgeAtoms

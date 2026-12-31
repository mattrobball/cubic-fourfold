module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_section

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafCotangent
universe w

/-- The differential of the difference of the two lifted generators in the
middle tower term is the image of the corresponding first-term difference. -/
theorem towerBoundary_differential
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R) (V : C) :
    let Y := towerStages a.hom b.hom
    let n₀ := op (SimplexCategory.mk 0)
    let n₁ := op (SimplexCategory.mk 1)
    let j := (Y.obj n₀).left.hom.right.app (op V)
    let f (i : Fin 2) := (Y.map (SimplexCategory.δ i).op).left.right.right.app (op V)
    let M := Y ⋙ towerLeftAug a.hom b.hom ⋙ augmentedDifferentials (a.hom ≫ b.hom)
    let N := Y ⋙ towerRightAug a.hom b.hom ⋙ augmentedDifferentials (a.hom ≫ b.hom)
    let l := generator ((towerLeftAug a.hom b.hom).obj (Y.obj n₀)) (op V)
    let q := generator ((towerRightAug a.hom b.hom).obj (Y.obj n₁)) (op V)
    let row := cotangentTowerRow a b
    ∀ (x y : (Y.obj n₀).left.left.right.obj (op V))
      (u v : (Y.obj n₁).left.right.right.obj (op V)),
      f 0 u = j x → f 0 v = j y → f 1 u = f 1 v →
      (row.X₂.d (-1) 0).val.app (op V) ((towerCochainSection R N 1).app (op V) (q u - q v)) =
        (row.f.f 0).val.app (op V) ((towerCochainSection R M 0).app (op V) (l x - l y)) := by
  intro Y n₀ n₁ j f M N l q row x y u v hu hv he
  let g := towerDifferentialsMap a.hom b.hom
  let z : (Y.obj n₀).left.right.right.obj (op V) → (N.obj n₀).obj (op V) := generator ((towerRightAug a.hom b.hom).obj (Y.obj n₀)) (op V)
  have hn (i : Fin 2) (t : (Y.obj n₁).left.right.right.obj (op V)) :
      (SimplicialObject.δ N i).app (op V) (q t) = z (f i t) :=
    augmentedModuleMap_generator ((towerRightAug a.hom b.hom).map
      (Y.map (SimplexCategory.δ i).op)) (op V) t
  have hj (t : (Y.obj n₀).left.left.right.obj (op V)) :
      (g.app n₀).app (op V) (l t) = z (j t) :=
    augmentedModuleMap_generator ((towerAugMap a.hom b.hom).app (Y.obj n₀)) (op V) t
  have h : (SimplicialObject.δ N (0 : Fin 2)).app (op V) (q u - q v) -
      (SimplicialObject.δ N (1 : Fin 2)).app (op V) (q u - q v) = (g.app n₀).app (op V) (l x - l y) := by
    have hface (i : Fin 2) :
        (SimplicialObject.δ N i).app (op V) (q u - q v) = z (f i u) - z (f i v) :=
      (map_sub ((SimplicialObject.δ N i).app (op V)).hom (q u) (q v)).trans
        (congrArg₂ (· - ·) (hn i u) (hn i v))
    have hleft : (g.app n₀).app (op V) (l x - l y) = z (j x) - z (j y) :=
      (map_sub ((g.app n₀).app (op V)).hom (l x) (l y)).trans
        (congrArg₂ (· - ·) (hj x) (hj y))
    refine (congrArg₂ (· - ·) (hface 0) (hface 1)).trans (Eq.trans ?_ hleft.symm)
    exact (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (congrArg z hu) (congrArg z hv))
      (sub_eq_zero.mpr (congrArg z he))).trans (sub_zero _)
  have h' : ((SimplicialObject.δ N (0 : Fin 2) - SimplicialObject.δ N (1 : Fin 2)).app (op V)) (q u - q v) =
      (g.app n₀).app (op V) (l x - l y) := h
  exact (congrArg (fun k => k.app (op V) (q u - q v)) (towerCochainSection_d R N)).trans
    ((congrArg ((towerCochainSection R N 0).app (op V)) h').trans
      (congrArg (fun k => k.app (op V) (l x - l y)) (towerCochainSection_map R M N g 0)).symm)

end HodgeAtoms.Stack

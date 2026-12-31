module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_relation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafCotangent
universe w

/-- The middle lift of a kernel section maps to its standard conormal
generator in the opcycles of the relative cotangent complex. -/
theorem towerBoundary_image
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R)
    (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b)
    (hr : IsCotangentTowerComparison a b r)
    (V : C) (s : P.obj.obj (op V)) (hs : b.hom.app (op V) s = 0) :
    let Y := towerStages a.hom b.hom
    let Z := presheafCotangentAugmentedStages b.hom
    let n₀ := op (SimplexCategory.mk 0)
    let n₁ := op (SimplexCategory.mk 1)
    let j := (Y.obj n₀).left.hom.right.app (op V)
    let aug := (Y.obj n₀).hom.left.right.app (op V)
    let f (i : Fin 2) := (Y.map (SimplexCategory.δ i).op).left.right.right.app (op V)
    let N := Y ⋙ towerRightAug a.hom b.hom ⋙ augmentedDifferentials (a.hom ≫ b.hom)
    let q := generator ((towerRightAug a.hom b.hom).obj (Y.obj n₁)) (op V)
    let L := cotangentCochainComplexOfSheafMap b
    let row := cotangentTowerRow a b
    ∀ (x y : (Y.obj n₀).left.left.right.obj (op V)), aug x = s → aug y = 0 →
    ∃ (u v : (Y.obj n₁).left.right.right.obj (op V)),
      f 0 u = j x ∧ f 0 v = j y ∧ f 1 u = f 1 v ∧
      ((row.g ≫ r).f (-1) ≫ L.pOpcycles (-1)).val.app (op V)
          ((towerCochainSection R N 1).app (op V) (q u - q v)) =
        (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue b V s) := by
  intro Y Z n₀ n₁ j aug f N q L row x y hx hy
  obtain ⟨u, v, hu, hv, huv, hgen⟩ := towerConormalGenerator_faces a b V s hs x y hx hy
  obtain ⟨ψ, w, hn, _, hc, hw, hrw⟩ := hr
  refine ⟨u, v, hu, hv, huv, ?_⟩
  let T := presheafCotangentSimplicialModule b.hom
  let K := (AlgebraicTopology.alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap b)
  let e := (K.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
  let ν := (towerCochainSection R N 1).app (op V)
  let ρ := ((row.g ≫ r).f (-1)).val.app (op V)
  let ξ (t : (Y.obj n₁).left.right.right.obj (op V)) :=
    cotangentSheafGenerator b 1 V ((ψ n₁).app (op V) t)
  have h (t : (Y.obj n₁).left.right.right.obj (op V)) :
      ρ (ν (q t)) = e.val.app (op V) (ξ t) := by
    have eq : row.g ≫ r = (towerCochainFunctor R).map w := hrw
    dsimp only [ρ]
    rw [eq]
    refine (congrArg (fun m => m.app (op V) (q t)) (towerCochainSection_map R N T w 1)).trans ?_
    refine (congrArg ((towerCochainSection R T 1).app (op V)) (hw n₁ (op V) t)).trans ?_
    rw [towerCochainSection_eq]
    exact congrArg (e.val.app (op V)) (cotangentSheafGenerator_eq b 1 V ((ψ n₁).app (op V) t)).symm
  have hsub : ρ (ν (q u - q v)) = e.val.app (op V) (ξ u - ξ v) := by
    exact (congrArg ρ (map_sub ν.hom (q u) (q v))).trans
      ((map_sub ρ.hom _ _).trans ((congrArg₂ (· - ·) (h u) (h v)).trans
        (map_sub (e.val.app (op V)).hom _ _).symm))
  exact (congrArg ((L.pOpcycles (-1)).val.app (op V)) hsub).trans (hgen ψ hn hc)

end HodgeAtoms.Stack

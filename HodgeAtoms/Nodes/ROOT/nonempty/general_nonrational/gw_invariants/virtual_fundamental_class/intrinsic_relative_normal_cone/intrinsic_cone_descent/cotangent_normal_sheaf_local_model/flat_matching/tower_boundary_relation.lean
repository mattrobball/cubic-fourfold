module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_image.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.opcycle_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.section_boundary
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row_short_exact
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_iso.api

public section
open CategoryTheory Opposite DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe w

/-- In the polynomial tower the boundary of the conormal cycle of a
relation is the class of the difference of the differential generators
corresponding to the relation and to zero. -/
theorem cotangentTower_boundary_relation
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b)
    (hr : IsCotangentTowerComparison a b r)
    (V : C) (s : P.obj.obj (op V)) (hs : b.hom.app (op V) s = 0) :
    let Y := towerStages a.hom b.hom
    let n₀ := op (SimplexCategory.mk 0)
    let aug := (Y.obj n₀).hom.left.right.app (op V)
    let M := Y ⋙ towerLeftAug a.hom b.hom ⋙ augmentedDifferentials (a.hom ≫ b.hom)
    let l := generator ((towerLeftAug a.hom b.hom).obj (Y.obj n₀)) (op V)
    let L := cotangentCochainComplexOfSheafMap b
    let S := cotangentTowerRow a b
    let hS := cotangentTowerRow_shortExact a b
    let H := homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)
    let π := L.homologyπ (-1) ≫ (homologyFunctorFactors _ (-1)).inv.app L
    letI := towerThirdSheaf_isIso a b r hr
    let t := H.map (inv (Q.map r)) ≫ (homologyFunctorFactors _ (-1)).hom.app S.X₃
    ∀ (x y : (Y.obj n₀).left.left.right.obj (op V)), aug x = s → aug y = 0 →
    ∀ z : (L.cycles (-1)).val.obj (op V),
      (L.iCycles (-1)).val.app (op V) z = cotangentConormalCycleValue b V s →
    ∃ u : (S.X₁.cycles 0).val.obj (op V),
      (S.X₁.iCycles 0).val.app (op V) u =
        (towerCochainSection R M 0).app (op V) (l x - l y) ∧
      (π ≫ t ≫ hS.δ (-1) 0 (by decide)).val.app (op V) z =
        (S.X₁.homologyπ 0).val.app (op V) u := by
  intro Y n₀ aug M l L S hS H π t x y hx hy z hz
  have hi := towerThirdSheaf_isIso a b r hr
  obtain ⟨p, q, hp, hq, he, him⟩ := towerBoundary_image a b r hr V s hs x y hx hy
  have hd := towerBoundary_differential a b V x y p q hp hq he
  let N := Y ⋙ towerRightAug a.hom b.hom ⋙ augmentedDifferentials (a.hom ≫ b.hom)
  let g := generator ((towerRightAug a.hom b.hom).obj
    (Y.obj (op (SimplexCategory.mk 1)))) (op V)
  let m := (towerCochainSection R N 1).app (op V) (g p - g q)
  obtain ⟨c, u, hc, hu, ht⟩ := sheafBoundary_lift_opcycles hS r V z m
    ((towerCochainSection R M 0).app (op V) (l x - l y)) hd
    (him.trans (congrArg ((L.pOpcycles (-1)).val.app (op V)) hz.symm))
  refine ⟨u, hu, ?_⟩
  have h := sheafBoundary_lift_section hS V c m u hc
    ((congrArg ((S.f.f 0).val.app (op V)) hu).trans hd.symm)
  exact (congrArg ((hS.δ (-1) 0 (by decide)).val.app (op V)) ht).trans h

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_square
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (ι map)

set_option backward.isDefEq.respectTransparency false in
/-- Both chart projections of a point factor through the restriction of the
common ambient point along a prescribed factorization of its base map. -/
theorem regularSpecialization_firstArrows {X B Y : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X B} (t : StackInGroupoids.Hom B Y)
    (W V C : RelativeConeEmbeddingChart p)
    (a : NormalSheafChartChange p coneSchemeMapComp C W)
    (b : NormalSheafChartChange p coneSchemeMapComp C V)
    {x : X.toSchPseudofunctor.CoGrothendieck} (r : x ⟶ C.point)
    {A B' : Y.toSchPseudofunctor.CoGrothendieck}
    (R : (map t).obj (schemePointObject W.toTarget) ⟶ A)
    (S : (map t).obj (schemePointObject V.toTarget) ⟶ B')
    {y : Y.toSchPseudofunctor.CoGrothendieck}
    (θ : y ⟶ (map t).obj ((map p).obj x))
    {H : Scheme.{0}} (h : H ⟶ C.P) (l : x.base ⟶ H) (hl : l ≫ h = r.base ≫ C.i) :
    let pt := fun (D : RelativeConeEmbeddingChart p)
      (q : NormalSheafChartChange p coneSchemeMapComp C D) =>
      (show C.point ⟶ D.point from
        (ι X.toSchPseudofunctor C.U).map ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) ≫
          (map D.toSource).map (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap)))
    let edge := fun D : RelativeConeEmbeddingChart p =>
      (show (map p).obj D.point ⟶ schemePointObject D.toTarget from
        (ι B.toSchPseudofunctor D.U).map ((D.overTarget.inv.as.app ⟨op D.U⟩).toNatTrans.app ⟨⟨𝟙 D.U⟩⟩) ≫
          (map D.toTarget).map (schemeStackHomT D.U (𝟙 D.U ≫ D.i)))
    let z : B.toSchPseudofunctor.CoGrothendieck :=
      ⟨H, (B.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (schemePointObject C.toTarget).fiber⟩
    let j := (map t).obj z
    ∃ (F : j ⟶ A) (G : j ⟶ B') (d : y ⟶ j),
      F.base = h ≫ a.ambient.ambientMap ≫ R.base ∧
      G.base = h ≫ b.ambient.ambientMap ≫ S.base ∧ d.base = θ.base ≫ l ∧
      d ≫ F = θ ≫ (map t).map ((map p).map (r ≫ pt W a) ≫ edge W) ≫ R ∧
      d ≫ G = θ ≫ (map t).map ((map p).map (r ≫ pt V b) ≫ edge V) ≫ S := by
  intro pt edge z j
  obtain ⟨-,hc,-,u,hu,eu⟩ := regularSpecialization_pointSquare C W a
  obtain ⟨-,-,-,v,hv,ev⟩ := regularSpecialization_pointSquare C V b
  let i : z ⟶ schemePointObject C.toTarget := ⟨h, 𝟙 _⟩
  change (edge C).base = C.i at hc
  have he : l ≫ i.base = ((map p).map r ≫ edge C).base := by
    change l ≫ h = r.base ≫ (edge C).base
    rw [hc, hl]
  obtain ⟨k,hk,ek⟩ := StackBigFlatSite.factor_over _ B.isGroupoid
    ((map p).map r ≫ edge C) i l he
  refine ⟨(map t).map (i ≫ u) ≫ R, (map t).map (i ≫ v) ≫ S, θ ≫ (map t).map k, ?_, ?_, ?_, ?_, ?_⟩
  · change (h ≫ u.base) ≫ R.base = _
    rw [hu, Category.assoc]
  · change (h ≫ v.base) ≫ S.base = _
    rw [hv, Category.assoc]
  · change θ.base ≫ k.base = _
    rw [hk]
  · change edge C ≫ u = (map p).map (pt W a) ≫ edge W at eu
    rw [Category.assoc, ← Category.assoc ((map t).map k), ← Functor.map_comp,
      ← Category.assoc k, ek, Category.assoc _ (edge C), eu, Functor.map_comp (map p) r,
      Category.assoc]
  · change edge C ≫ v = (map p).map (pt V b) ≫ edge V at ev
    rw [Category.assoc, ← Category.assoc ((map t).map k), ← Functor.map_comp,
      ← Category.assoc k, ek, Category.assoc _ (edge C), ev, Functor.map_comp (map p) r,
      Category.assoc]
end HodgeAtoms.Stack

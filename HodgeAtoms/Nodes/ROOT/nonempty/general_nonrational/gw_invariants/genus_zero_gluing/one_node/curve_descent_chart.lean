module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- A chart of a marked family over `V → U` moves along a cartesian map of total spaces over
`U → T` to a chart of the target family over the composite `V → U → T`, compatibly with the
first projection to the total space. -/
theorem isCurveChart_of_cartesian {T U V : Scheme.{u}} {n : ℕ}
    {A : MarkedCurveFamily T n} {B : MarkedCurveFamily U n} {u : U ⟶ T} {v : V ⟶ U}
    {P : PointedPrestableFamily V n} {c : Chart(B, v) ≅ yoneda.obj P.total}
    (hc : IsCurveChart B v P c) {θ : B.space.left.obj ⟶ A.space.left.obj}
    (hpbθ : IsPullback θ B.space.hom.hom A.space.hom.hom (yoneda.map u))
    (hm : ∀ j, (B.marking j).hom ≫ θ = yoneda.map u ≫ (A.marking j).hom) :
    ∃ c' : Chart(A, v ≫ u) ≅ yoneda.obj P.total, IsCurveChart A (v ≫ u) P c' ∧
      c'.inv ≫ pullback.fst A.space.hom.hom (yoneda.map (v ≫ u)) =
        c.inv ≫ pullback.fst B.space.hom.hom (yoneda.map v) ≫ θ := by
  have hcond : yoneda.map (v ≫ u) = yoneda.map v ≫ yoneda.map u := yoneda.map_comp v u
  have S2 : IsPullback (pullback.fst B.space.hom.hom (yoneda.map v))
      (pullback.snd B.space.hom.hom (yoneda.map v)) B.space.hom.hom (yoneda.map v) :=
    IsPullback.of_hasPullback _ _
  have S12 : IsPullback (pullback.fst B.space.hom.hom (yoneda.map v) ≫ θ)
      (pullback.snd B.space.hom.hom (yoneda.map v)) A.space.hom.hom (yoneda.map (v ≫ u)) := by
    rw [hcond]
    exact S2.paste_horiz hpbθ
  let epb := (IsPullback.of_hasPullback A.space.hom.hom
    (yoneda.map (v ≫ u))).isoIsPullback _ _ S12
  have hii : (epb ≪≫ c).inv ≫ pullback.fst A.space.hom.hom (yoneda.map (v ≫ u)) =
      c.inv ≫ pullback.fst B.space.hom.hom (yoneda.map v) ≫ θ := by
    calc (epb ≪≫ c).inv ≫ pullback.fst A.space.hom.hom (yoneda.map (v ≫ u))
        = c.inv ≫ (epb.inv ≫ pullback.fst A.space.hom.hom (yoneda.map (v ≫ u))) := rfl
      _ = c.inv ≫ (pullback.fst B.space.hom.hom (yoneda.map v) ≫ θ) := by
          rw [IsPullback.isoIsPullback_inv_fst _ _ _ S12]
      _ = c.inv ≫ pullback.fst B.space.hom.hom (yoneda.map v) ≫ θ := rfl
  refine ⟨epb ≪≫ c, ⟨?_, ?_⟩, hii⟩
  · calc (epb ≪≫ c).hom ≫ yoneda.map P.toBase
        = epb.hom ≫ (c.hom ≫ yoneda.map P.toBase) := rfl
      _ = epb.hom ≫ pullback.snd B.space.hom.hom (yoneda.map v) := by rw [hc.toBase]
      _ = pullback.snd A.space.hom.hom (yoneda.map (v ≫ u)) :=
          IsPullback.isoIsPullback_hom_snd _ _ _ S12
  · intro j
    calc yoneda.map (P.marking j) ≫ (epb ≪≫ c).inv ≫
          pullback.fst A.space.hom.hom (yoneda.map (v ≫ u))
        = (yoneda.map (P.marking j) ≫ c.inv ≫
            pullback.fst B.space.hom.hom (yoneda.map v)) ≫ θ := by
          rw [hii]
          simp only [Category.assoc]
      _ = (yoneda.map v ≫ (B.marking j).hom) ≫ θ := by rw [hc.marking j]
      _ = yoneda.map (v ≫ u) ≫ (A.marking j).hom := by
          rw [Category.assoc, hm j, ← Category.assoc, ← yoneda.map_comp]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.arrow_cartesian
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.schematic_chart

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Given an arrow of the marked curve stack and a schematic cotangent chart of its
target, a lift of the arrow over the chart base produces a pointed prestable model of
the source family with compatible base map and markings. -/
theorem markedLift_schematic_of_factor {n : ℕ}
    {x y : (markedCurveStack.{u} n).CoGrothendieck}
    (t : x ⟶ y)
    (c : MarkedCotangentChart (familyOf y.fiber))
    (g : x.base ⟶ c.U) (hg : g ≫ c.f = t.base) :
    ∃ (P : PointedPrestableFamily x.base n)
      (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total),
      e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom ∧
      ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom := by
  let F := familyOf x.fiber
  let G := familyOf y.fiber
  let P : PointedPrestableFamily x.base n := c.P.pullback g
  let c' : yoneda.obj P.total ⟶ G.space.left.obj :=
    yoneda.map (pullback.fst c.P.toBase g) ≫ c.c
  have hcart : IsPullback c' (yoneda.map P.toBase) G.space.hom.hom (yoneda.map t.base) := by
    dsimp only [P, c']
    rw [← hg]
    erw [Functor.map_comp]
    exact (IsPullback.map yoneda (IsPullback.of_hasPullback c.P.toBase g)).paste_horiz c.cart
  have hmarks : ∀ j, yoneda.map (P.marking j) ≫ c' =
      yoneda.map t.base ≫ (G.marking j).hom := by
    intro j
    dsimp only [P, c']
    rw [← hg]
    erw [← Category.assoc, ← Functor.map_comp, c.P.pullback_marking_fst,
      Functor.map_comp, Category.assoc, c.marks, Functor.map_comp, Category.assoc]
  let p : F.space.left.obj ⟶ G.space.left.obj :=
    (familyHom t.fiber).left.hom ≫
      pullback.fst G.space.hom.hom (AlgSpace.ofScheme.map t.base).hom
  have hp : IsPullback p F.space.hom.hom G.space.hom.hom (yoneda.map t.base) := by
    simpa only [F, G, p] using (markedLift_arrow_cartesian t).1
  have hpm : ∀ j, (F.marking j).hom ≫ p =
      yoneda.map t.base ≫ (G.marking j).hom := by
    intro j
    simpa only [F, G, p] using (markedLift_arrow_cartesian t).2 j
  let e : F.space.left.obj ≅ yoneda.obj P.total :=
    hp.isoIsPullback G.space.left.obj (yoneda.obj x.base) hcart
  have hesnd : e.hom ≫ yoneda.map P.toBase = F.space.hom.hom :=
    hp.isoIsPullback_hom_snd G.space.left.obj (yoneda.obj x.base) hcart
  have hifst : e.inv ≫ p = c' :=
    hp.isoIsPullback_inv_fst G.space.left.obj (yoneda.obj x.base) hcart
  have hisnd : e.inv ≫ F.space.hom.hom = yoneda.map P.toBase :=
    hp.isoIsPullback_inv_snd G.space.left.obj (yoneda.obj x.base) hcart
  refine ⟨P, e, ?_, ?_⟩
  · exact hesnd
  · intro j
    apply hp.hom_ext
    · calc
        (yoneda.map (P.marking j) ≫ e.inv) ≫ p
            = yoneda.map (P.marking j) ≫ (e.inv ≫ p) := by rw [Category.assoc]
        _ = yoneda.map (P.marking j) ≫ c' := by rw [hifst]
        _ = yoneda.map t.base ≫ (G.marking j).hom := hmarks j
        _ = (F.marking j).hom ≫ p := (hpm j).symm
    · calc
        (yoneda.map (P.marking j) ≫ e.inv) ≫ F.space.hom.hom
            = yoneda.map (P.marking j) ≫ (e.inv ≫ F.space.hom.hom) := by rw [Category.assoc]
        _ = yoneda.map (P.marking j) ≫ yoneda.map P.toBase := by rw [hisnd]
        _ = yoneda.map (P.marking j ≫ P.toBase) := by rw [← Functor.map_comp]
        _ = yoneda.map (𝟙 x.base) := by rw [P.marking_comp_toBase]
        _ = 𝟙 (yoneda.obj x.base) := by rw [CategoryTheory.Functor.map_id]
        _ = (F.marking j).hom ≫ F.space.hom.hom := by
              have hmk : (F.marking j).hom ≫ F.space.hom.hom =
                  𝟙 (AlgSpace.ofScheme.obj x.base).obj :=
                congrArg
                  (fun m : AlgSpace.ofScheme.obj x.base ⟶ AlgSpace.ofScheme.obj x.base => m.hom)
                  (F.marking_comp_hom j)
              exact hmk.symm

end HodgeAtoms.Stack

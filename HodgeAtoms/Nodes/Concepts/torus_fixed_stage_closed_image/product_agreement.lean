module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.generic_descent
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Equality of two natural families of lifts on pairs of points can be checked
over the generic fibre. The test schemes themselves need not be reduced or flat. -/
theorem separated_lifts_on_pairs_eq {B K P : Scheme.{u}} [IrreducibleSpace B]
    [Stacks.AlgebraicGeometry.IsNormal B] (j : K ⟶ B) (hj : genericPoint B ∈ Set.range j)
    (T : Over B) [Smooth T.hom]
    {I : SchemePresheaf.{u}} (q : I ⟶ yoneda.obj P) (hsep : IsSeparatedHom q)
    (m n : ∀ (D : Over B), (D ⟶ T) → (D ⟶ T) → (yoneda.obj D.left ⟶ I))
    (hm : ∀ {D E : Over B} (f : E ⟶ D) (a b : D ⟶ T),
      yoneda.map f.left ≫ m D a b = m E (f ≫ a) (f ≫ b))
    (hn : ∀ {D E : Over B} (f : E ⟶ D) (a b : D ⟶ T),
      yoneda.map f.left ≫ n D a b = n E (f ≫ a) (f ≫ b))
    (hq : ∀ D a b, m D a b ≫ q = n D a b ≫ q)
    (hg : ∀ (D : Over B) (v : D.left ⟶ K), v ≫ j = D.hom →
      ∀ a b, m D a b = n D a b) :
    ∀ D a b, m D a b = n D a b := by
  let p := T.hom
  let M := Over.mk (pullback.fst p p ≫ p)
  let x : M ⟶ T := Over.homMk (pullback.fst p p)
  let y : M ⟶ T := Over.homMk (pullback.snd p p) pullback.condition.symm
  have hs : Smooth M.hom := by
    change Smooth (pullback.fst T.hom T.hom ≫ T.hom)
    infer_instance
  have hN := Stacks.AlgebraicGeometry.isNormal_of_smooth M.hom
  have hu : m M x y = n M x y := by
    let t := yoneda.preimage (n M x y ≫ q)
    have ht : n M x y ≫ q = yoneda.map t := (yoneda.map_preimage _).symm
    refine separated_lifts_eq_of_generic j hj M.hom q hsep _ _ t ((hq M x y).trans ht) ht ?_
    let E := Over.mk (pullback.fst M.hom j ≫ M.hom)
    let f : E ⟶ M := Over.homMk (pullback.fst M.hom j)
    exact (hm f x y).trans ((hg E (pullback.snd M.hom j) pullback.condition.symm
      (f ≫ x) (f ≫ y)).trans (hn f x y).symm)
  intro D a b
  let l := pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm)
  have hx : l ≫ x.left = a.left := pullback.lift_fst _ _ _
  have hy : l ≫ y.left = b.left := pullback.lift_snd _ _ _
  let f : D ⟶ M := Over.homMk l (by rw [← Over.w x, ← Category.assoc, hx, Over.w])
  have ha : f ≫ x = a := Over.OverMorphism.ext hx
  have hb : f ≫ y = b := Over.OverMorphism.ext hy
  have e := hm f x y
  rw [hu, hn, ha, hb] at e
  exact e.symm

end HodgeAtoms.Stack

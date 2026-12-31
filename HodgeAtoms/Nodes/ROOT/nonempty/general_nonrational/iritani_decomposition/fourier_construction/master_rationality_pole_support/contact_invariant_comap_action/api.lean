module

public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open scoped MonObj

namespace HodgeAtoms

universe u

attribute [local irreducible] Scheme.IdealSheafData.comap TargetPresheafAction.ofModObj

/-- An invariant ideal stays invariant under the action of every generalized point. -/
theorem contact_invariant_comap_action {S : Scheme.{u}} (G : Grp (Over S))
    (Y : Over S) [ModObj G.X Y] (D : Y.left.IdealSheafData)
    (h : D.comap γ[G.X, Y].left = D.comap (CartesianMonoidalCategory.snd G.X Y).left)
    (V : Over S) (g : (yonedaGrp.obj G).obj (op V)) :
    D.comap (((TargetPresheafAction.ofModObj G Y).act V g).hom ≫ pullback.fst Y.hom V.hom) =
      D.comap (pullback.fst Y.hom V.hom) := by
  have aux {P : Over S} (a : P ⟶ G.X) (y : P ⟶ Y) :
      D.comap (a • y).left = D.comap y.left := by
    let p := CartesianMonoidalCategory.lift a y
    rw [Hom.smul_def, Over.comp_left, Scheme.IdealSheafData.comap_comp, h,
      ← Scheme.IdealSheafData.comap_comp]
    have hp : p ≫ CartesianMonoidalCategory.snd G.X Y = y :=
      CartesianMonoidalCategory.lift_snd _ _
    have he := congrArg Over.Hom.left hp
    rw [Over.comp_left] at he
    rw [he]
  rw [ofModObj_act_fst G Y V (g : V ⟶ G.X)]
  let P : Over S := Over.mk (pullback.snd Y.hom V.hom ≫ V.hom)
  let q : P ⟶ V := Over.homMk (pullback.snd Y.hom V.hom)
  let y : P ⟶ Y := Over.homMk (pullback.fst Y.hom V.hom) pullback.condition
  exact aux (q ≫ (g : V ⟶ G.X)) y

end HodgeAtoms

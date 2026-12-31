module

public import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection

public section

open CategoryTheory AlgebraicGeometry Limits
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Evaluate the target automorphism on a test point given by its two projections. -/
theorem schemeTargetAction_point {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] (U : Over S) (g : U ⟶ T.X) {V : Over S}
    (b : V.left ⟶ pullback Y.hom U.hom) (v : V ⟶ U) (x : V ⟶ Y)
    (hv : b ≫ pullback.snd Y.hom U.hom = v.left)
    (hx : b ≫ pullback.fst Y.hom U.hom = x.left) :
    b ≫ ((TargetPresheafAction.ofModObj T Y).act U g).hom ≫ pullback.fst Y.hom U.hom =
      ((v ≫ g) • x).left := by
  let P : Over S := Over.mk (pullback.snd Y.hom U.hom ≫ U.hom)
  let q : P ⟶ U := Over.homMk (pullback.snd Y.hom U.hom)
  let y : P ⟶ Y := Over.homMk (pullback.fst Y.hom U.hom) pullback.condition
  let i : V ⟶ P := Over.homMk b (by
    change b ≫ pullback.snd Y.hom U.hom ≫ U.hom = V.hom
    rw [← Category.assoc, hv, Over.w])
  have hq : i ≫ q = v := Over.OverMorphism.ext hv
  have hy : i ≫ y = x := Over.OverMorphism.ext hx
  have he : i ≫ ((q ≫ g) • y) = (v ≫ g) • x := by
    rw [ModObj.comp_smul, ← Category.assoc, hq, hy]
  rw [ofModObj_act_fst]
  exact congrArg Over.Hom.left he

end HodgeAtoms

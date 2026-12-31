module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- Restriction in the stable-map stack pulls back the source curve and preserves
the composite map from the curve to the fixed target. -/
theorem stableMapRestriction_cartesian (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint V.over))
    {T T' : Scheme.{0}} (t : T' ⟶ T)
    (u : (stableMapDMRealization V n β).X.toSchPseudofunctor.obj ⟨op T⟩) :
    let u' := ((stableMapDMRealization V n β).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj u
    let f := u.1.fiber.obj.of.obj
    let g := u'.1.fiber.obj.of.obj
    ∃ q : g.curve.total ⟶ f.curve.total,
      IsPullback q (g.curve.toBase ≫ eqToHom u'.2) (f.curve.toBase ≫ eqToHom u.2) t ∧
      q ≫ f.map ≫ pullback.fst V.structureMap u.1.base.hom =
        g.map ≫ pullback.fst V.structureMap u'.1.base.hom := by
  rcases u with ⟨⟨S, x⟩, h⟩
  change S.left = T at h
  subst T
  let a : Over.mk (t ≫ S.hom) ⟶ S := Over.homMk t rfl
  obtain ⟨q, hq, _⟩ := markedMapPullback_exists V.over n
  have square := hq a x.obj
  refine ⟨q a x.obj, ?_, square.2.2⟩
  have withId {P X Y Z : Scheme.{0}} {l : P ⟶ X} {r : P ⟶ Y} {b : X ⟶ Z} {s : Y ⟶ Z}
      (H : IsPullback l r b s) : IsPullback l (r ≫ 𝟙 Y) (b ≫ 𝟙 Z) s := by
    rw [Category.comp_id, Category.comp_id]
    exact H
  exact withId square.1

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

import TauCeti.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_comparison_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_rigid_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_pull_hom

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

open MarkedCurveSections


universe u

/-- Comparisons need only be supplied on members of an étale cover,
provided the source is rigid on their refinements. -/
theorem forgettingComparison_glue_of_cover {n : ℕ} {S Z : Scheme.{u}}
    {X Y : Family n S}
    (r : (familyOf X).space.left.obj ⟶ yoneda.obj Z)
    (c : (familyOf Y).space.left.obj ⟶ yoneda.obj Z)
    (cover : Scheme.Cover.{u} Scheme.etalePrecoverage S)
    (hloc : ∀ j : cover.I₀, let g := cover.f j
      ∃ a : ((markedCurveStack n).map g.op.toLoc).toFunctor.obj X ⟶
          ((markedCurveStack n).map g.op.toLoc).toFunctor.obj Y,
        (familyHom a).left.hom ≫ pullback.fst (familyOf Y).space.hom.hom (yoneda.map g) ≫ c =
          pullback.fst (familyOf X).space.hom.hom (yoneda.map g) ≫ r)
    (hrig : ∀ (j : cover.I₀) ⦃T : Scheme.{u}⦄ (h : T ⟶ cover.X j),
      let g := h ≫ cover.f j
      let A := (familyOf X).pullback g
      let p := pullback.fst (familyOf X).space.hom.hom (yoneda.map g) ≫ r
      ∀ e : A ≅ A, e.hom.1.left.hom ≫ p = p → e = Iso.refl _) :
    ∃! a : X ⟶ Y, (familyHom a).left.hom ≫ c = r := by
  have hcov : Sieve.ofArrows cover.X cover.f ∈ Scheme.fppfTopology S :=
    Scheme.etaleTopology_le_fppfTopology S cover.mem_grothendieckTopology
  apply forgettingComparison_glue r c hcov
  intro T g hg
  obtain ⟨j, h, rfl⟩ := (Sieve.mem_ofArrows_iff cover.X cover.f g).mp hg
  obtain ⟨a, ha⟩ := hloc j
  have hp := forgettingPullHom_over r c (cover.f j) h _ rfl a ha
  refine ⟨_, hp, fun b hb => ?_⟩
  refine forgettingComparison_unique_of_rigid _ _ ?_ b _ hb hp
  exact hrig j h

end HodgeAtoms.Stack

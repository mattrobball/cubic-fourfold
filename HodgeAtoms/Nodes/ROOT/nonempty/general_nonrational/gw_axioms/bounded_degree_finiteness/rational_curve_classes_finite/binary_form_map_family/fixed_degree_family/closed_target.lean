module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family.closed_target.projective_line_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.fixed_degree_family.closed_target.pullback


@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Restrict a given family to a closed parameter subscheme that captures every field-valued
fibre factoring through the closed target. -/
@[blueprint "binary_form_closed_target"]
theorem binaryFormClosedTarget {k : Type} [Field k] {B Y X : Scheme.{0}}
    (G : ℙ(Fin 2; B) ⟶ X) (j : Y ⟶ X) [IsClosedImmersion j] :
    let S := Spec (.of k)
    let baseMap := fun {D E : Scheme.{0}} (t : D ⟶ E) =>
      (pullback.map (terminal.from D) (terminal.from _)
        (terminal.from E) (terminal.from _) t (𝟙 _) (𝟙 _)
        (terminal.hom_ext _ _) (terminal.hom_ext _ _) :
        ℙ(Fin 2; D) ⟶ ℙ(Fin 2; E))
    ∃ (T : Scheme.{0}) (i : T ⟶ B) (_ : IsClosedImmersion i) (F : ℙ(Fin 2; T) ⟶ Y),
      F ≫ j = baseMap i ≫ G ∧
      ∀ (b : S ⟶ B) (g : ℙ(Fin 2; S) ⟶ Y), g ≫ j = baseMap b ≫ G →
        ∃ t : S ⟶ T, t ≫ i = b ∧ g = baseMap t ≫ F := by
  intro S baseMap
  obtain ⟨Z, ι, u, hι, hpull, hLift⟩ :=
    binaryFormClosedTargetPullback G j
  have hbaseMap : ∀ {D E : Scheme.{0}} (t : D ⟶ E),
      baseMap t =
        (pullback.map (terminal.from D) (terminal.from _) (terminal.from E) (terminal.from _)
          t (𝟙 _) (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _) :
          ℙ(Fin 2; D) ⟶ ℙ(Fin 2; E)) := by
    intro D E t
    rfl
  obtain ⟨T, i, hi, v, hv, hcover⟩ :=
    binaryFormClosedTargetProjectiveLineLocus ι hι baseMap hbaseMap
  refine ⟨T, i, hi, v ≫ u, ?_, ?_⟩
  · rw [Category.assoc, ← hpull, ← Category.assoc, hv]
    rfl
  · intro b g hgj
    obtain ⟨z, hzι, hzu⟩ := hLift (baseMap b) g hgj
    obtain ⟨t, hti, hzt⟩ := hcover S b z hzι
    refine ⟨t, hti, ?_⟩
    rw [← hzu, hzt]
    rfl

end HodgeAtoms

module

public import TauCeti.AlgebraicGeometry.Limits.Sigma
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.pushout_legs

public section
open CategoryTheory Limits AlgebraicGeometry
namespace HodgeAtoms

/-- A disjoint union of scheme pushouts along closed immersions is a pushout with all four
arrows closed immersions. -/
theorem nodeChartPushout {I : Type} {S X Y P : I → Scheme.{0}}
    (a : ∀ i, S i ⟶ X i) (b : ∀ i, S i ⟶ Y i)
    (l : ∀ i, X i ⟶ P i) (r : ∀ i, Y i ⟶ P i)
    [∀ i, IsClosedImmersion (a i)] [∀ i, IsClosedImmersion (b i)]
    (h : ∀ i, IsPushout (a i) (b i) (l i) (r i)) :
    IsClosedImmersion (Limits.Sigma.map a) ∧ IsClosedImmersion (Limits.Sigma.map b) ∧
    IsClosedImmersion (Limits.Sigma.map l) ∧ IsClosedImmersion (Limits.Sigma.map r) ∧
    IsPushout (Limits.Sigma.map a) (Limits.Sigma.map b) (Limits.Sigma.map l) (Limits.Sigma.map r) := by
  have ha : IsClosedImmersion (Limits.Sigma.map a) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff a @IsClosedImmersion).2 fun _ => inferInstance
  have hb : IsClosedImmersion (Limits.Sigma.map b) :=
    (IsZariskiLocalAtTarget.sigmaMap_iff b @IsClosedImmersion).2 fun _ => inferInstance
  have hp : IsPushout (Limits.Sigma.map a) (Limits.Sigma.map b) (Limits.Sigma.map l) (Limits.Sigma.map r) := by
    refine IsPushout.mk' ?_ ?_ ?_
    · apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_map_assoc, Sigma.ι_map_assoc, Sigma.ι_map, Sigma.ι_map,
        ← Category.assoc, (h i).w, Category.assoc]
    · intro T f g hl hr
      apply Sigma.hom_ext
      intro i
      apply (h i).hom_ext
      · simpa only [Sigma.ι_map_assoc] using congrArg (Sigma.ι X i ≫ ·) hl
      · simpa only [Sigma.ι_map_assoc] using congrArg (Sigma.ι Y i ≫ ·) hr
    · intro T f g e
      have he (i) : a i ≫ Sigma.ι X i ≫ f = b i ≫ Sigma.ι Y i ≫ g := by
        simpa only [Sigma.ι_map_assoc] using congrArg (Sigma.ι S i ≫ ·) e
      refine ⟨Sigma.desc (fun i => (h i).desc _ _ (he i)), ?_, ?_⟩
      · apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_map_assoc, Sigma.ι_desc, IsPushout.inl_desc]
      · apply Sigma.hom_ext
        intro i
        rw [Sigma.ι_map_assoc, Sigma.ι_desc, IsPushout.inr_desc]
  obtain ⟨hl,hr⟩ := isClosedImmersion_of_isPushout_legs hp
  exact ⟨ha,hb,hl,hr,hp⟩

end HodgeAtoms

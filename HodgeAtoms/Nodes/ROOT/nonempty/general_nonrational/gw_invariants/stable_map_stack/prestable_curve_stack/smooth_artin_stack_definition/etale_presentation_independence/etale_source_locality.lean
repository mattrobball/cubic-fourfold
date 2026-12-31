module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.Fppf
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSourceTopologies.Smooth

public section

open CategoryTheory AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.smooth"]
theorem smooth_of_etale_surjective_comp (W U V : Scheme) (e : W ⟶ U) (f : U ⟶ V) :
    Etale e → Surjective e → Smooth (e ≫ f) → Smooth f := by
  intro he hs hc
  let h_sm_cov : U.Cover (Scheme.precoverage @Smooth) :=
    Scheme.Cover.mkOfCovers PUnit.{1} (fun _ => W) (fun _ => e)
      (fun x => by obtain ⟨y, hy⟩ := hs.surj x; exact ⟨PUnit.unit, y, hy⟩) (fun _ => inferInstance)
  exact MorphismProperty.IsLocalAtSource.of_forall_comp (P := @Smooth)
    (K := Scheme.precoverage @Smooth) h_sm_cov.mem₀
    (by rintro _ _ ⟨i⟩; simpa [h_sm_cov, Scheme.Cover.mkOfCovers] using hc)

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_presentation"]
theorem locallyOfFinitePresentation_of_etale_surjective_comp
    (W U V : Scheme) (e : W ⟶ U) (f : U ⟶ V) :
    Etale e → Surjective e → LocallyOfFinitePresentation (e ≫ f) →
      LocallyOfFinitePresentation f := by
  intro he hs hc
  let h_fppf_cov : U.Cover Scheme.fppfPrecoverage :=
    Scheme.Cover.mkOfCovers PUnit.{1} (fun _ => W) (fun _ => e)
      (fun x => by obtain ⟨y, hy⟩ := hs.surj x; exact ⟨PUnit.unit, y, hy⟩)
      (fun _ => ⟨inferInstance, inferInstance⟩)
  exact MorphismProperty.IsLocalAtSource.of_forall_comp (P := @LocallyOfFinitePresentation)
    (K := Scheme.fppfPrecoverage) h_fppf_cov.mem₀
    (by rintro _ _ ⟨i⟩; simpa [h_fppf_cov, Scheme.Cover.mkOfCovers] using hc)

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_type"]
theorem locallyOfFiniteType_of_etale_surjective_comp
    (W U V : Scheme) (e : W ⟶ U) (f : U ⟶ V) :
    Etale e → Surjective e → LocallyOfFiniteType (e ≫ f) → LocallyOfFiniteType f := by
  intro he hs hc
  let h_fppf_cov : U.Cover Scheme.fppfPrecoverage :=
    Scheme.Cover.mkOfCovers PUnit.{1} (fun _ => W) (fun _ => e)
      (fun x => by obtain ⟨y, hy⟩ := hs.surj x; exact ⟨PUnit.unit, y, hy⟩)
      (fun _ => ⟨inferInstance, inferInstance⟩)
  exact MorphismProperty.IsLocalAtSource.of_forall_comp (P := @LocallyOfFiniteType)
    (K := Scheme.fppfPrecoverage) h_fppf_cov.mem₀
    (by rintro _ _ ⟨i⟩; simpa [h_fppf_cov, Scheme.Cover.mkOfCovers] using hc)

/-- Smoothness, local finite presentation, and local finite type descend along
an étale surjective morphism of schemes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality"]
theorem etale_source_locality :
    ∀ (W U V : Scheme) (e : W ⟶ U) (f : U ⟶ V),
      Etale e → Surjective e →
        (Smooth (e ≫ f) → Smooth f) ∧
          (LocallyOfFinitePresentation (e ≫ f) → LocallyOfFinitePresentation f) ∧
          (LocallyOfFiniteType (e ≫ f) → LocallyOfFiniteType f) := by
  intro W U V e f he hs
  exact ⟨smooth_of_etale_surjective_comp W U V e f he hs,
    ⟨locallyOfFinitePresentation_of_etale_surjective_comp W U V e f he hs,
      locallyOfFiniteType_of_etale_surjective_comp W U V e f he hs⟩⟩

end

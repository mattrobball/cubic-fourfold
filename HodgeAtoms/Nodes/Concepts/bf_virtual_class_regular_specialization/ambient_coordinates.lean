module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_centre
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.etale_centre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.relative_cone_ambient_comparison_data

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry

/-- Locally on a change of relative cone charts, both centres are
obtained by Cartesian etale changes from one closed immersion and its
stabilization by the zero section in relative affine space. -/
theorem regularSpecialization_ambientCoordinates {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {c c' : RelativeConeEmbeddingChart p}
    (d : RelativeConeAmbientComparisonData c c') (z : c'.U) :
    ∃ (W A B : Scheme.{0}) (_ : IsAffine B) (r : W ⟶ c'.U)
      (_ : IsOpenImmersion r) (_ : z ∈ Set.range r)
      (a : A ⟶ c'.P) (b : B ⟶ c.P) (m : W ⟶ A) (n : W ⟶ B)
      (l : ℕ) (f : A ⟶ 𝔸(ULift.{0} (Fin l); B)),
      Etale a ∧ Etale b ∧ Etale f ∧
      a ≫ d.ambientMap = f ≫ (𝔸(ULift.{0} (Fin l); B) ↘ B) ≫ b ∧
      IsPullback m r a c'.i ∧ IsPullback n (r ≫ d.chartMap) b c.i ∧
      IsPullback m (𝟙 _) f (AffineSpace.homOfVector n (fun _ => 0)) := by
  have := c.isClosedImmersion
  have := c'.isClosedImmersion
  have := d.ambientSmooth
  have := d.chartEtale
  obtain ⟨W, A, B, r, hr, ⟨w, hw⟩, a, b, m, n, g, ha, hb, hg, hm, he, sq, sq'⟩ :=
    regularSpecialization_etaleCentre c.i c'.i d.ambientMap d.chartMap d.commutingSquare z
  have hn : AlgebraicGeometry.IsClosedImmersion n :=
    MorphismProperty.of_isPullback sq'.flip c.isClosedImmersion
  obtain ⟨V, hV, hv, U, l, hl, k, f, hf, u, hp, hq, hz⟩ :=
    regularSpecialization_smoothCentre n m g hm w
  refine ⟨_, _, V.toScheme, hV, (n ⁻¹ᵁ V).ι ≫ r, inferInstance, ⟨⟨w, hv⟩, hw⟩,
    l ≫ a, V.ι ≫ b, u, n ∣_ V, k, f, inferInstance, inferInstance, hf, ?_,
    hq.paste_vert sq, ?_, hz⟩
  · rw [Category.assoc, he, ← Category.assoc, hp, Category.assoc, Category.assoc]
  · rw [Category.assoc]
    exact (isPullback_morphismRestrict n V).paste_vert sq'

end HodgeAtoms.Stack

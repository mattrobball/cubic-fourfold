module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.zero_ring
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_variables

public section
open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Stabilization followed by an étale coordinate change is smooth on
double deformations and preserves the ordered parameters and coefficients. -/
theorem regularSpecialization_reesCoordinates {T Y A W : Scheme.{0}} [IsAffine Y] [IsAffine A]
    (i : T ⟶ Y) [IsClosedImmersion i] {σ : Type} [Finite σ]
    (f : A ⟶ 𝔸(σ; Y)) [Etale f] (k : W ⟶ A) (r : W ⟶ T)
    (sq : IsPullback k r f (AffineSpace.homOfVector i (fun _ : σ => 0)))
    (J : Ideal Γ(Y, ⊤)) :
    let a := (f ≫ 𝔸(σ; Y) ↘ Y).appTop.hom
    let I := RingHom.ker i.appTop.hom
    let L := RingHom.ker k.appTop.hom
    let K := J.map a
    ∃ φ : doubleExtRees I J →+* doubleExtRees L K,
      Smooth (Spec.map (CommRingCat.ofHom φ)) ∧ φ (u I J) = u L K ∧ φ (v I J) = v L K ∧
      ∀ (x : doubleExtRees I J) (p : ℤ × ℤ), (φ x).val.coeff p = a (x.val.coeff p) := by
  intro a I L K
  obtain ⟨ψ, sm, hc, hi⟩ := regularSpecialization_zeroRing i f k r sq
  obtain ⟨g, hg, hgc⟩ := regularSpecialization_reesVariables I J σ
  obtain ⟨b, hb, hbc⟩ := regularSpecialization_reesTransport ψ sm _ (J.map C) L K hi
    (by rw [Ideal.map_map, hc])
  let φ := b.comp g
  have hφ (x : doubleExtRees I J) (p : ℤ × ℤ) : (φ x).val.coeff p = a (x.val.coeff p) := by
    unfold φ a
    rw [RingHom.comp_apply, hbc, hgc, ← hc]
    rfl
  refine ⟨φ, ?_, ?_, ?_, hφ⟩
  · unfold φ
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
    infer_instance
  · apply Subtype.ext
    ext p
    refine (hφ (u I J) p).trans ?_
    by_cases hp : (-1, 0) = p <;> simp [AddMonoidAlgebra.coeff_single, hp]
  · apply Subtype.ext
    ext p
    refine (hφ (v I J) p).trans ?_
    by_cases hp : (0, -1) = p <;> simp [AddMonoidAlgebra.coeff_single, hp]

end HodgeAtoms.Stack

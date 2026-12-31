module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.ResidueField

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If a morphism is injective on `K`-points for every algebraically closed field `K`
in universe `u`, then it is injective on `K`-points for every field `K` in universe `u`
(compose with an algebraic closure of `K`, which stays in universe `u`). -/
@[blueprint "K_point_inj_of_geom_inj"]
theorem K_point_inj_of_geom_inj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x₁ x₂ : Spec (.of K) ⟶ X),
      x₁ ≫ f = x₂ ≫ f → x₁ = x₂) :
    ∀ (K : Type u) [Field K],
      Function.Injective (fun g : Spec (.of K) ⟶ X ↦ g ≫ f) := by
  intro K _ g₁ g₂ hg
  let ρ : CommRingCat.of K ⟶ CommRingCat.of (AlgebraicClosure K) :=
    CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  have key : Spec.map ρ ≫ g₁ = Spec.map ρ ≫ g₂ → g₁ = g₂ := by
    intro heq
    obtain ⟨x₁, φ₁, hxf₁⟩ : ∃ (x : X) (φ : X.residueField x ⟶ CommRingCat.of K),
        (X.SpecToEquivOfField K) g₁ = ⟨x, φ⟩ := ⟨_, _, rfl⟩
    obtain ⟨x₂, φ₂, hxf₂⟩ : ∃ (x : X) (φ : X.residueField x ⟶ CommRingCat.of K),
        (X.SpecToEquivOfField K) g₂ = ⟨x, φ⟩ := ⟨_, _, rfl⟩
    have hsymm : ∀ (g : Spec (.of K) ⟶ X) (x : X) (φ : X.residueField x ⟶ CommRingCat.of K),
        (X.SpecToEquivOfField K) g = ⟨x, φ⟩ →
        g = Spec.map φ ≫ X.fromSpecResidueField x := by
      intro g x φ hxf
      have h1 : g = (X.SpecToEquivOfField K).symm ((X.SpecToEquivOfField K) g) :=
        (Equiv.symm_apply_apply _ _).symm
      rw [h1, hxf, Scheme.SpecToEquivOfField_symm_apply]
    have hpost : ∀ (g : Spec (.of K) ⟶ X) (x : X) (φ : X.residueField x ⟶ CommRingCat.of K),
        (X.SpecToEquivOfField K) g = ⟨x, φ⟩ →
        (X.SpecToEquivOfField (AlgebraicClosure K)) (Spec.map ρ ≫ g) = ⟨x, φ ≫ ρ⟩ := by
      intro g x φ hxf
      rw [hsymm g x φ hxf, ← Category.assoc, ← Spec.map_comp,
        Equiv.apply_eq_iff_eq_symm_apply, Scheme.SpecToEquivOfField_symm_apply]
    have hsig : (X.SpecToEquivOfField (AlgebraicClosure K)) (Spec.map ρ ≫ g₁)
        = (X.SpecToEquivOfField (AlgebraicClosure K)) (Spec.map ρ ≫ g₂) := congrArg _ heq
    rw [hpost g₁ x₁ φ₁ hxf₁, hpost g₂ x₂ φ₂ hxf₂] at hsig
    have hx : x₁ = x₂ := congrArg Sigma.fst hsig
    subst hx
    rw [Sigma.mk.injEq] at hsig
    have hφ : φ₁ = φ₂ := by
      have hmono : Mono ρ := ConcreteCategory.mono_of_injective _ (RingHom.injective _)
      exact (cancel_mono ρ).mp hsig.2.eq
    rw [hsymm g₁ x₁ φ₁ hxf₁, hsymm g₂ x₁ φ₂ hxf₂, hφ]
  exact key (h (AlgebraicClosure K) (Spec.map ρ ≫ g₁) (Spec.map ρ ≫ g₂)
    (by simpa using congrArg (fun h : Spec (.of K) ⟶ Y => Spec.map ρ ≫ h) hg))

end HodgeAtoms.Stack

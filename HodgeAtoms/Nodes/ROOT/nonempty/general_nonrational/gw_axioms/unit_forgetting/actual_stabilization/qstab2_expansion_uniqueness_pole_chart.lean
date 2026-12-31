module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_filtered

/-!
# The chart away from a section, from gluing data

`A` is the ring of functions on a curve over an affine open downstairs, `B` the functions away
from a section, `C` the functions on a neighbourhood of the section, `D` on the overlap.
-/

public section

open Polynomial

namespace HodgeAtoms

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D]

/-- If `g` is a local equation of the section, `h` has an exact simple pole there, `A` is the
ring of functions regular on both charts and restriction to the section identifies `C / (g)`
with `A / I`, then the functions away from the section are `A[h]`, presented by the linear
relations `f * h = φ f` with `f` in `I`. -/
theorem poleChart_presentation
    (β : B →ₐ[A] D) (γ : C →ₐ[A] D) (hγ : Function.Injective γ)
    (hglue : ∀ (b : B) (m : C), β b = γ m →
      ∃ x : A, algebraMap A B x = b ∧ algebraMap A C x = m)
    (hinj : Function.Injective (algebraMap A B))
    (g : C) (hg : IsUnit (γ g)) (hpole : ∀ b : B, ∃ (k : ℕ) (m : C), β b * γ g ^ k = γ m)
    (h : B) (e : C) (he : IsUnit e) (hh : β h * γ g = γ e)
    (I : Ideal A) (hsurj : ∀ m : C, ∃ x : A, g ∣ m - algebraMap A C x)
    (hker : ∀ x : A, g ∣ algebraMap A C x ↔ x ∈ I) :
    ∃ φ : I →ₗ[A] A,
      (∀ f : I, algebraMap A B f * h = algebraMap A B (φ f)) ∧
      Function.Surjective (aeval h : A[X] →ₐ[A] B) ∧
      RingHom.ker (aeval h : A[X] →ₐ[A] B) =
        Ideal.span (Set.range fun f : I => Polynomial.C (f : A) * X - Polynomial.C (φ f)) := by
  have hrel : ∀ f : I, ∃ x : A, algebraMap A B x = algebraMap A B f * h := by
    intro f
    obtain ⟨m, hm⟩ := (hker f).mpr f.2
    obtain ⟨x, hx, -⟩ := hglue (algebraMap A B f * h) (e * m) (by
      rw [map_mul, map_mul, β.commutes, ← γ.commutes, hm, map_mul, ← hh]
      ring)
    exact ⟨x, hx⟩
  choose φ hφ using hrel
  let φl : I →ₗ[A] A :=
    { toFun := φ
      map_add' := fun x y => hinj (by
        rw [map_add, hφ, hφ, hφ, Submodule.coe_add, map_add, add_mul])
      map_smul' := fun a x => hinj (by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hφ, hφ, Submodule.coe_smul, smul_eq_mul,
          map_mul, mul_assoc]) }
  let F : ℕ → Submodule A B := fun k =>
    Submodule.comap ((LinearMap.mulRight A (γ g ^ k)).comp β.toLinearMap)
      (LinearMap.range γ.toLinearMap)
  have hF : ∀ (k : ℕ) (b : B), b ∈ F k ↔ ∃ m : C, γ m = β b * γ g ^ k := fun k b => Iff.rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k b hb => by
    obtain ⟨m, hm⟩ := (hF k b).mp hb
    exact (hF _ b).mpr ⟨m * g, by rw [map_mul, hm, pow_succ, mul_assoc]⟩
  have hpow : ∀ k, h ^ k ∈ F k := fun k =>
    (hF _ _).mpr ⟨e ^ k, by rw [map_pow, map_pow, ← hh, mul_pow]⟩
  have hzero : ∀ s ∈ F 0, ∃ c : A, algebraMap A B c = s := by
    intro s hs
    obtain ⟨m, hm⟩ := (hF 0 s).mp hs
    rw [pow_zero, mul_one] at hm
    obtain ⟨x, hx, -⟩ := hglue s m hm.symm
    exact ⟨x, hx⟩
  have hsmul : ∀ (c : A) (k : ℕ), β (c • h ^ (k + 1)) * γ g ^ (k + 1) =
      γ (algebraMap A C c * e ^ (k + 1)) := by
    intro c k
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, β.commutes, γ.commutes, ← hh,
      mul_pow, mul_assoc]
  have hstep : ∀ k, ∀ s ∈ F (k + 1), ∃ c : A, s - c • h ^ (k + 1) ∈ F k := by
    intro k s hs
    obtain ⟨m, hm⟩ := (hF _ s).mp hs
    obtain ⟨u, hu⟩ := he.pow (k + 1)
    obtain ⟨c, n, hn⟩ := hsurj (m * ↑u⁻¹)
    refine ⟨c, (hF _ _).mpr ⟨n * e ^ (k + 1), ?_⟩⟩
    have hm' : m - algebraMap A C c * e ^ (k + 1) = g * (n * e ^ (k + 1)) := by
      calc m - algebraMap A C c * e ^ (k + 1) = (m * ↑u⁻¹ - algebraMap A C c) * ↑u := by
            rw [sub_mul, Units.inv_mul_cancel_right, hu]
        _ = g * (n * e ^ (k + 1)) := by rw [hn, hu, mul_assoc]
    apply hg.mul_right_cancel
    rw [mul_assoc, ← pow_succ, map_sub, sub_mul, hsmul, ← hm, ← map_sub, hm']
    simp only [map_mul, map_pow]
    ring
  have hlead : ∀ k (c : A), c • h ^ (k + 1) ∈ F k → c ∈ I := by
    intro k c hc
    obtain ⟨m, hm⟩ := (hF _ _).mp hc
    have h1 : algebraMap A C c * e ^ (k + 1) = g * m := by
      apply hγ
      rw [← hsmul, pow_succ (γ g), ← mul_assoc, ← hm, map_mul, mul_comm]
    exact (hker c).mp ((he.pow (k + 1)).dvd_mul_right.mp ⟨m, h1⟩)
  have hex : ∀ b : B, ∃ k, b ∈ F k := fun b => by
    obtain ⟨k, m, hm⟩ := hpole b
    exact ⟨k, (hF _ _).mpr ⟨m, hm.symm⟩⟩
  refine ⟨φl, fun f => (hφ f).symm, fun b => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := hex b
    obtain ⟨p, -, hp⟩ := poleFiltration_exists_aeval_eq h F hzero hstep k b hk
    exact ⟨p, hp⟩
  · exact poleFiltration_ker_aeval I φl h (fun f => (hφ f).symm) hinj F hmono hpow hlead

end HodgeAtoms

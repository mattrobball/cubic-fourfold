module
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
public meta import HodgeAtoms.Blueprint.Attr

public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

open Polynomial Ideal

/-- If `B` is the localization of `A` away from `f` and `J'` is the extension of `J`, then `gr_{J'}(B)` is the localization of `gr_J(A)` away from the degree-zero class of `f`. -/
theorem associatedGraded_isLocalizationAway
    {A B : Type u} [CommRing A] [CommRing B] (f : A) (J : Ideal A) (J' : Ideal B)
    [Algebra A B] [IsLocalization.Away f B]
    (hJ : J.map (algebraMap A B) = J') :
    let φ : J.AssociatedGraded →+* J'.AssociatedGraded :=
      Ideal.AssociatedGraded.map (algebraMap A B) (Ideal.map_le_iff_le_comap.1 (le_of_eq hJ))
    letI := @RingHom.toAlgebra' J.AssociatedGraded J'.AssociatedGraded inferInstance inferInstance φ (fun c x => mul_comm (φ c) x)
    IsLocalization.Away (algebraMap A J.AssociatedGraded f) J'.AssociatedGraded := by
  let φ : J.AssociatedGraded →+* J'.AssociatedGraded :=
    Ideal.AssociatedGraded.map (algebraMap A B) (Ideal.map_le_iff_le_comap.1 (le_of_eq hJ))
  letI := @RingHom.toAlgebra' J.AssociatedGraded J'.AssociatedGraded inferInstance inferInstance φ (fun c x => mul_comm (φ c) x)
  have hle : J ≤ J'.comap (algebraMap A B) := by
    rw [← Ideal.map_le_iff_le_comap, hJ]
  have hmap_pow : ∀ n : ℕ, (J' ^ n : Ideal B) = (J ^ n).map (algebraMap A B) := by
    intro n
    rw [← hJ, ← Ideal.map_pow]
  have hφf :
      φ (algebraMap A J.AssociatedGraded f) =
        algebraMap B J'.AssociatedGraded (algebraMap A B f) := by
    simp [φ]
  have hφunit : IsUnit (φ (algebraMap A J.AssociatedGraded f)) := by
    rw [hφf]
    exact IsUnit.map (algebraMap B J'.AssociatedGraded)
      (IsLocalization.Away.algebraMap_isUnit f)
  have hsurj : ∀ s : J'.AssociatedGraded, ∃ (n : ℕ) (a : J.AssociatedGraded),
      s * (φ (algebraMap A J.AssociatedGraded f)) ^ n = φ a := by
    intro s
    induction s using DirectSum.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | of i q =>
        induction q using Submodule.Quotient.induction_on with
        | _ y =>
            have hy : (y : B) ∈ (J ^ i).map (algebraMap A B) := by
              rw [← hmap_pow i]
              exact y.property
            obtain ⟨w, hd⟩ :=
              (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) B).mp hy
            rcases w with ⟨x, d⟩
            obtain ⟨m, hm⟩ :=
              (Submonoid.mem_powers_iff (d : A) f).mp d.property
            have hden : (y : B) * (algebraMap A B f) ^ m =
                algebraMap A B (x : A) := by
              simpa only [← hm, map_pow] using hd
            have hprod : (y : B) * (algebraMap A B f) ^ m ∈ J' ^ i := by
              have hf0 : (algebraMap A B f) ^ m ∈ J' ^ 0 := by simp
              simpa using (mul_mem_pow_add y.property hf0)
            have hx' : algebraMap A B x ∈ J' ^ i :=
              map_mem_pow_of_le_comap (algebraMap A B) hle x.property
            have hgrade :
                Ideal.AssociatedGraded.mk J' i
                    ⟨(y : B) * (algebraMap A B f) ^ m, hprod⟩ =
                  Ideal.AssociatedGraded.mk J' i ⟨algebraMap A B x, hx'⟩ := by
              apply congrArg (Ideal.AssociatedGraded.mk J' i)
              exact Subtype.ext hden
            refine ⟨m, Ideal.AssociatedGraded.mk J i x, ?_⟩
            change
              DirectSum.of J'.GradedPiece i (Submodule.Quotient.mk y) *
                  (φ (algebraMap A J.AssociatedGraded f)) ^ m =
                φ (Ideal.AssociatedGraded.mk J i x)
            rw [← Ideal.AssociatedGraded.mk_apply, hφf,
              ← Ideal.AssociatedGraded.mk_zero
                (⟨algebraMap A B f, J'.mem_pow_zero _⟩ : ↥(J' ^ 0)),
              Ideal.AssociatedGraded.mk_pow, Ideal.AssociatedGraded.mk_mul_mk]
            simp only [Nat.mul_zero, Nat.add_zero]
            simpa [φ, Ideal.AssociatedGraded.map_mk] using hgrade
    | add x y hx hy =>
        obtain ⟨m, a, ha⟩ := hx
        obtain ⟨n, b, hb⟩ := hy
        refine ⟨m + n, a * (algebraMap A J.AssociatedGraded f) ^ n +
          b * (algebraMap A J.AssociatedGraded f) ^ m, ?_⟩
        calc
          (x + y) * (φ (algebraMap A J.AssociatedGraded f)) ^ (m + n) =
              (x * (φ (algebraMap A J.AssociatedGraded f)) ^ m) *
                  (φ (algebraMap A J.AssociatedGraded f)) ^ n +
                (y * (φ (algebraMap A J.AssociatedGraded f)) ^ n) *
                  (φ (algebraMap A J.AssociatedGraded f)) ^ m := by
                    rw [pow_add]
                    ring
          _ = φ a * (φ (algebraMap A J.AssociatedGraded f)) ^ n +
                φ b * (φ (algebraMap A J.AssociatedGraded f)) ^ m := by rw [ha, hb]
          _ = φ (a * (algebraMap A J.AssociatedGraded f) ^ n +
                b * (algebraMap A J.AssociatedGraded f) ^ m) := by
                  simp [map_add, map_mul, map_pow, hφf]
  have hker : ∀ a : J.AssociatedGraded, φ a = 0 → ∃ n : ℕ,
      (algebraMap A J.AssociatedGraded f) ^ n * a = 0 := by
    intro a
    induction a using DirectSum.induction_on' with
    | h0 =>
        intro _
        exact ⟨0, by simp⟩
    | hadd i b g hgi hb ih =>
        intro ha
        have hφg : φ g = 0 := by
          apply DirectSum.ext
          intro j
          by_cases hji : j = i
          · subst j
            simp [φ, hgi]
          · have htotal := congrArg (fun z : J'.AssociatedGraded => z j) ha
            have hsingle :
                (φ (DirectSum.of J.GradedPiece i b) : J'.AssociatedGraded) j = 0 := by
              change
                (Ideal.AssociatedGraded.map (algebraMap A B) hle
                  (DirectSum.of J.GradedPiece i b) : J'.AssociatedGraded) j = 0
              rw [Ideal.AssociatedGraded.map_of]
              exact DirectSum.of_eq_of_ne _ _ _ hji
            have htotal' :
                (φ (DirectSum.of J.GradedPiece i b) : J'.AssociatedGraded) j +
                    (φ g) j = 0 := by
              simpa [map_add] using htotal
            rw [hsingle, zero_add] at htotal'
            exact htotal'
        have hφb : φ (DirectSum.of J.GradedPiece i b) = 0 := by
          have htotal : φ (DirectSum.of J.GradedPiece i b) + φ g = 0 := by
            simpa [map_add] using ha
          simpa [hφg] using htotal
        have hpiece : Ideal.gradedPieceMap (algebraMap A B) hle i b = 0 := by
          have hi := congrArg (fun z : J'.AssociatedGraded => z i) hφb
          simpa [φ, Ideal.AssociatedGraded.map_of] using hi
        have hkill_single : ∃ m : ℕ,
            (algebraMap A J.AssociatedGraded f) ^ m *
              DirectSum.of J.GradedPiece i b = 0 := by
          induction b using Submodule.Quotient.induction_on with
          | _ x =>
              have hpiece' :
                  Ideal.gradedPieceMap (algebraMap A B) hle i
                    (Submodule.Quotient.mk x) = 0 := by
                simpa using hpiece
              rw [Ideal.gradedPieceMap_mk, Ideal.gradedPiece_mk_eq_zero_iff] at hpiece'
              have hmapmem : algebraMap A B (x : A) ∈
                  (J ^ (i + 1)).map (algebraMap A B) := by
                rw [← hmap_pow (i + 1)]
                exact hpiece'
              obtain ⟨d, hdM, hd⟩ :=
                (IsLocalization.algebraMap_mem_map_algebraMap_iff
                  (Submonoid.powers f) B (J ^ (i + 1)) (x : A)).mp hmapmem
              obtain ⟨m, hm⟩ :=
                (Submonoid.mem_powers_iff d f).mp hdM
              have hkillmem : f ^ m * (x : A) ∈ J ^ (i + 1) := by
                simpa only [← hm] using hd
              refine ⟨m, ?_⟩
              rw [← Ideal.AssociatedGraded.mk_apply,
                ← Ideal.AssociatedGraded.mk_zero
                  (⟨f, J.mem_pow_zero _⟩ : ↥(J ^ 0)),
                Ideal.AssociatedGraded.mk_pow, Ideal.AssociatedGraded.mk_mul_mk]
              simp only [Nat.mul_zero]
              rw [Ideal.AssociatedGraded.mk_eq_zero_iff]
              simpa using hkillmem
        obtain ⟨m, hkill⟩ := hkill_single
        obtain ⟨n, hn⟩ := ih hφg
        refine ⟨m + n, ?_⟩
        calc
          (algebraMap A J.AssociatedGraded f) ^ (m + n) *
              (DirectSum.of J.GradedPiece i b + g) =
            (algebraMap A J.AssociatedGraded f) ^ n *
                ((algebraMap A J.AssociatedGraded f) ^ m *
                  DirectSum.of J.GradedPiece i b) +
              (algebraMap A J.AssociatedGraded f) ^ m *
                ((algebraMap A J.AssociatedGraded f) ^ n * g) := by
                  rw [pow_add]
                  ring
          _ = 0 := by rw [hkill, hn]; simp
  have hexists : ∀ a b : J.AssociatedGraded,
      φ a = φ b →
      ∃ n : ℕ, (algebraMap A J.AssociatedGraded f) ^ n * a =
        (algebraMap A J.AssociatedGraded f) ^ n * b := by
    intro a b hab
    have hzero : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨n, hn⟩ := hker (a - b) hzero
    refine ⟨n, ?_⟩
    have h1 : (algebraMap A J.AssociatedGraded f) ^ n * (a - b) = 0 := hn
    have h2 : (algebraMap A J.AssociatedGraded f) ^ n * a - (algebraMap A J.AssociatedGraded f) ^ n * b = 0 := by
      calc (algebraMap A J.AssociatedGraded f) ^ n * a - (algebraMap A J.AssociatedGraded f) ^ n * b
          = (algebraMap A J.AssociatedGraded f) ^ n * (a - b) := by ring
        _ = 0 := h1
    exact sub_eq_zero.mp h2
  apply IsLocalization.Away.mk
  · exact hφunit
  · exact hsurj
  · exact hexists

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

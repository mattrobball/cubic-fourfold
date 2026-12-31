module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Localization.Ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_charts

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pr[" n "]" => (Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) S) : Over S)

/-- At a complex point of an open subset, evaluation of functions is a ring homomorphism. -/
theorem masterTwoWeight_evaluate_ringHom {Z : Over S} {U : Z.left.Opens} (p : ComplexPoint Z)
    (hp : p.underlying ∈ U) :
    ∃ e : Γ(Z.left, U) →+* ℂ, ∀ s, Point.evaluate U s p = e s :=
  ⟨(Point.evaluationHom U ⟨p, hp⟩).hom, fun s => (Point.evaluationHom_apply U ⟨p, hp⟩ s).symm⟩

section Fractions

variable {Z : Over S} {n : ℕ} (i : Z ⟶ Pr[n])

local notation "isChart[" V "," a "]" => ∀ (p : ComplexPoint Z) (v : CoordinateSpace n)
  (hv : v ≠ 0), Point.map i p = vectorToComplexPoint v hv → (p.underlying ∈ V ↔ v a ≠ 0)
local notation "isFrac[" V "," a "," s "," k "," P "]" => ∀ (p : ComplexPoint Z)
  (v : CoordinateSpace n) (hv : v ≠ 0), Point.map i p = vectorToComplexPoint v hv → v a ≠ 0 →
    Point.evaluate V s p * v a ^ k = eval v P

/-- On the chart of a homogeneous coordinate a function is determined by its homogeneous
fraction. -/
theorem masterTwoWeight_frac_ext [LocallyOfFiniteType Z.hom] [IsReduced Z.left]
    {U : Z.left.Opens} {a : Fin (n + 1)} (hU : isChart[U, a]) {k : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℂ} {s t : Γ(Z.left, U)} (hs : isFrac[U, a, s, k, P])
    (ht : isFrac[U, a, t, k, P]) : s = t := by
  refine masterTwoWeight_section_ext s t fun p hp => ?_
  obtain ⟨⟨v, hv⟩, h⟩ := surjective_vectorToComplexPoint (Point.map i p)
  have ha := (hU p v hv h.symm).mp hp
  exact mul_right_cancel₀ (pow_ne_zero k ha) ((hs p v hv h.symm ha).trans
    (ht p v hv h.symm ha).symm)

/-- Multiplying homogeneous fractions. -/
theorem masterTwoWeight_frac_mul {U : Z.left.Opens} {a : Fin (n + 1)} (hU : isChart[U, a])
    {k l : ℕ} {P R : MvPolynomial (Fin (n + 1)) ℂ} {s t : Γ(Z.left, U)}
    (hs : isFrac[U, a, s, k, P]) (ht : isFrac[U, a, t, l, R]) :
    isFrac[U, a, (s * t), (k + l), (P * R)] := by
  intro p v hv h ha
  obtain ⟨e, he⟩ := masterTwoWeight_evaluate_ringHom p ((hU p v hv h).mpr ha)
  have h1 := hs p v hv h ha
  have h2 := ht p v hv h ha
  rw [he] at h1 h2 ⊢
  rw [map_mul, map_mul, ← h1, ← h2]
  ring

/-- Powers of homogeneous fractions. -/
theorem masterTwoWeight_frac_pow {U : Z.left.Opens} {a : Fin (n + 1)} (hU : isChart[U, a])
    {k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ} {s : Γ(Z.left, U)}
    (hs : isFrac[U, a, s, k, P]) (m : ℕ) : isFrac[U, a, (s ^ m), (k * m), (P ^ m)] := by
  intro p v hv h ha
  obtain ⟨e, he⟩ := masterTwoWeight_evaluate_ringHom p ((hU p v hv h).mpr ha)
  have h1 := hs p v hv h ha
  rw [he] at h1 ⊢
  rw [map_pow, map_pow, ← h1]
  ring

/-- On an open subset of two charts a homogeneous fraction with denominator a power of `x_b` is the
one with denominator a power of `x_a` times a power of `x_a / x_b`. -/
theorem masterTwoWeight_frac_res_eq [LocallyOfFiniteType Z.hom] [IsReduced Z.left]
    {A B W : Z.left.Opens} {a b : Fin (n + 1)}
    (hA : isChart[A, a]) (hB : isChart[B, b]) {k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {h : Γ(Z.left, A)} (hh : isFrac[A, a, h, k, P])
    {s θ : Γ(Z.left, B)} (hs : isFrac[B, b, s, k, P]) (hθ : isFrac[B, b, θ, 1, X a])
    (hWA : W ≤ A) (hWB : W ≤ B) :
    Z.left.presheaf.map (homOfLE hWB).op s =
      Z.left.presheaf.map (homOfLE hWA).op h * Z.left.presheaf.map (homOfLE hWB).op θ ^ k := by
  refine masterTwoWeight_section_ext _ _ fun p hp => ?_
  obtain ⟨⟨v, hv⟩, hv'⟩ := surjective_vectorToComplexPoint (Point.map i p)
  have hvb := (hB p v hv hv'.symm).mp (hWB hp)
  have hva := (hA p v hv hv'.symm).mp (hWA hp)
  obtain ⟨e, he⟩ := masterTwoWeight_evaluate_ringHom p hp
  have h1 := hs p v hv hv'.symm hvb
  have h2 := hh p v hv hv'.symm hva
  have h3 := hθ p v hv hv'.symm hvb
  rw [Point.evaluate_res hWB _ p hp, he] at h1 h3
  rw [Point.evaluate_res hWA _ p hp, he] at h2
  rw [pow_one, eval_X] at h3
  refine (he _).trans (Eq.trans ?_ (he _).symm)
  rw [map_mul, map_pow]
  refine mul_right_cancel₀ (pow_ne_zero k hvb) ?_
  rw [h1, ← h2, ← h3]
  ring

/-- A function of an ideal sheaf on the chart of `x_a`, written as a homogeneous fraction, lies
in the ideal on the chart of `x_b` after multiplication by a power of `x_a / x_b`. -/
theorem masterTwoWeight_exists_pow_mul_mem [LocallyOfFiniteType Z.hom] [IsReduced Z.left]
    (I : Z.left.IdealSheafData) {A B : Z.left.affineOpens} {a b : Fin (n + 1)}
    (hA : isChart[A.1, a]) (hB : isChart[B.1, b]) {k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {h : Γ(Z.left, A.1)} (hI : h ∈ I.ideal A) (hh : isFrac[A.1, a, h, k, P])
    {s θ : Γ(Z.left, B.1)} (hs : isFrac[B.1, b, s, k, P]) (hθ : isFrac[B.1, b, θ, 1, X a]) :
    ∃ m : ℕ, θ ^ m * s ∈ I.ideal B := by
  let W : Z.left.affineOpens := Z.left.affineBasicOpen θ
  have hWB : W ≤ B := Z.left.basicOpen_le θ
  have hW : ∀ p : ComplexPoint Z, p.underlying ∈ W.1 → p.underlying ∈ A.1 := by
    intro p hp
    obtain ⟨⟨v, hv⟩, hv'⟩ := surjective_vectorToComplexPoint (Point.map i p)
    have hpB : p.underlying ∈ B.1 := hWB hp
    have hvb := (hB p v hv hv'.symm).mp hpB
    have h1 := (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero θ p hpB).mp hp
    have h2 := hθ p v hv hv'.symm hvb
    rw [pow_one, eval_X] at h2
    exact (hA p v hv hv'.symm).mpr (h2 ▸ mul_ne_zero h1 hvb)
  have hWA : W ≤ A := by
    have h1 : W.1 = W.1 ⊓ A.1 := masterTwoWeight_opens_ext fun p =>
      ⟨fun hp => ⟨hp, hW p hp⟩, fun hp => hp.1⟩
    exact inf_eq_left.mp h1.symm
  have gen : ∀ (V : Z.left.affineOpens) (hVA : V.1 ≤ A.1) (hVB : V.1 ≤ B.1),
      Z.left.presheaf.map (homOfLE hVB).op s ∈
        (I.ideal B).map (Z.left.presheaf.map (homOfLE hVB).op).hom := by
    intro V hVA hVB
    rw [I.map_ideal' (U := V) (V := B) (homOfLE hVB).op, masterTwoWeight_frac_res_eq i hA hB hh hs hθ hVA hVB]
    refine Ideal.mul_mem_right _ _ ?_
    rw [← I.map_ideal' (U := V) (V := A) (homOfLE hVA).op]
    exact Ideal.mem_map_of_mem _ hI
  have hmem := gen W hWA hWB
  have hloc := (show IsAffineOpen B.1 from B.2).isLocalization_basicOpen θ
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers θ) Γ(Z.left, Z.left.basicOpen θ) (I.ideal B) s).mp hmem
  exact ⟨m, hm⟩

/-- A function of an ideal sheaf on one coordinate chart is a homogeneous fraction whose numerator
gives functions of the ideal on every coordinate chart. -/
theorem masterTwoWeight_exists_frac_mem [LocallyOfFiniteType Z.hom] [IsReduced Z.left]
    (I : Z.left.IdealSheafData) (U : Fin (n + 1) → Z.left.affineOpens)
    (hU : ∀ a, isChart[(U a).1, a])
    (hnum : ∀ a (s : Γ(Z.left, (U a).1)), ∃ (k : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ),
      P.IsHomogeneous k ∧ isFrac[(U a).1, a, s, k, P])
    (hfrac : ∀ a (k : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous k →
      ∃ s : Γ(Z.left, (U a).1), isFrac[(U a).1, a, s, k, P])
    (a : Fin (n + 1)) (h : Γ(Z.left, (U a).1)) (hI : h ∈ I.ideal (U a)) :
    ∃ (k : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ), isFrac[(U a).1, a, h, k, P] ∧
      ∀ b, ∃ s ∈ I.ideal (U b), isFrac[(U b).1, b, s, k, P] := by
  obtain ⟨k, P, hP, hh⟩ := hnum a h
  choose θ hθ using fun b : Fin (n + 1) => hfrac b 1 (X a) (isHomogeneous_X ℂ a)
  choose s hs using fun b : Fin (n + 1) => hfrac b k P hP
  choose m hm using fun b : Fin (n + 1) =>
    masterTwoWeight_exists_pow_mul_mem i I (hU a) (hU b) hI hh (hs b) (hθ b)
  refine ⟨1 * Finset.univ.sup m + k, X a ^ Finset.univ.sup m * P, ?_, fun b =>
    ⟨θ b ^ Finset.univ.sup m * s b, ?_, ?_⟩⟩
  · intro p v hv hp ha
    rw [map_mul, map_pow, eval_X, ← hh p v hv hp ha]
    ring
  · have hle : m b ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ b)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact Ideal.mul_mem_left _ _ (hm b)
  · exact masterTwoWeight_frac_mul i (hU b) (masterTwoWeight_frac_pow i (hU b) (hθ b) _) (hs b)

end Fractions

/-- An ideal sheaf on a closed subscheme of projective space has finitely many homogeneous
polynomials of one degree which generate it on every coordinate chart, after division by the power
of the coordinate. The values `F` of these polynomials and the values `G` of the powers of the
coordinates are therefore proportional to generators of the ideal and of the unit ideal. -/
theorem masterTwoWeight_exists_ideal_coordinates {Z : Over S} [LocallyOfFiniteType Z.hom]
    [IsReduced Z.left] {n : ℕ} (i : Z ⟶ Pr[n]) [IsClosedImmersion i.left]
    (I : Z.left.IdealSheafData) :
    ∃ (m : ℕ) (F : ComplexPoint Z → Fin m → ℂ) (G : ComplexPoint Z → Fin (n + 1) → ℂ),
      ∀ x : Z.left, ∃ (U : Z.left.affineOpens) (f : Fin m → Γ(Z.left, U.1))
        (g : Fin (n + 1) → Γ(Z.left, U.1)),
        x ∈ U.1 ∧ I.ideal U = Ideal.span (Set.range f) ∧ Ideal.span (Set.range g) = ⊤ ∧
          ∀ p : ComplexPoint Z, p.underlying ∈ U.1 → ∃ c : ℂ, c ≠ 0 ∧
            (∀ k, Point.evaluate U.1 (f k) p = c * F p k) ∧
              ∀ k, Point.evaluate U.1 (g k) p = c * G p k := by
  classical
  obtain ⟨U, hcov, hU', hnum, hfrac⟩ := masterTwoWeight_exists_charts i
  have hU : ∀ a (p : ComplexPoint Z) (v : CoordinateSpace n) (hv : v ≠ 0),
      Point.map i p = vectorToComplexPoint v hv → (p.underlying ∈ (U a).1 ↔ v a ≠ 0) :=
    fun a p v hv h => hU' p v hv h a
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have hgen : ∀ a, ∃ (r : ℕ) (h : Fin r → Γ(Z.left, (U a).1)),
      Ideal.span (Set.range h) = I.ideal (U a) := fun a => by
    have := IsLocallyNoetherian.component_noetherian (U a)
    exact Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian (I.ideal (U a)))
  choose r h hh using hgen
  choose k P hP s hsI hs using fun q : (Σ a, Fin (r a)) =>
    masterTwoWeight_exists_frac_mem i I U hU hnum hfrac q.1 (h q.1 q.2)
      (hh q.1 ▸ Ideal.subset_span ⟨q.2, rfl⟩)
  choose t ht using fun (b c : Fin (n + 1)) (e : ℕ) => hfrac b e (X c ^ e) (isHomogeneous_X_pow c e)
  choose v hv using fun p : ComplexPoint Z => surjective_vectorToComplexPoint (Point.map i p)
  let N : ℕ := Finset.univ.sup k
  have hN : ∀ q, k q + (N - k q) = N := fun q =>
    Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ q))
  let ε := Fintype.equivFin ((Σ a, Fin (r a)) × Fin (n + 1))
  refine ⟨_, fun p j => eval (v p).1 (P (ε.symm j).1 * X (ε.symm j).2 ^ (N - k (ε.symm j).1)),
    fun p c => eval (v p).1 (X c ^ N), fun x => ?_⟩
  obtain ⟨b, hb⟩ := hcov x
  have hf := fun q c => masterTwoWeight_frac_mul i (hU b) (hs q b) (ht b c (N - k q))
  refine ⟨U b, (fun q => s q.1 b * t b q.2 (N - k q.1)) ∘ ε.symm, fun c => t b c N, hb, ?_, ?_, ?_⟩
  · rw [ε.symm.surjective.range_comp]
    apply le_antisymm
    · rw [← hh b, Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      refine Ideal.subset_span ⟨(⟨b, l⟩, b), ?_⟩
      refine masterTwoWeight_frac_ext i (hU b) (hf ⟨b, l⟩ b) ?_
      intro p w hw hp hwb
      rw [map_mul, map_pow, eval_X, ← hP ⟨b, l⟩ p w hw hp hwb]
      ring
    · rw [Ideal.span_le]
      rintro _ ⟨q, rfl⟩
      exact Ideal.mul_mem_right _ _ (hsI q.1 b)
  · refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨b, rfl⟩) ?_
    have h1 : t b b N = 1 := by
      refine masterTwoWeight_frac_ext i (hU b) (ht b b N) ?_
      intro p w hw hp hwb
      obtain ⟨e, he⟩ := masterTwoWeight_evaluate_ringHom p ((hU b p w hw hp).mpr hwb)
      rw [he, map_one, one_mul, map_pow, eval_X]
    change IsUnit (t b b N)
    rw [h1]
    exact isUnit_one
  · intro p hp
    have hvb := (hU b p (v p).1 (v p).2 (hv p).symm).mp hp
    refine ⟨((v p).1 b ^ N)⁻¹, inv_ne_zero (pow_ne_zero N hvb), fun j => ?_, fun c => ?_⟩
    · have h1 := hf (ε.symm j).1 (ε.symm j).2 p (v p).1 (v p).2 (hv p).symm hvb
      rw [hN] at h1
      exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero N hvb)).mpr ((mul_comm _ _).trans h1)
    · have h1 := ht b c N p (v p).1 (v p).2 (hv p).symm hvb
      exact (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero N hvb)).mpr ((mul_comm _ _).trans h1)

end HodgeAtoms

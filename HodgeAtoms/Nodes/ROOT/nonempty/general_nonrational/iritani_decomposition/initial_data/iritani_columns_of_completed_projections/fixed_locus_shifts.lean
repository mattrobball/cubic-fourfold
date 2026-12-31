module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactors_central_and_isUnit
public import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivial_borel_loop_base_change
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.injective
import Mathlib.RingTheory.Flat.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

/-- Pure algebraic properties of polynomial convolution over a ring `A` and left-regularity of
the leading `z`-coefficient of any nonzero polynomial in `MvPolynomial Bool ℂ` mapped to `R[λ][z]`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_polyConv_props"]
private theorem iritaniColumns_polyConv_props :
    let mvToPolyPolyC : MvPolynomial Bool ℂ →+* Polynomial (Polynomial ℂ) :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
        (fun b : Bool => if b then Polynomial.C Polynomial.X else Polynomial.X)
    let mvToPolyPoly (R : Type) [Ring R] [Algebra ℂ R] :
        MvPolynomial Bool ℂ →+* Polynomial (Polynomial R) :=
      (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℂ R))).comp mvToPolyPolyC
    (∀ {A : Type} [Ring A] (Q₁ Q₂ : Polynomial A) (b : ℤ → A) (i : ℤ),
      ((Q₁ + Q₂).sum fun j c => c * b (i - (j : ℤ))) =
        (Q₁.sum fun j c => c * b (i - (j : ℤ))) + (Q₂.sum fun j c => c * b (i - (j : ℤ)))) ∧
    (∀ {A : Type} [Ring A] (n : ℕ) (a : A) (b : ℤ → A) (i : ℤ),
      ((Polynomial.monomial n a).sum fun j c => c * b (i - (j : ℤ))) = a * b (i - (n : ℤ))) ∧
    (∀ {A : Type} [Ring A] (Q₁ Q₂ : Polynomial A) (b : ℤ → A) (i : ℤ),
      ((Q₁ * Q₂).sum fun j c => c * b (i - (j : ℤ))) =
        Q₁.sum fun j c => c * (Q₂.sum fun m d => d * b (i - (j : ℤ) - (m : ℤ)))) ∧
    (∀ {A : Type} [Ring A] (Q p : Polynomial A) (i : ℤ),
      (Q.sum fun j c => c * (if 0 ≤ i - (j : ℤ) then p.coeff (i - (j : ℤ)).toNat else 0)) =
        if 0 ≤ i then (Q * p).coeff i.toNat else 0) ∧
    (∀ {A B : Type} [Ring A] [Ring B] (φ : A →+* B) (Q : Polynomial A) (b : ℤ → A) (i : ℤ),
      φ (Q.sum fun j c => c * b (i - (j : ℤ))) =
        (Q.map φ).sum fun j c => c * φ (b (i - (j : ℤ)))) ∧
    (∀ {A : Type} [Ring A] (Q : Polynomial A) (j₀ : ℕ),
      (∀ j > j₀, Q.coeff j = 0) →
      (∀ x : A, Q.coeff j₀ * x = 0 → x = 0) →
      ∀ (b : ℤ → A), (∃ N : ℤ, ∀ i > N, b i = 0) →
      ∀ (M_bd : ℤ), (∀ i > M_bd, (Q.sum fun j c => c * b (i - (j : ℤ))) = 0) →
      ∀ i > M_bd - (j₀ : ℤ), b i = 0) ∧
    (∀ (R : Type) [Ring R] [Algebra ℂ R] (s : MvPolynomial Bool ℂ),
      s ≠ 0 →
      let j₀ := (mvToPolyPolyC s).natDegree
      (∀ j > j₀, (mvToPolyPoly R s).coeff j = 0) ∧
      (∀ (u : ℂ), u ≠ 0 → ∀ x : Polynomial R,
        (Polynomial.C (algebraMap ℂ R u) * (mvToPolyPoly R s).coeff j₀) * x = 0 → x = 0)) := by
  classical
  dsimp only
  let mvToPolyPolyC : MvPolynomial Bool ℂ →+* Polynomial (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun b : Bool => if b then Polynomial.C Polynomial.X else Polynomial.X)
  let mvToPolyPoly (R : Type) [Ring R] [Algebra ℂ R] :
      MvPolynomial Bool ℂ →+* Polynomial (Polynomial R) :=
    (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℂ R))).comp mvToPolyPolyC
  have hConv_add : ∀ {A : Type} [Ring A] (Q₁ Q₂ : Polynomial A) (b : ℤ → A) (i : ℤ),
      ((Q₁ + Q₂).sum fun j c => c * b (i - (j : ℤ))) =
        (Q₁.sum fun j c => c * b (i - (j : ℤ))) + (Q₂.sum fun j c => c * b (i - (j : ℤ))) :=
    fun Q₁ Q₂ b i => Polynomial.sum_add_index Q₁ Q₂ _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  have hConv_mon : ∀ {A : Type} [Ring A] (n : ℕ) (a : A) (b : ℤ → A) (i : ℤ),
      ((Polynomial.monomial n a).sum fun j c => c * b (i - (j : ℤ))) = a * b (i - (n : ℤ)) :=
    fun _ a _ _ => Polynomial.sum_monomial_index a _ (zero_mul _)
  have hConv_mul : ∀ {A : Type} [Ring A] (Q₁ Q₂ : Polynomial A) (b : ℤ → A) (i : ℤ),
      ((Q₁ * Q₂).sum fun j c => c * b (i - (j : ℤ))) =
        Q₁.sum fun j c => c * (Q₂.sum fun m d => d * b (i - (j : ℤ) - (m : ℤ))) := by
    intro A _ Q₁ Q₂ b
    induction Q₁ using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      intro i
      rw [add_mul, hConv_add (p₁ * Q₂) (p₂ * Q₂) b i,
        hConv_add p₁ p₂ (fun m => Q₂.sum fun k d => d * b (m - (k : ℤ))) i, hp₁, hp₂]
    | monomial n a =>
      intro i
      rw [hConv_mon n a (fun m => Q₂.sum fun k d => d * b (m - (k : ℤ))) i]
      induction Q₂ using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [mul_add, hConv_add ((Polynomial.monomial n a) * q₁) ((Polynomial.monomial n a) * q₂) b i,
          hConv_add q₁ q₂ b (i - (n : ℤ)), mul_add, hq₁, hq₂]
      | monomial m c =>
        rw [Polynomial.monomial_mul_monomial, hConv_mon (n + m) (a * c) b i,
          hConv_mon m c b (i - (n : ℤ)), mul_assoc]
        congr 2
        push_cast; ring
  have hConv_poly : ∀ {A : Type} [Ring A] (Q p : Polynomial A) (i : ℤ),
      (Q.sum fun j c => c * (if 0 ≤ i - (j : ℤ) then p.coeff (i - (j : ℤ)).toNat else 0)) =
        if 0 ≤ i then (Q * p).coeff i.toNat else 0 := by
    intro A _ Q p
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      intro i
      rw [hConv_add q₁ q₂ (fun j => if 0 ≤ j then p.coeff j.toNat else 0) i, hq₁, hq₂, add_mul,
        Polynomial.coeff_add]
      split_ifs <;> simp
    | monomial n a =>
      intro i
      rw [hConv_mon n a (fun j => if 0 ≤ j then p.coeff j.toNat else 0) i]
      by_cases hi : 0 ≤ i
      · rw [if_pos hi]
        by_cases hni : 0 ≤ i - (n : ℤ)
        · rw [if_pos hni]
          have hi_eq : i.toNat = (i - (n : ℤ)).toNat + n := by omega
          rw [hi_eq, Polynomial.coeff_monomial_mul]
        · rw [if_neg hni, mul_zero, Polynomial.coeff_mul]
          refine (Finset.sum_eq_zero fun x hx => ?_).symm
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega), zero_mul]
      · rw [if_neg hi, if_neg (by omega : ¬ 0 ≤ i - (n : ℤ)), mul_zero]
  have hConv_map : ∀ {A B : Type} [Ring A] [Ring B] (φ : A →+* B) (Q : Polynomial A) (b : ℤ → A) (i : ℤ),
      φ (Q.sum fun j c => c * b (i - (j : ℤ))) =
        (Q.map φ).sum fun j c => c * φ (b (i - (j : ℤ))) := by
    intro A B _ _ φ Q b i
    induction Q using Polynomial.induction_on' with
    | add q₁ q₂ hq₁ hq₂ =>
      rw [hConv_add q₁ q₂ b i, map_add, hq₁, hq₂, Polynomial.map_add,
        hConv_add (q₁.map φ) (q₂.map φ) (fun j => φ (b j)) i]
    | monomial n a =>
      rw [hConv_mon n a b i, map_mul, Polynomial.map_monomial,
        hConv_mon n (φ a) (fun j => φ (b j)) i]
  have hConv_cancel : ∀ {A : Type} [Ring A] (Q : Polynomial A) (j₀ : ℕ),
      (∀ j > j₀, Q.coeff j = 0) →
      (∀ x : A, Q.coeff j₀ * x = 0 → x = 0) →
      ∀ (b : ℤ → A), (∃ N : ℤ, ∀ i > N, b i = 0) →
      ∀ (M_bd : ℤ), (∀ i > M_bd, (Q.sum fun j c => c * b (i - (j : ℤ))) = 0) →
      ∀ i > M_bd - (j₀ : ℤ), b i = 0 := by
    intro A _ Q j₀ hdeg hreg b ⟨Nb, hNb⟩ M_bd hzero
    by_contra hnot
    push_neg at hnot
    obtain ⟨i₀, hi₀_gt, hi₀_nz⟩ := hnot
    have hi₀_le : i₀ ≤ Nb := by
      by_contra hgt
      exact hi₀_nz (hNb i₀ (by omega))
    let S_nz : Finset ℤ := (Finset.Ioc (M_bd - (j₀ : ℤ)) Nb).filter (fun i => b i ≠ 0)
    have hS_ne : S_nz.Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hi₀_gt, hi₀_le⟩, hi₀_nz⟩⟩
    let imax := S_nz.max' hS_ne
    have himax_mem : imax ∈ S_nz := Finset.max'_mem S_nz hS_ne
    have himax_gt : M_bd - (j₀ : ℤ) < imax := (Finset.mem_Ioc.mp (Finset.mem_filter.mp himax_mem).1).1
    have himax_nz : b imax ≠ 0 := (Finset.mem_filter.mp himax_mem).2
    have hgt_zero : ∀ i > imax, b i = 0 := by
      intro i hi
      by_cases hiN : i > Nb
      · exact hNb i hiN
      · by_contra hbnz
        have hmem : i ∈ S_nz :=
          Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hbnz⟩
        have hle := Finset.le_max' S_nz i hmem
        omega
    have hconv0 : (Q.sum fun j c => c * b (imax + (j₀ : ℤ) - (j : ℤ))) = 0 :=
      hzero (imax + (j₀ : ℤ)) (by omega)
    dsimp only [Polynomial.sum] at hconv0
    have hsingle : ∑ j ∈ Q.support, Q.coeff j * b (imax + (j₀ : ℤ) - (j : ℤ)) =
        Q.coeff j₀ * b imax := by
      by_cases hj₀ : j₀ ∈ Q.support
      · rw [Finset.sum_eq_single j₀]
        · simp
        · intro j _ hne
          by_cases hlt : j < j₀
          · rw [hgt_zero (imax + (j₀ : ℤ) - (j : ℤ)) (by omega), mul_zero]
          · rw [hdeg j (by omega), zero_mul]
        · intro hnot'; exact (hnot' hj₀).elim
      · have hc0 : Q.coeff j₀ = 0 := Polynomial.notMem_support_iff.mp hj₀
        rw [hc0, zero_mul]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
        by_cases hlt : j < j₀
        · rw [hgt_zero (imax + (j₀ : ℤ) - (j : ℤ)) (by omega), mul_zero]
        · rw [hdeg j (by omega), zero_mul]
    rw [hsingle] at hconv0
    exact himax_nz (hreg (b imax) hconv0)
  have hMv_nz : ∀ (s : MvPolynomial Bool ℂ), s ≠ 0 → mvToPolyPolyC s ≠ 0 := by
    intro s hs h0
    let inv : Polynomial (Polynomial ℂ) →+* MvPolynomial Bool ℂ :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X true))
        (MvPolynomial.X false)
    have hcomp : inv.comp mvToPolyPolyC = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [inv, mvToPolyPolyC]
      · intro b; cases b <;> simp [inv, mvToPolyPolyC]
    have hs0 : s = 0 := by
      have := congrArg inv h0
      rw [map_zero] at this
      exact (RingHom.congr_fun hcomp s).symm.trans this
    exact hs hs0
  have hPolyC_reg : ∀ {R : Type} [Ring R] [Algebra ℂ R] (L : Polynomial ℂ),
      L ≠ 0 → ∀ x : Polynomial R, L.map (algebraMap ℂ R) * x = 0 → x = 0 := by
    intro R _ _ L hL x hx
    by_contra hx0
    let m := L.natDegree
    let n := x.natDegree
    have hα : L.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hL
    have htop0 : (L.map (algebraMap ℂ R) * x).coeff (m + n) = 0 := by rw [hx, Polynomial.coeff_zero]
    rw [Polynomial.coeff_mul] at htop0
    have hsingle : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + n),
        (L.map (algebraMap ℂ R)).coeff p.1 * x.coeff p.2 =
        (L.map (algebraMap ℂ R)).coeff m * x.coeff n := by
      refine Finset.sum_eq_single (m, n) ?_ ?_
      · rintro ⟨i, j⟩ hij hne
        have hsum : i + j = m + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hi : i > m
        · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero, zero_mul]
        · have hj : j > n := by
            have : i ≠ m := fun h => hne (Prod.ext h (by omega))
            omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, mul_zero]
      · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
    rw [hsingle, Polynomial.coeff_map, ← Algebra.smul_def] at htop0
    have hxn0 : x.coeff n = 0 := by
      have hmul := congrArg (fun u : R => (L.coeff m)⁻¹ • u) htop0
      rw [smul_zero, smul_smul, inv_mul_cancel₀ hα, one_smul] at hmul
      exact hmul
    exact Polynomial.leadingCoeff_ne_zero.mpr hx0 hxn0
  have hMv_reg : ∀ (R : Type) [Ring R] [Algebra ℂ R] (s : MvPolynomial Bool ℂ),
      s ≠ 0 →
      let j₀ := (mvToPolyPolyC s).natDegree
      (∀ j > j₀, (mvToPolyPoly R s).coeff j = 0) ∧
      (∀ (u : ℂ), u ≠ 0 → ∀ x : Polynomial R,
        (Polynomial.C (algebraMap ℂ R u) * (mvToPolyPoly R s).coeff j₀) * x = 0 → x = 0) := by
    intro R _ _ s hs
    let j₀ := (mvToPolyPolyC s).natDegree
    have hsnz : mvToPolyPolyC s ≠ 0 := hMv_nz s hs
    have hlead_nz : (mvToPolyPolyC s).coeff j₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsnz
    refine ⟨fun j hj => ?_, fun u hu x hx => ?_⟩
    · change ((mvToPolyPolyC s).map (Polynomial.mapRingHom (algebraMap ℂ R))).coeff j = 0
      rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]
    · change (Polynomial.C (algebraMap ℂ R u) *
        ((mvToPolyPolyC s).map (Polynomial.mapRingHom (algebraMap ℂ R))).coeff j₀) * x = 0 at hx
      rw [Polynomial.coeff_map] at hx
      change (Polynomial.C (algebraMap ℂ R u) * ((mvToPolyPolyC s).coeff j₀).map (algebraMap ℂ R)) * x = 0 at hx
      have heq : Polynomial.C (algebraMap ℂ R u) * ((mvToPolyPolyC s).coeff j₀).map (algebraMap ℂ R) =
          (Polynomial.C u * (mvToPolyPolyC s).coeff j₀).map (algebraMap ℂ R) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
      rw [heq] at hx
      exact hPolyC_reg (Polynomial.C u * (mvToPolyPolyC s).coeff j₀)
        (mul_ne_zero (Polynomial.C_ne_zero.mpr hu) hlead_nz) x hx
  exact ⟨hConv_add, hConv_mon, hConv_mul, hConv_poly, hConv_map, hConv_cancel, hMv_reg⟩

/-- For any trivial-action topological space `Y`, `p ↦ 1 ⊗ₜ p` is injective on
`BorelLoopCohomologyRing Y ℂ`; moreover, for a normalized isomorphism `eY` with
`eY Polynomial.X = borelLambda Y ℂ` and `eY (Polynomial.C a) =
ordinaryToBorelCohomology Y htriv a` for all `a`, `eY.symm` identifies
`algebraMap (MvPolynomial Bool ℂ)` with the canonical
`Polynomial (Polynomial (OrdinaryCohomologyRing Y ℂ))` embedding. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_one_tensor_injective"]
private theorem iritaniColumns_one_tensor_injective
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) :
    (∀ p : BorelLoopCohomologyRing Y ℂ,
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p = 0 → p = 0) ∧
    (∀ (eY : Polynomial (OrdinaryCohomologyRing Y ℂ) ≃+* BorelCohomologyRing Y ℂ),
      eY Polynomial.X = borelLambda Y ℂ →
      (∀ a, eY (Polynomial.C a) = ordinaryToBorelCohomology Y htriv a) →
      ∀ s : MvPolynomial Bool ℂ,
        (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s).map eY.symm.toRingHom =
          ((Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℂ (OrdinaryCohomologyRing Y ℂ)))).comp
            (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
              (fun b : Bool => if b then Polynomial.C Polynomial.X else Polynomial.X))) s) := by
  constructor
  · intro p hp0
    exact borelLoopToRational_injective Y htriv
      (((borelLoopToRational_apply Y p).trans hp0).trans (map_zero _).symm)
  · intro eY heYX heYC s
    let lhsHom : MvPolynomial Bool ℂ →+* Polynomial (Polynomial (OrdinaryCohomologyRing Y ℂ)) :=
      (Polynomial.mapRingHom eY.symm.toRingHom).comp
        (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ))
    let rhsHom : MvPolynomial Bool ℂ →+* Polynomial (Polynomial (OrdinaryCohomologyRing Y ℂ)) :=
      (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℂ (OrdinaryCohomologyRing Y ℂ)))).comp
        (MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
          (fun b : Bool => if b then Polynomial.C Polynomial.X else Polynomial.X))
    have hhom : lhsHom = rhsHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        dsimp only [lhsHom, rhsHom]
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_C,
          Polynomial.map_C]
        let lam : Subring.center (BorelCohomologyRing Y ℂ) :=
          ⟨borelLambda Y ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm Y ℂ x).symm⟩
        have hC := borelLoopParamCenterHom_C Y lam c
        change (borelLoopParamCenterHom Y lam (MvPolynomial.C c)).1.map eY.symm.toRingHom = _
        rw [hC, Polynomial.map_C]
        congr 1
        apply eY.injective
        rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, eY.apply_symm_apply, heYC, AlgHom.commutes]
      · intro b
        dsimp only [lhsHom, rhsHom]
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, MvPolynomial.eval₂Hom_X']
        let lam : Subring.center (BorelCohomologyRing Y ℂ) :=
          ⟨borelLambda Y ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm Y ℂ x).symm⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.map_X]
          change (borelLoopParamCenterHom Y lam (MvPolynomial.X false)).1.map eY.symm.toRingHom = Polynomial.X
          rw [borelLoopParamCenterHom_X_false Y lam, Polynomial.map_X]
        · simp only [↓reduceIte, Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X]
          change (borelLoopParamCenterHom Y lam (MvPolynomial.X true)).1.map eY.symm.toRingHom =
            Polynomial.C Polynomial.X
          rw [borelLoopParamCenterHom_X_true Y lam, Polynomial.map_C]
          congr 1
          apply eY.injective
          rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, eY.apply_symm_apply, heYX]
    exact RingHom.congr_fun hhom s

open scoped Classical in
/-- For `k : ℕ` and a normalized identification `eZ` on the center `Z`
(`eZ Polynomial.X = borelLambda`, `eZ (Polynomial.C a) = ordinaryToBorel` for all `a`),
constructs `D_Z : Polynomial (Polynomial HZ)` lifting `∏_{0 < c ≤ k} factorZNeg c`, with
coefficients vanishing above `r * k` and coefficient at `r * k` equal to the constant
polynomial `Polynomial.C (algebraMap ℂ HZ (∏ m ∈ List.range k, (m + 1) ^ r))`, i.e.
`((k ! : ℂ) ^ r)` times the unit. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_shift_z_denom"]
private theorem iritaniColumns_shift_z_denom
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    let FZ := ComplexPoint Z[X.over,I]
    let HZ := OrdinaryCohomologyRing FZ ℂ
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
    letI : CommGroup (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      { (inferInstance : Group (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ) with
        mul_comm := fun a b => Units.ext (Subtype.ext (Subring.mem_center_iff.mp a.1.2 b.1.1).symm) }
    ∀ (eZ : Polynomial HZ ≃+* BorelCohomologyRing FZ ℂ),
      eZ Polynomial.X = borelLambda FZ ℂ →
      (∀ a, eZ (Polynomial.C a) = ordinaryToBorelCohomology FZ (fun _ _ => rfl) a) →
      ∀ k : ℕ, ∃ D_Z : Polynomial (Polynomial HZ),
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (D_Z.map eZ.toRingHom) =
          (∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c).1.1 ∧
        (∀ j > r * k, D_Z.coeff j = 0) ∧
        D_Z.coeff (r * k) =
          Polynomial.C (algebraMap ℂ HZ (((List.range k).map fun m : ℕ => (((m + 1 : ℕ) : ℤ) : ℂ) ^ r).prod)) := by
  classical
  dsimp only
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  intro eZ heZX heZC k
  let FZ := ComplexPoint Z[X.over,I]
  let HZ := OrdinaryCohomologyRing FZ ℂ
  let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
  let : CommGroup (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
    { (inferInstance : Group (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ) with
      mul_comm := fun a b => Units.ext (Subtype.ext (Subring.mem_center_iff.mp a.1.2 b.1.1).symm) }
  let liftZ (Q : Polynomial (Polynomial HZ)) : LocalizedBorelLoopCohomology FZ ℂ :=
    (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (Q.map eZ.toRingHom)
  have hliftZ_mul : ∀ Q₁ Q₂ : Polynomial (Polynomial HZ), liftZ (Q₁ * Q₂) = liftZ Q₁ * liftZ Q₂ :=
    fun Q₁ Q₂ => by dsimp only [liftZ]; rw [Polynomial.map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hliftZ_add : ∀ Q₁ Q₂ : Polynomial (Polynomial HZ), liftZ (Q₁ + Q₂) = liftZ Q₁ + liftZ Q₂ :=
    fun Q₁ Q₂ => by dsimp only [liftZ]; rw [Polynomial.map_add, TensorProduct.tmul_add]
  have hliftZ_one : liftZ 1 = 1 := by dsimp only [liftZ]; rw [Polynomial.map_one, Algebra.TensorProduct.one_def]
  have hliftZ_C_C : ∀ a : HZ, liftZ (Polynomial.C (Polynomial.C a)) = embedOrdinaryToLocalized FZ a := by
    intro a
    dsimp only [liftZ]
    rw [Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heZC,
      embedOrdinaryToLocalized_spec.1 FZ a, (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).1]
  have hliftZ_C_X : liftZ (Polynomial.C Polynomial.X) = localizedLambda FZ := by
    dsimp only [liftZ]
    rw [Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heZX, localizedLambda_def FZ]
    let lam : Subring.center (BorelCohomologyRing FZ ℂ) :=
      ⟨borelLambda FZ ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm FZ ℂ x).symm⟩
    rw [Algebra.TensorProduct.algebraMap_apply,
      ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    change (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (borelLambda FZ ℂ) =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (borelLoopParamCenterHom FZ lam (MvPolynomial.X true)).1
    rw [borelLoopParamCenterHom_X_true]
  have hliftZ_X : liftZ Polynomial.X = localizedZ FZ := by
    dsimp only [liftZ]
    rw [Polynomial.map_X, localizedZ_def FZ]
    let lam : Subring.center (BorelCohomologyRing FZ ℂ) :=
      ⟨borelLambda FZ ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm FZ ℂ x).symm⟩
    rw [Algebra.TensorProduct.algebraMap_apply,
      ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    change (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.X =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (borelLoopParamCenterHom FZ lam (MvPolynomial.X false)).1
    rw [borelLoopParamCenterHom_X_false]
  have hliftZ_smul : ∀ (a : ℂ) (Q : Polynomial (Polynomial HZ)),
      liftZ (Polynomial.C (Polynomial.C (algebraMap ℂ HZ a)) * Q) = a • liftZ Q := by
    intro a Q
    rw [hliftZ_mul, hliftZ_C_C, embedOrdinaryToLocalized_spec.1 FZ,
      (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).1, AlgHom.commutes]
    dsimp only [liftZ]
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      show Polynomial.C (algebraMap ℂ (BorelCohomologyRing FZ ℂ) a) =
        algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing FZ ℂ) (MvPolynomial.C a) by
        let lam : Subring.center (BorelCohomologyRing FZ ℂ) :=
          ⟨borelLambda FZ ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm FZ ℂ x).symm⟩
        exact (borelLoopParamCenterHom_C FZ lam a).symm,
      ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def,
      show algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (MvPolynomial.C a) =
        algebraMap ℂ (HomogeneousParameterLocalization ℂ) a from rfl,
      ← Algebra.smul_def, ← TensorProduct.smul_tmul']
  have hdeg_lin_pow : ∀ (a b : Polynomial HZ) (n j : ℕ), j > n →
      ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ n).coeff j = 0 := by
    intro a b n
    induction n with
    | zero => intro j hj; rw [pow_zero, Polynomial.coeff_one, if_neg (by omega)]
    | succ n ih =>
      intro j hj
      cases j with
      | zero => omega
      | succ j =>
        rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
          ih (j + 1) (by omega), zero_mul, zero_add, ← mul_assoc, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C, ih j (by omega), zero_mul]
  have hlin_top : ∀ (a b : Polynomial HZ) (n : ℕ),
      ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ n).coeff n = b ^ n := by
    intro a b n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        hdeg_lin_pow a b n (n + 1) (by omega), zero_mul, zero_add, ← mul_assoc,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih, pow_succ]
  have hcs : ∀ {α : Type} (s : Finset α) (fn : α → Polynomial (Polynomial HZ)) (n : ℕ),
      (∑ i ∈ s, fn i).coeff n = ∑ i ∈ s, (fn i).coeff n := by
    intro α s fn n
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih]
  have : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) (I.subschemeι ≫ X.over.hom) :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Z[X.over,I].hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) (I.subschemeι ≫ X.over.hom))
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  let iZ : Z[X.over,I] ⟶ X.over := Over.homMk I.subschemeι rfl
  have : IsClosedImmersion iZ.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  let embZ : TauCeti.SmoothEmbedding
      𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
      𝓘(ℂ, Fin (TopologicalSpace.dim X.over.left) → ℂ) ω
      FZ (ComplexPoint X.over) :=
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map iZ)
      (closedImmersion_complexPoint_isSmoothEmbedding iZ
        (TopologicalSpace.dim X.over.left) (TopologicalSpace.dim I.subscheme))
  have hdimZ : Module.finrank ℂ (Fin r → ℂ) =
      Module.finrank ℂ (Fin (TopologicalSpace.dim X.over.left) → ℂ) -
      Module.finrank ℂ (Fin (TopologicalSpace.dim I.subscheme) → ℂ) := by
    have : JacobsonSpace I.subscheme := LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
    have hcl : closure (closedPoints I.subscheme) = Set.univ := by
      simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
    obtain ⟨zpt, hzpt⟩ : (closedPoints I.subscheme).Nonempty := by
      rw [← closure_nonempty_iff, hcl]; exact Set.univ_nonempty
    have hzX : IsClosed ({I.subschemeι zpt} : Set X.over.left) := by
      simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hzpt
    obtain ⟨m, hmZ, hmX⟩ := codimension zpt
    have hZdim := SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
      (d := TopologicalSpace.dim I.subscheme) (f := I.subschemeι ≫ X.over.hom) zpt hzpt
    have hXdim := SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
      (d := TopologicalSpace.dim X.over.left) (f := X.over.hom) (I.subschemeι zpt) hzX
    have hmZ' : m = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hmZ.trans hZdim)
    have hmX' : m + r = TopologicalSpace.dim X.over.left := Nat.cast_injective (hmX.trans hXdim)
    simp only [Module.finrank_fin_fun]; omega
  let : FiberBundle (Fin r → ℂ) (fun z => embZ.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    embZ.normalSpaceFiberBundle WithTop.top_ne_zero hdimZ
  let : VectorBundle ℂ (Fin r → ℂ) (fun z => embZ.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
    embZ.normalSpaceVectorBundle WithTop.top_ne_zero hdimZ
  let chZ : Fin (r + 1) → HZ :=
    fun a => masterNormalChernClass FZ (Fin r → ℂ)
      (fun z => embZ.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
      (a.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
  have hchZ0 : chZ 0 = 1 :=
    (masterNormalChernClass_spec FZ (Fin r → ℂ)
      (fun z => embZ.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ).1
  let negFac (c : ℤ) : Polynomial (Polynomial HZ) :=
    ∑ a : Fin (r + 1), Polynomial.C (Polynomial.C (chZ a)) *
      (-(Polynomial.C (Polynomial.X : Polynomial HZ)) +
        Polynomial.C (Polynomial.C (algebraMap ℂ HZ (c : ℂ))) * Polynomial.X) ^ (r - a.1)
  let D_Z : Polynomial (Polynomial HZ) := ((List.range k).map fun m : ℕ => negFac ((m + 1 : ℕ) : ℤ)).prod
  refine ⟨D_Z, ?_, ?_⟩
  · have hfac_lift : ∀ a : ℤ, liftZ (negFac a) = (factorZNeg a).1.1 := by
      intro a
      have hv : (factorZNeg a).1.1 =
          ∑ i : Fin (r + 1), embedOrdinaryToLocalized FZ (chZ i) *
            (-(localizedLambda FZ) + (a : ℂ) • localizedZ FZ) ^ (r - i.1) := by
        have hs := congrArg Subtype.val
          ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g a).2.1.choose_spec.unit_spec)
        exact hs.trans (embedOrdinaryToLocalized_spec.2.1 FZ r chZ a)
      rw [hv]
      dsimp only [negFac]
      have hlift_sum : ∀ {α : Type} (t : Finset α) (fn : α → Polynomial (Polynomial HZ)),
          liftZ (∑ x ∈ t, fn x) = ∑ x ∈ t, liftZ (fn x) := fun t fn =>
        Finset.induction_on t (by simp [liftZ]) (fun x t hx ih => by rw [Finset.sum_insert hx, Finset.sum_insert hx, hliftZ_add, ih])
      rw [hlift_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hliftZ_mul, hliftZ_C_C]
      congr 1
      have hpow : ∀ m : ℕ,
          liftZ ((-(Polynomial.C (Polynomial.X : Polynomial HZ)) +
            Polynomial.C (Polynomial.C (algebraMap ℂ HZ (a : ℂ))) * Polynomial.X) ^ m) =
            (-(localizedLambda FZ) + (a : ℂ) • localizedZ FZ) ^ m := by
        intro m
        induction m with
        | zero => simp [hliftZ_one]
        | succ m ih =>
          rw [pow_succ, pow_succ, hliftZ_mul, ih]
          congr 1
          rw [hliftZ_add, hliftZ_smul, hliftZ_X]
          congr 1
          have h0 := hliftZ_add (Polynomial.C (Polynomial.X : Polynomial HZ)) (-(Polynomial.C (Polynomial.X : Polynomial HZ)))
          rw [add_neg_cancel] at h0
          have hz0 : liftZ 0 = 0 := by simp [liftZ]
          rw [hz0, hliftZ_C_X] at h0
          exact eq_neg_of_add_eq_zero_right h0.symm
      exact hpow (r - i.1)
    have hlist : ∀ m : ℕ,
        liftZ (((List.range m).map fun j : ℕ => negFac ((j + 1 : ℕ) : ℤ)).prod) =
          (∏ c ∈ Finset.Ioc 0 (m : ℤ), factorZNeg c).1.1 := by
      intro m
      induction m with
      | zero =>
        have hI : Finset.Ioc (0 : ℤ) (0 : ℤ) = ∅ := by ext c; simp
        simp [hI, hliftZ_one]
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          hliftZ_mul, ih]
        have hI : Finset.Ioc (0 : ℤ) ((m + 1 : ℕ) : ℤ) =
            insert ((m + 1 : ℕ) : ℤ) (Finset.Ioc (0 : ℤ) (m : ℤ)) := by
          ext c; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnot : ((m + 1 : ℕ) : ℤ) ∉ Finset.Ioc (0 : ℤ) (m : ℤ) := by simp
        rw [hI, Finset.prod_insert hnot, Units.val_mul, Subring.coe_mul,
          ← Subring.mem_center_iff.mp (factorZNeg ((m + 1 : ℕ) : ℤ)).1.2, hfac_lift]
    exact hlist k
  · have hnegFac_top : ∀ (c : ℤ),
        (∀ j > r, (negFac c).coeff j = 0) ∧
        (negFac c).coeff r = Polynomial.C (algebraMap ℂ HZ ((c : ℂ) ^ r)) := by
      intro c
      constructor
      · intro j hj
        dsimp only [negFac]
        rw [hcs]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Polynomial.coeff_C_mul, ← Polynomial.C_neg, hdeg_lin_pow _ _ (r - a.1) j (by omega), mul_zero]
      · dsimp only [negFac]
        rw [hcs, Finset.sum_eq_single (0 : Fin (r + 1))]
        · simp only [Fin.val_zero, Nat.sub_zero, hchZ0, Polynomial.C_1, one_mul, ← Polynomial.C_neg,
            hlin_top, ← map_pow]
        · intro a _ ha0
          have hne : r - a.1 < r := by
            have : 0 < a.1 := Nat.pos_of_ne_zero (fun h0 => ha0 (Fin.ext h0))
            omega
          rw [Polynomial.coeff_C_mul, ← Polynomial.C_neg, hdeg_lin_pow _ _ (r - a.1) r hne, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    have hgen : ∀ (ls : List ℤ),
        (∀ j > r * ls.length, (ls.map negFac).prod.coeff j = 0) ∧
        (ls.map negFac).prod.coeff (r * ls.length) =
          Polynomial.C (algebraMap ℂ HZ ((ls.map fun (c : ℤ) => ((c : ℂ) ^ r : ℂ)).prod)) := by
      intro ls
      induction ls with
      | nil =>
        refine ⟨fun j hj => ?_, ?_⟩
        · simp only [List.map_nil, List.prod_nil, List.length_nil, mul_zero] at hj ⊢
          rw [Polynomial.coeff_one, if_neg (by omega)]
        · simp only [List.map_nil, List.prod_nil, List.length_nil, mul_zero,
            Polynomial.coeff_one_zero, map_one, Polynomial.C_1]
      | cons a ls ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, mul_add, mul_one]
        constructor
        · intro j hj
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun p hp => ?_
          have hsum : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          by_cases h1 : p.1 > r
          · rw [(hnegFac_top a).1 p.1 h1, zero_mul]
          · rw [ih.1 p.2 (by omega), mul_zero]
        · rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, r * ls.length)]
          · rw [(hnegFac_top a).2, ih.2, ← Polynomial.C_mul, ← map_mul]
          · rintro ⟨i, j⟩ hij hne
            have hsum : i + j = r * ls.length + r := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
            by_cases h1 : i > r
            · rw [(hnegFac_top a).1 i h1, zero_mul]
            · have h2 : j > r * ls.length := by
                have : i ≠ r := fun h => hne (Prod.ext h (by omega))
                omega
              rw [ih.1 j h2, mul_zero]
          · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))).elim
    have hspec := hgen ((List.range k).map fun m : ℕ => ((m + 1 : ℕ) : ℤ))
    rw [List.length_map, List.length_range, List.map_map, List.map_map] at hspec
    exact hspec

open scoped Classical in
/-- Step C4: if a localized Borel loop class `g_k` with bounded-above `z`-expansion `cSeq` has
vanishing `X`-restriction, then `(ρ (cSeq i)).1 = 0` for all `i : ℤ`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_shift_x_vanish"]
private theorem iritaniColumns_shift_x_vanish
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let F := ComplexPoint W[X.over,I]
    let D_hom : Submonoid (MvPolynomial Bool ℂ) :=
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
    ∀ (g_k : LocalizedBorelLoopCohomology F ℂ) (sK : D_hom)
      (pK : BorelLoopCohomologyRing F ℂ) (cSeq : ℤ → BorelCohomologyRing F ℂ),
      (∃ N : ℤ, ∀ i > N, cSeq i = 0) →
      g_k = Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] pK →
      (∀ i : ℤ,
        ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) sK.val).sum
          fun j c => c * cSeq (i - (j : ℤ))) = if 0 ≤ i then pK.coeff i.toNat else 0) →
      (masterBorelRestrictionHom X.over I g g_k).1 = 0 →
      ∀ i : ℤ, (masterBorelRestriction (R := ℂ) X.over I g (cSeq i)).1 = 0 := by
  classical
  dsimp only
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  intro g_k sK pK cSeq hcBdd hgk_pres hgk_conv hresX0
  let F := ComplexPoint W[X.over,I]
  let FX := ComplexPoint X.over
  let HX := OrdinaryCohomologyRing FX ℂ
  let ρ := masterBorelRestriction (R := ℂ) X.over I g
  let mvToPolyPolyC : MvPolynomial Bool ℂ →+* Polynomial (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun b : Bool => if b then Polynomial.C Polynomial.X else Polynomial.X)
  let mvToPolyPoly (R : Type) [Ring R] [Algebra ℂ R] :
      MvPolynomial Bool ℂ →+* Polynomial (Polynomial R) :=
    (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℂ R))).comp mvToPolyPolyC
  obtain ⟨_, _, _, _, hConv_map, hConv_cancel, hMv_reg⟩ := iritaniColumns_polyConv_props
  obtain ⟨hInjX, hMapX⟩ := iritaniColumns_one_tensor_injective FX (fun _ _ => rfl)
  have hsK_nz : sK.val ≠ 0 :=
    Submonoid.closure_induction (fun p hp => hp.1) one_ne_zero (fun a b _ _ ha hb => mul_ne_zero ha hb) sK.property
  let rX_ring : BorelCohomologyRing F ℂ →+* BorelCohomologyRing FX ℂ :=
    (RingHom.fst _ _).comp ρ.toRingHom
  have hpKX0 : pK.map rX_ring = 0 := by
    apply hInjX
    have h1 : (masterBorelRestrictionHom X.over I g g_k).1 =
        Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] (pK.map rX_ring) := by
      rw [hgk_pres, masterBorelRestrictionHom_apply]
      dsimp only
      have hpb := congrFun (localizedBorelPullback_eq_lTensor (R := ℂ) (Point.continuousMap g.infinityComponent)
        (masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
          (iF := g.infinityComponent) (by simp))) (Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] pK)
      refine hpb.trans ?_
      rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
      congr 1
      refine (borelLoopPullback_apply (R := ℂ) (Point.continuousMap g.infinityComponent)
        (masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
          (iF := g.infinityComponent) (by simp)) pK).trans ?_
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g (pK.coeff n))).symm
    rw [h1] at hresX0
    have hmul := congrArg
      (fun x => algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology FX ℂ) sK.val * x) hresX0
    rw [mul_zero, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at hmul
    have hs1 : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) sK.val *
        Localization.mk 1 sK = 1 := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul, Localization.mk_self]
    rw [hs1] at hmul
    exact hmul
  obtain ⟨eX, heXC, heXX⟩ := borelTrivialActionPolynomial FX (fun _ _ => rfl)
  have hconvX : ∀ i : ℤ,
      ((mvToPolyPoly HX sK.val).sum fun j c => c * eX.symm (rX_ring (cSeq (i - (j : ℤ))))) = 0 := by
    intro i
    have hi := congrArg (fun x => eX.symm (rX_ring x)) (hgk_conv i)
    rw [← hMapX eX heXX heXC sK.val]
    have hpull_alg : ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val).map rX_ring =
        algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing FX ℂ) sK.val := by
      have h := (borelLoopPullback (R := ℂ) (Point.continuousMap g.infinityComponent)
        (masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
          (iF := g.infinityComponent) (by simp))).commutes sK.val
      have hbl := borelLoopPullback_apply (R := ℂ) (Point.continuousMap g.infinityComponent)
        (masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
          (iF := g.infinityComponent) (by simp))
        ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val)
      refine (Polynomial.ext fun n => ?_).trans (hbl.symm.trans h)
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g _)
    have hconv_eq : (((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing FX ℂ) sK.val).map eX.symm.toRingHom).sum
          fun j c => c * eX.symm (rX_ring (cSeq (i - (j : ℤ))))) =
        eX.symm (rX_ring (((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val).sum
          fun j c => c * cSeq (i - (j : ℤ)))) := by
      change _ = eX.symm.toRingHom (rX_ring _)
      rw [hConv_map rX_ring _ cSeq i, hpull_alg,
        hConv_map eX.symm.toRingHom _ (fun j => rX_ring (cSeq j)) i]
      rfl
    rw [hconv_eq, hi]
    split_ifs with h0i
    · have h0 : (pK.map rX_ring).coeff i.toNat = 0 := by rw [hpKX0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map] at h0
      rw [h0, map_zero]
    · simp
  obtain ⟨hdegX, hregX⟩ := hMv_reg HX sK.val hsK_nz
  have hregX' : ∀ x : Polynomial HX, (mvToPolyPoly HX sK.val).coeff (mvToPolyPolyC sK.val).natDegree * x = 0 → x = 0 :=
    fun x hx => hregX 1 one_ne_zero x (by rw [map_one, Polynomial.C_1, one_mul]; exact hx)
  have hbX_bdd : ∃ N : ℤ, ∀ i > N, eX.symm (rX_ring (cSeq i)) = 0 :=
    hcBdd.imp fun N hN i hi => by rw [hN i hi, map_zero, map_zero]
  intro i
  have h0 := hConv_cancel (mvToPolyPoly HX sK.val) (mvToPolyPolyC sK.val).natDegree
    hdegX hregX' (fun j => eX.symm (rX_ring (cSeq j))) hbX_bdd
    (i + ((mvToPolyPolyC sK.val).natDegree : ℤ) - 1) (fun m _ => hconvX m) i (by omega)
  exact eX.symm.injective (h0.trans (map_zero _).symm)

open scoped Classical in
/-- Steps C4–C5: for `1 ≤ k`, if a localized Borel loop class `g_k` has a bounded-above
`z`-expansion `cSeq` (vanishing for `i > N`, convolution identity against `sK`, `pK`)
representing it in the localized coefficient model, with vanishing `X`-restriction and
`Z`-restriction equal to `multZ k` (inverse negative-weight factors over `0 < c ≤ k` times
positive-weight factors over `-k < c ≤ 0`) times the `k`-translate of a constant class of
`λ`-degree `≤ r - 1`, then `(ρ (cSeq i)).1 = 0` for all `i : ℤ` and
`(ρ (cSeq z')).2.1 = 0` for all `z' : ℕ`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_shift_x_z_vanish"]
theorem iritaniColumns_shift_x_z_vanish
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let F := ComplexPoint W[X.over,I]
    let FZ := ComplexPoint Z[X.over,I]
    let HZ := OrdinaryCohomologyRing FZ ℂ
    let D_hom : Submonoid (MvPolynomial Bool ℂ) :=
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
    let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
    let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
    let multZ (j : ℤ) : LocalizedBorelLoopCohomology FZ ℂ :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg j *
       iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-j)).1.1
    ∀ (eZ : Polynomial HZ ≃+* BorelCohomologyRing FZ ℂ),
      eZ Polynomial.X = borelLambda FZ ℂ →
      (∀ a, eZ (Polynomial.C a) = ordinaryToBorelCohomology FZ (fun _ _ => rfl) a) →
      ∀ (vd : BorelCohomologyRing F ℂ),
        (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g vd).2.1)).natDegree ≤ r - 1 →
        ∀ (k : ℕ), 1 ≤ k →
          ∀ (g_k : LocalizedBorelLoopCohomology F ℂ) (sK : D_hom)
            (pK : BorelLoopCohomologyRing F ℂ) (cSeq : ℤ → BorelCohomologyRing F ℂ),
            (∃ N : ℤ, ∀ i > N, cSeq i = 0) →
            g_k = Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] pK →
            (∀ i : ℤ,
              ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) sK.val).sum
                fun j c => c * cSeq (i - (j : ℤ))) = if 0 ≤ i then pK.coeff i.toNat else 0) →
            (masterBorelRestrictionHom X.over I g g_k).1 = 0 →
            (masterBorelRestrictionHom X.over I g g_k).2.1 =
              multZ (k : ℤ) * localizedBorelTranslate FZ (fun _ _ => rfl) (k : ℤ)
                ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                  Polynomial.C ((masterBorelRestriction (R := ℂ) X.over I g vd).2.1)) →
            (∀ i : ℤ, (masterBorelRestriction (R := ℂ) X.over I g (cSeq i)).1 = 0) ∧
            (∀ z' : ℕ, (masterBorelRestriction (R := ℂ) X.over I g (cSeq (z' : ℤ))).2.1 = 0) := by
  classical
  dsimp only
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : ConnectedSpace I.subscheme := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  intro eZ heZX heZC vd hvDeg k hk_pos g_k sK pK cSeq hcBdd hgk_pres hgk_conv hresX0 hresZ_eq
  let F := ComplexPoint W[X.over,I]
  let FX := ComplexPoint X.over
  let FZ := ComplexPoint Z[X.over,I]
  let HX := OrdinaryCohomologyRing FX ℂ
  let HZ := OrdinaryCohomologyRing FZ ℂ
  let ρ := masterBorelRestriction (R := ℂ) X.over I g
  let factorZNeg (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.1.choose_spec.unit
  let factorZPos (c : ℤ) : (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
    (masterNormalFactors_central_and_isUnit X.over I r hr codimension g c).2.2.1.choose_spec.unit
  let multZ (j : ℤ) : LocalizedBorelLoopCohomology FZ ℂ :=
    (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg j *
     iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-j)).1.1
  let mvToPolyPolyC : MvPolynomial Bool ℂ →+* Polynomial (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun b : Bool => if b then Polynomial.C Polynomial.X else Polynomial.X)
  let mvToPolyPoly (R : Type) [Ring R] [Algebra ℂ R] :
      MvPolynomial Bool ℂ →+* Polynomial (Polynomial R) :=
    (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℂ R))).comp mvToPolyPolyC
  obtain ⟨_, _, hConv_mul, hConv_poly, hConv_map, hConv_cancel, hMv_reg⟩ := iritaniColumns_polyConv_props
  obtain ⟨hInjZ, hMapZ⟩ := iritaniColumns_one_tensor_injective FZ (fun _ _ => rfl)
  have hsK_nz : sK.val ≠ 0 :=
    Submonoid.closure_induction (fun p hp => hp.1) one_ne_zero (fun a b _ _ ha hb => mul_ne_zero ha hb) sK.property
  -- Part 1: Component `X` vanishes -> `∀ i : ℤ, (ρ (cSeq i)).1 = 0`.
  have hcSeq_X0 : ∀ i : ℤ, (ρ (cSeq i)).1 = 0 :=
    iritaniColumns_shift_x_vanish X I g g_k sK pK cSeq hcBdd hgk_pres hgk_conv hresX0
  -- Part 2: Component `Z` degree bound -> `∀ z' : ℕ, (ρ (cSeq z')).2.1 = 0`.
  have hcSeq_Z0 : ∀ z' : ℕ, (ρ (cSeq (z' : ℤ))).2.1 = 0 := by
    let rZ_ring : BorelCohomologyRing F ℂ →+* BorelCohomologyRing FZ ℂ :=
      (RingHom.fst _ _).comp ((RingHom.snd _ _).comp ρ.toRingHom)
    let fZ : Polynomial HZ := eZ.symm ((ρ vd).2.1)
    have hfZ_deg : fZ.natDegree ≤ r - 1 := hvDeg
    let eZ_loop : BorelLoopCohomologyRing FZ ℂ ≃+* Polynomial (Polynomial HZ) :=
      { toFun := Polynomial.map eZ.symm.toRingHom
        invFun := Polynomial.map eZ.toRingHom
        left_inv := fun p => by
          rw [Polynomial.map_map]
          have h1 : eZ.toRingHom.comp eZ.symm.toRingHom = RingHom.id _ :=
            RingHom.ext fun x => eZ.apply_symm_apply x
          rw [h1]
          apply Polynomial.ext; intro n; rw [Polynomial.coeff_map, RingHom.id_apply]
        right_inv := fun p => by
          rw [Polynomial.map_map]
          have h1 : eZ.symm.toRingHom.comp eZ.toRingHom = RingHom.id _ :=
            RingHom.ext fun x => eZ.symm_apply_apply x
          rw [h1]
          apply Polynomial.ext; intro n; rw [Polynomial.coeff_map, RingHom.id_apply]
        map_mul' := fun _ _ => Polynomial.map_mul _
        map_add' := fun _ _ => Polynomial.map_add _ }
    have heZ_loop_apply : ∀ p : BorelLoopCohomologyRing FZ ℂ, eZ_loop p = p.map eZ.symm.toRingHom := fun _ => rfl
    have heZ_loop_symm_apply : ∀ Q : Polynomial (Polynomial HZ), eZ_loop.symm Q = Q.map eZ.toRingHom := fun _ => rfl
    let liftZ (Q : Polynomial (Polynomial HZ)) : LocalizedBorelLoopCohomology FZ ℂ :=
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (eZ_loop.symm Q)
    have hliftZ_mul : ∀ Q₁ Q₂ : Polynomial (Polynomial HZ), liftZ (Q₁ * Q₂) = liftZ Q₁ * liftZ Q₂ :=
      fun Q₁ Q₂ => by dsimp only [liftZ]; rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hliftZ_add : ∀ Q₁ Q₂ : Polynomial (Polynomial HZ), liftZ (Q₁ + Q₂) = liftZ Q₁ + liftZ Q₂ :=
      fun Q₁ Q₂ => by dsimp only [liftZ]; rw [map_add, TensorProduct.tmul_add]
    have hliftZ_one : liftZ 1 = 1 := by dsimp only [liftZ]; rw [map_one, Algebra.TensorProduct.one_def]
    have hliftZ_C_C : ∀ a : HZ, liftZ (Polynomial.C (Polynomial.C a)) = embedOrdinaryToLocalized FZ a := by
      intro a
      dsimp only [liftZ]
      rw [heZ_loop_symm_apply, Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heZC,
        embedOrdinaryToLocalized_spec.1 FZ a, (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).1]
    have hliftZ_C_X : liftZ (Polynomial.C Polynomial.X) = localizedLambda FZ := by
      dsimp only [liftZ]
      rw [heZ_loop_symm_apply, Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heZX,
        localizedLambda_def FZ]
      let lam : Subring.center (BorelCohomologyRing FZ ℂ) :=
        ⟨borelLambda FZ ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm FZ ℂ x).symm⟩
      rw [Algebra.TensorProduct.algebraMap_apply,
        ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
        ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (borelLambda FZ ℂ) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (borelLoopParamCenterHom FZ lam (MvPolynomial.X true)).1
      rw [borelLoopParamCenterHom_X_true]
    have hliftZ_X : liftZ Polynomial.X = localizedZ FZ := by
      dsimp only [liftZ]
      rw [heZ_loop_symm_apply, Polynomial.map_X, localizedZ_def FZ]
      let lam : Subring.center (BorelCohomologyRing FZ ℂ) :=
        ⟨borelLambda FZ ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm FZ ℂ x).symm⟩
      rw [Algebra.TensorProduct.algebraMap_apply,
        ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
        ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      change (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.X =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (borelLoopParamCenterHom FZ lam (MvPolynomial.X false)).1
      rw [borelLoopParamCenterHom_X_false]
    have hliftZ_smul : ∀ (a : ℂ) (Q : Polynomial (Polynomial HZ)),
        liftZ (Polynomial.C (Polynomial.C (algebraMap ℂ HZ a)) * Q) = a • liftZ Q := by
      intro a Q
      rw [hliftZ_mul, hliftZ_C_C, embedOrdinaryToLocalized_spec.1 FZ,
        (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).1, AlgHom.commutes]
      dsimp only [liftZ]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        show Polynomial.C (algebraMap ℂ (BorelCohomologyRing FZ ℂ) a) =
          algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing FZ ℂ) (MvPolynomial.C a) by
          let lam : Subring.center (BorelCohomologyRing FZ ℂ) :=
            ⟨borelLambda FZ ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm FZ ℂ x).symm⟩
          exact (borelLoopParamCenterHom_C FZ lam a).symm,
        ← Algebra.smul_def, ← TensorProduct.smul_tmul, Algebra.smul_def,
        show algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (MvPolynomial.C a) =
          algebraMap ℂ (HomogeneousParameterLocalization ℂ) a from rfl,
        ← Algebra.smul_def, ← TensorProduct.smul_tmul']
    have htrans_lam : ∀ b : ℤ,
        localizedBorelTranslate FZ (fun _ _ => rfl) b (localizedLambda FZ) =
          localizedLambda FZ - (b : ℂ) • localizedZ FZ := by
      intro b
      rw [localizedLambda_def FZ, localizedZ_def FZ]
      have h1 := (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).2.2.2.2.2.1 b
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (MvPolynomial.X true))
      rw [← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)] at h1
      rw [h1, (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.1,
        ← IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ),
        map_sub, map_mul, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ), ← Algebra.smul_def]
    have htrans_ord : ∀ (b : ℤ) (a : HZ),
        localizedBorelTranslate FZ (fun _ _ => rfl) b (embedOrdinaryToLocalized FZ a) =
          embedOrdinaryToLocalized FZ a := by
      intro b a
      rw [embedOrdinaryToLocalized_spec.1 FZ a,
        ← (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).2.1 (1 ⊗ₜ[ℂ] a),
        (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).2.2.1 b 1 a, map_one]
    -- Translated `fZ`: `fZ_tr = fZ.eval₂ (C ∘ C) (C X - k • X)`.
    let fZ_tr : Polynomial (Polynomial HZ) :=
      fZ.eval₂ (Polynomial.C.comp Polynomial.C)
        (Polynomial.C Polynomial.X - Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X)
    have hfZ_tr_lift : liftZ fZ_tr =
        localizedBorelTranslate FZ (fun _ _ => rfl) (k : ℤ)
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            Polynomial.C ((ρ vd).2.1)) := by
      have hrew : (ρ vd).2.1 = eZ fZ := (eZ.apply_symm_apply _).symm
      rw [hrew]
      suffices hgen : ∀ q : Polynomial HZ,
          liftZ (q.eval₂ (Polynomial.C.comp Polynomial.C)
            (Polynomial.C Polynomial.X - Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X)) =
          localizedBorelTranslate FZ (fun _ _ => rfl) (k : ℤ)
            ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (eZ q)) by
        exact hgen fZ
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ =>
        rw [Polynomial.eval₂_add, hliftZ_add, hq₁, hq₂, map_add, Polynomial.C_add,
          TensorProduct.tmul_add, map_add]
      | monomial n a =>
        rw [Polynomial.eval₂_monomial, RingHom.comp_apply, hliftZ_mul, hliftZ_C_C]
        have hpow_lift : ∀ m : ℕ,
            liftZ ((Polynomial.C Polynomial.X - Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X) ^ m) =
              (localizedLambda FZ - (k : ℂ) • localizedZ FZ) ^ m := by
          intro m
          induction m with
          | zero => simp [hliftZ_one]
          | succ m ih =>
            rw [pow_succ, pow_succ, hliftZ_mul, ih]
            congr 1
            rw [sub_eq_add_neg, hliftZ_add, hliftZ_C_X]
            have hneg : liftZ (-(Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X)) =
                -((k : ℂ) • localizedZ FZ) := by
              have h0 := hliftZ_add (Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X)
                (-(Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X))
              rw [add_neg_cancel] at h0
              have hz0 : liftZ 0 = 0 := by simp [liftZ]
              rw [hz0, hliftZ_smul, hliftZ_X] at h0
              exact eq_neg_of_add_eq_zero_right h0.symm
            rw [hneg, sub_eq_add_neg]
        rw [hpow_lift, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, heZC, heZX, Polynomial.C_mul]
        have htmul_prod : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (Polynomial.C (ordinaryToBorelCohomology FZ (fun _ _ => rfl) a) *
             Polynomial.C (borelLambda FZ ℂ ^ n)) =
            embedOrdinaryToLocalized FZ a * (localizedLambda FZ) ^ n := by
          rw [embedOrdinaryToLocalized_spec.1 FZ a, (trivialActionLocalizedHom_spec FZ (fun _ _ => rfl)).1,
            ← hliftZ_C_X]
          have hpow_C : (liftZ (Polynomial.C Polynomial.X)) ^ n =
              (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                Polynomial.C (borelLambda FZ ℂ ^ n) := by
            induction n with
            | zero => rw [pow_zero, pow_zero, Polynomial.C_1, Algebra.TensorProduct.one_def]
            | succ m ih =>
              rw [pow_succ, ih, pow_succ]
              dsimp only [liftZ]
              rw [heZ_loop_symm_apply, Polynomial.map_C, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
                heZX, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Polynomial.C_mul]
          rw [hpow_C, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [htmul_prod, map_mul, map_pow, htrans_lam (k : ℤ), htrans_ord (k : ℤ) a, Int.cast_natCast]
    -- Degree bounds on `fZ_tr`, `P_pos`, `D_Z`.
    have hdeg_lin_pow : ∀ (a b : Polynomial HZ) (n j : ℕ), j > n →
        ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ n).coeff j = 0 := by
      intro a b n
      induction n with
      | zero => intro j hj; rw [pow_zero, Polynomial.coeff_one, if_neg (by omega)]
      | succ n ih =>
        intro j hj
        cases j with
        | zero => omega
        | succ j =>
          rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
            ih (j + 1) (by omega), zero_mul, zero_add, ← mul_assoc, Polynomial.coeff_mul_X,
            Polynomial.coeff_mul_C, ih j (by omega), zero_mul]
    have hcs : ∀ {α : Type} (s : Finset α) (fn : α → Polynomial (Polynomial HZ)) (n : ℕ),
        (∑ i ∈ s, fn i).coeff n = ∑ i ∈ s, (fn i).coeff n := by
      intro α s fn n
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [Finset.sum_insert hx, ih]
    have hev2_sum : ∀ {α : Type} (s : Finset α) (fn : α → Polynomial HZ)
        (x : Polynomial (Polynomial HZ)),
        (∑ i ∈ s, fn i).eval₂ (Polynomial.C.comp Polynomial.C) x =
          ∑ i ∈ s, (fn i).eval₂ (Polynomial.C.comp Polynomial.C) x := by
      intro α s fn x
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval₂_add, ih]
    have hfZ_tr_deg : ∀ j > r - 1, fZ_tr.coeff j = 0 := by
      intro j hj
      have hsum_fZ : fZ = ∑ i ∈ fZ.support, Polynomial.monomial i (fZ.coeff i) := Polynomial.as_sum_support fZ
      dsimp only [fZ_tr]
      rw [hsum_fZ, hev2_sum, hcs]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ r - 1 := (Polynomial.le_natDegree_of_mem_supp i hi).trans hfZ_deg
      rw [Polynomial.eval₂_monomial, RingHom.comp_apply, Polynomial.coeff_C_mul]
      have hsub : Polynomial.C Polynomial.X - Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X =
          Polynomial.C Polynomial.X + Polynomial.C (-Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X := by
        rw [sub_eq_add_neg, Polynomial.C_neg]
        congr 1
        exact (eq_neg_of_add_eq_zero_left (by rw [← add_mul, neg_add_cancel, zero_mul]) :
          (-Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ)))) * Polynomial.X =
            -(Polynomial.C (Polynomial.C (algebraMap ℂ HZ (k : ℂ))) * Polynomial.X)).symm
      rw [hsub, hdeg_lin_pow _ _ i j (by omega), mul_zero]
    let : CommGroup (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ :=
      { (inferInstance : Group (Subring.center (LocalizedBorelLoopCohomology FZ ℂ))ˣ) with
        mul_comm := fun a b => Units.ext (Subtype.ext (Subring.mem_center_iff.mp a.1.2 b.1.1).symm) }
    let posFac (c : ℤ) : Polynomial (Polynomial HZ) :=
      Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C (algebraMap ℂ HZ (c : ℂ))) * Polynomial.X
    let P_pos : Polynomial (Polynomial HZ) := ((List.range k).map fun m : ℕ => posFac (-(m : ℤ))).prod
    have hP_pos_lift : liftZ P_pos =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-(k : ℤ))).1.1 := by
      have hm : iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-(k : ℤ)) =
          ∏ c ∈ Finset.Ioc (-(k : ℤ)) 0, factorZPos c := by
        dsimp only [iritaniChernMultiplier]; rw [if_pos (by omega)]
      rw [hm]
      have hlist : ∀ m : ℕ,
          liftZ (((List.range m).map fun j : ℕ => posFac (-(j : ℤ))).prod) =
            (∏ c ∈ Finset.Ioc (-(m : ℤ)) 0, factorZPos c).1.1 := by
        intro m
        induction m with
        | zero =>
          have hI : Finset.Ioc (-(0 : ℤ)) 0 = ∅ := by ext c; simp
          simp [hI, hliftZ_one]
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            hliftZ_mul, ih]
          have hI : Finset.Ioc (-((m + 1 : ℕ) : ℤ)) 0 = insert (-(m : ℤ)) (Finset.Ioc (-(m : ℤ)) 0) := by
            ext c; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : (-(m : ℤ)) ∉ Finset.Ioc (-(m : ℤ)) 0 := by simp
          rw [hI, Finset.prod_insert hnot, Units.val_mul, Subring.coe_mul,
            ← Subring.mem_center_iff.mp (factorZPos (-(m : ℤ))).1.2]
          congr 1
          have hv : (factorZPos (-(m : ℤ))).1.1 = masterNormalFactorZPos X.over I (-(m : ℤ)) :=
            congrArg Subtype.val ((masterNormalFactors_central_and_isUnit X.over I r hr codimension g (-(m : ℤ))).2.2.1.choose_spec.unit_spec)
          rw [hv, masterNormalFactorZPos_def, hliftZ_add, hliftZ_C_X, hliftZ_smul, hliftZ_X]
      exact hlist k
    have hP_pos_deg : ∀ j > k - 1, P_pos.coeff j = 0 := by
      have hprod_deg : ∀ (ls : List ℤ) (j : ℕ), j > ls.length → (ls.map posFac).prod.coeff j = 0 := by
        intro ls
        induction ls with
        | nil => intro j hj; rw [List.map_nil, List.prod_nil, Polynomial.coeff_one, if_neg (by simp at hj; omega)]
        | cons a ls ih =>
          intro j hj
          simp only [List.length_cons, List.map_cons, List.prod_cons] at hj ⊢
          cases j with
          | zero => omega
          | succ j =>
            dsimp only [posFac]
            rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, ih (j + 1) (by omega), mul_zero,
              zero_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
              ih j (by omega), mul_zero]
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      intro j hj
      dsimp only [P_pos]
      rw [hk'] at hj ⊢
      have hsplit : ((List.range (k' + 1)).map fun m : ℕ => posFac (-(m : ℤ))).prod =
          posFac 0 * (((List.range k').map fun m : ℕ => -((m + 1 : ℕ) : ℤ)).map posFac).prod := by
        rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, List.map_map]
        rfl
      have hfac0 : posFac 0 = Polynomial.C Polynomial.X := by simp [posFac]
      rw [hsplit, hfac0, Polynomial.coeff_C_mul, hprod_deg _ j (by simp; omega), mul_zero]
    obtain ⟨D_Z, hDZ_lift0, hDZ_top⟩ := iritaniColumns_shift_z_denom X I r hr codimension g eZ heZX heZC k
    have hDZ_lift : liftZ D_Z = (∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c).1.1 := hDZ_lift0
    let S_Z : Polynomial (Polynomial HZ) := mvToPolyPoly HZ sK.val
    have hSZ_lift : liftZ S_Z = algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology FZ ℂ) sK.val := by
      dsimp only [liftZ, S_Z]
      rw [← hMapZ eZ heZX heZC sK.val]
      rw [← heZ_loop_apply, eZ_loop.symm_apply_apply, Algebra.TensorProduct.algebraMap_apply,
        ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
        ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have hpolyZ_eq : D_Z * eZ_loop (pK.map rZ_ring) = S_Z * (P_pos * fZ_tr) := by
      apply eZ_loop.symm.injective
      apply sub_eq_zero.mp
      apply hInjZ
      rw [TensorProduct.tmul_sub, sub_eq_zero]
      change liftZ (D_Z * eZ_loop (pK.map rZ_ring)) = liftZ (S_Z * (P_pos * fZ_tr))
      rw [hliftZ_mul, hliftZ_mul, hliftZ_mul, hDZ_lift, hSZ_lift, hP_pos_lift, hfZ_tr_lift]
      have h1 : (masterBorelRestrictionHom X.over I g g_k).2.1 =
          Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] (pK.map rZ_ring) := by
        rw [hgk_pres, masterBorelRestrictionHom_apply]
        dsimp only
        have hpb := congrFun (localizedBorelPullback_eq_lTensor (R := ℂ) (Point.continuousMap g.centerComponent)
          (masterFixedInclusion_equivariant g Limits.coprod.inr
            (iF := g.centerComponent) (by simp))) (Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] pK)
        refine hpb.trans ?_
        rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
        congr 1
        refine (borelLoopPullback_apply (R := ℂ) (Point.continuousMap g.centerComponent)
          (masterFixedInclusion_equivariant g Limits.coprod.inr
            (iF := g.centerComponent) (by simp)) pK).trans ?_
        apply Polynomial.ext; intro n
        rw [Polynomial.coeff_map, Polynomial.coeff_map]
        exact (congrArg (fun x => x.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g (pK.coeff n))).symm
      have hmul_sK : algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology FZ ℂ) sK.val *
          (masterBorelRestrictionHom X.over I g g_k).2.1 = liftZ (eZ_loop (pK.map rZ_ring)) := by
        rw [h1, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
        have hs1 : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) sK.val *
            Localization.mk 1 sK = 1 := by
          rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul, Localization.mk_self]
        rw [hs1]
        dsimp only [liftZ]
        rw [eZ_loop.symm_apply_apply]
      rw [← hmul_sK, hresZ_eq]
      have hcomm_sK : Commute (∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c).1.1
          (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology FZ ℂ) sK.val) :=
        (Subring.mem_center_iff.mp (∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c).1.2 _).symm
      have hDZ_cancel : (∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c).1.1 * multZ (k : ℤ) =
          (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZPos (-(k : ℤ))).1.1 := by
        dsimp only [multZ]
        have hneg : iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology FZ ℂ)) factorZNeg (k : ℤ) =
            (∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c)⁻¹ := by
          dsimp only [iritaniChernMultiplier]; rw [if_neg (by omega), if_neg (by omega)]
        rw [hneg, Units.val_mul, Subring.coe_mul, ← mul_assoc]
        have hinv : (∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c).1.1 *
            ((∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c)⁻¹).1.1 = 1 := by
          rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, OneMemClass.coe_one]
        rw [hinv, one_mul]
      calc (∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c).1.1 *
            (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology FZ ℂ) sK.val *
              (multZ (k : ℤ) * localizedBorelTranslate FZ (fun _ _ => rfl) (k : ℤ) _))
          = algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology FZ ℂ) sK.val *
            (((∏ c ∈ Finset.Ioc 0 (k : ℤ), factorZNeg c).1.1 * multZ (k : ℤ)) *
              localizedBorelTranslate FZ (fun _ _ => rfl) (k : ℤ) _) := by
            rw [← mul_assoc, hcomm_sK.eq, mul_assoc, mul_assoc]
        _ = _ := by rw [hDZ_cancel]
    let j₀ := (mvToPolyPolyC sK.val).natDegree
    obtain ⟨hSZ_deg, hSZ_reg⟩ := hMv_reg HZ sK.val hsK_nz
    have hDZS_top : (∀ j > r * k + j₀, (D_Z * S_Z).coeff j = 0) ∧
        ∀ x : Polynomial HZ, (D_Z * S_Z).coeff (r * k + j₀) * x = 0 → x = 0 := by
      constructor
      · intro j hj
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hsum : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        by_cases h1 : p.1 > r * k
        · rw [hDZ_top.1 p.1 h1, zero_mul]
        · have hp2 : p.2 > (mvToPolyPolyC sK.val).natDegree := by dsimp only [j₀] at hj; omega
          rw [hSZ_deg p.2 hp2, mul_zero]
      · intro x hx
        rw [Polynomial.coeff_mul] at hx
        have hsingle : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (r * k + j₀),
            D_Z.coeff p.1 * S_Z.coeff p.2 = D_Z.coeff (r * k) * S_Z.coeff j₀ := by
          refine Finset.sum_eq_single (r * k, j₀) ?_ ?_
          · rintro ⟨i, j⟩ hij hne
            have hsum : i + j = r * k + j₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
            by_cases h1 : i > r * k
            · rw [hDZ_top.1 i h1, zero_mul]
            · have h2 : j > (mvToPolyPolyC sK.val).natDegree := by
                have : i ≠ r * k := fun h => hne (Prod.ext h (by omega))
                dsimp only [j₀] at hsum; omega
              rw [hSZ_deg j h2, mul_zero]
          · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
        rw [hsingle, hDZ_top.2] at hx
        have hu_nz : (((List.range k).map fun m : ℕ => (((m + 1 : ℕ) : ℤ) : ℂ) ^ r).prod) ≠ 0 := by
          refine List.prod_ne_zero fun h0 => ?_
          rw [List.mem_map] at h0
          obtain ⟨m, _, hm⟩ := h0
          have hne : ((((m + 1 : ℕ) : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          exact pow_ne_zero r hne hm
        exact hSZ_reg _ hu_nz x hx
    have hRHS_deg : ∀ j > j₀ + (k - 1) + (r - 1), (S_Z * (P_pos * fZ_tr)).coeff j = 0 := by
      intro j hj
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases h1 : p.1 > j₀
      · have hp1 : p.1 > (mvToPolyPolyC sK.val).natDegree := h1
        rw [hSZ_deg p.1 hp1, zero_mul]
      · have h2 : p.2 > (k - 1) + (r - 1) := by omega
        have hPf0 : (P_pos * fZ_tr).coeff p.2 = 0 := by
          rw [Polynomial.coeff_mul]
          refine Finset.sum_eq_zero fun q' hq' => ?_
          have hsum' : q'.1 + q'.2 = p.2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'
          by_cases hq1 : q'.1 > k - 1
          · rw [hP_pos_deg q'.1 hq1, zero_mul]
          · rw [hfZ_tr_deg q'.2 (by omega), mul_zero]
        rw [hPf0, mul_zero]
    have hconvZ_eq : ∀ i : ℤ,
        ((D_Z * S_Z).sum fun j c => c * eZ.symm (rZ_ring (cSeq (i - (j : ℤ))))) =
        if 0 ≤ i then (S_Z * (P_pos * fZ_tr)).coeff i.toNat else 0 := by
      intro i
      rw [hConv_mul D_Z S_Z (fun j => eZ.symm (rZ_ring (cSeq j))) i]
      have hSZ_conv : ∀ m : ℤ,
          (S_Z.sum fun j c => c * eZ.symm (rZ_ring (cSeq (m - (j : ℤ))))) =
          if 0 ≤ m then (eZ_loop (pK.map rZ_ring)).coeff m.toNat else 0 := by
        intro m
        have hm := congrArg (fun x => eZ.symm (rZ_ring x)) (hgk_conv m)
        dsimp only [S_Z]
        rw [← hMapZ eZ heZX heZC sK.val]
        have hpull_alg : ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val).map rZ_ring =
            algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing FZ ℂ) sK.val := by
          have h := (borelLoopPullback (R := ℂ) (Point.continuousMap g.centerComponent)
            (masterFixedInclusion_equivariant g Limits.coprod.inr
              (iF := g.centerComponent) (by simp))).commutes sK.val
          have hbl := borelLoopPullback_apply (R := ℂ) (Point.continuousMap g.centerComponent)
            (masterFixedInclusion_equivariant g Limits.coprod.inr
              (iF := g.centerComponent) (by simp))
            ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val)
          refine (Polynomial.ext fun n => ?_).trans (hbl.symm.trans h)
          rw [Polynomial.coeff_map, Polynomial.coeff_map]
          exact congrArg (fun x => x.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g _)
        have heq_m : (((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing FZ ℂ) sK.val).map eZ.symm.toRingHom).sum
              fun j c => c * eZ.symm (rZ_ring (cSeq (m - (j : ℤ))))) =
            eZ.symm (rZ_ring (((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val).sum
              fun j c => c * cSeq (m - (j : ℤ)))) := by
          change _ = eZ.symm.toRingHom (rZ_ring _)
          rw [hConv_map rZ_ring _ cSeq m, hpull_alg,
            hConv_map eZ.symm.toRingHom _ (fun j => rZ_ring (cSeq j)) m]
          rfl
        rw [heq_m, hm]
        split_ifs with h0m
        · rw [heZ_loop_apply, Polynomial.coeff_map, Polynomial.coeff_map]; rfl
        · rw [map_zero, map_zero]
      have hsum_rew : (D_Z.sum fun j c => c * (S_Z.sum fun m d => d * eZ.symm (rZ_ring (cSeq (i - (j : ℤ) - (m : ℤ)))))) =
          (D_Z.sum fun j c => c * (if 0 ≤ i - (j : ℤ) then (eZ_loop (pK.map rZ_ring)).coeff (i - (j : ℤ)).toNat else 0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only
        rw [hSZ_conv (i - (j : ℤ))]
      rw [hsum_rew, hConv_poly, hpolyZ_eq]
    have hconvZ_zero : ∀ i > ((j₀ + (k - 1) + (r - 1) : ℕ) : ℤ),
        ((D_Z * S_Z).sum fun j c => c * eZ.symm (rZ_ring (cSeq (i - (j : ℤ))))) = 0 := by
      intro i hi
      rw [hconvZ_eq i, if_pos (by omega)]
      exact hRHS_deg i.toNat (by omega)
    have hbZ_bdd : ∃ N : ℤ, ∀ i > N, eZ.symm (rZ_ring (cSeq i)) = 0 :=
      hcBdd.imp fun N hN i hi => by rw [hN i hi, map_zero, map_zero]
    have hZ_gt : ∀ i > ((j₀ + (k - 1) + (r - 1) : ℕ) : ℤ) - ((r * k + j₀ : ℕ) : ℤ),
        eZ.symm (rZ_ring (cSeq i)) = 0 :=
      hConv_cancel (D_Z * S_Z) (r * k + j₀) hDZS_top.1 hDZS_top.2
        (fun j => eZ.symm (rZ_ring (cSeq j))) hbZ_bdd
        ((j₀ + (k - 1) + (r - 1) : ℕ) : ℤ) hconvZ_zero
    have hineq : ((j₀ + (k - 1) + (r - 1) : ℕ) : ℤ) - ((r * k + j₀ : ℕ) : ℤ) ≤ -1 := by
      have hprod : k + r ≤ r * k + 1 := by
        obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [hr', hk', Nat.succ_eq_add_one, Nat.succ_eq_add_one]
        have : r' * k' ≥ 0 := Nat.zero_le _
        have hexp : (r' + 1) * (k' + 1) = r' * k' + r' + k' + 1 := by ring
        omega
      omega
    intro z'
    have h0 := hZ_gt (z' : ℤ) (by omega)
    exact eZ.symm.injective (h0.trans (map_zero _).symm)
  exact ⟨hcSeq_X0, hcSeq_Z0⟩

open scoped Classical in
/-- Step C6: if a localized Borel loop class `g_k` with bounded-above `z`-expansion `cSeq` has
`RegularFixedDivisorKirwanValue κ` on the strict transform `Bl_Z(X)` at the exceptional divisor
class, then `κ.coeff z = masterKirwanMapTotal (cSeq z)` for every `z : ℕ`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.0.HodgeAtoms.iritaniColumns_shift_xt_kirwan"]
theorem iritaniColumns_shift_xt_kirwan
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
    letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
    let F := ComplexPoint W[X.over,I]
    let Ft := ComplexPoint Bl[X.over,I]
    let HT := OrdinaryCohomologyRing Ft ℂ
    let D_hom : Submonoid (MvPolynomial Bool ℂ) :=
      Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
    ∀ (g_k : LocalizedBorelLoopCohomology F ℂ) (sK : D_hom)
      (pK : BorelLoopCohomologyRing F ℂ) (cSeq : ℤ → BorelCohomologyRing F ℂ),
      (∃ N : ℤ, ∀ i > N, cSeq i = 0) →
      g_k = Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] pK →
      (∀ i : ℤ,
        ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ) sK.val).sum
          fun j c => c * cSeq (i - (j : ℤ))) = if 0 ≤ i then pK.coeff i.toNat else 0) →
      ∀ (exceptional : Subalgebra.center ℂ (LaurentPolynomial HT)),
        exceptional.val = LaurentPolynomial.C (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) →
        ∀ (κ : LaurentPolynomial HT),
          RegularFixedDivisorKirwanValue Ft exceptional (masterBorelRestrictionHom X.over I g g_k).2.2 κ →
          ∀ z : ℕ, κ.coeff (z : ℤ) = masterKirwanMapTotal X.over I g h (cSeq (z : ℤ)) := by
  classical
  dsimp only
  let : ModObj (Torus).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  have : ConnectedSpace X.over.left := inferInstance
  have : Smooth X.over.hom := X.smooth
  have : IsProjective X.over.hom := X.projective
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  let : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul (ComplexPoint Bl[X.over,I])
  intro g_k sK pK cSeq hcBdd hgk_pres hgk_conv exceptional hexp_val κ hReg_gk z
  let F := ComplexPoint W[X.over,I]
  let Ft := ComplexPoint Bl[X.over,I]
  let HT := OrdinaryCohomologyRing Ft ℂ
  let ρ := masterBorelRestriction (R := ℂ) X.over I g
  let rXt_ring : BorelCohomologyRing F ℂ →+* BorelCohomologyRing Ft ℂ :=
    (RingHom.snd _ _).comp ((RingHom.snd _ _).comp ρ.toRingHom)
  let mvToPolyPolyC : MvPolynomial Bool ℂ →+* Polynomial (Polynomial ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun b : Bool => if b then Polynomial.C Polynomial.X else Polynomial.X)
  let mvToPolyPoly (R : Type) [Ring R] [Algebra ℂ R] :
      MvPolynomial Bool ℂ →+* Polynomial (Polynomial R) :=
    (Polynomial.mapRingHom (Polynomial.mapRingHom (algebraMap ℂ R))).comp mvToPolyPolyC
  obtain ⟨_, _, hConv_mul, hConv_poly, hConv_map, hConv_cancel, hMv_reg⟩ := iritaniColumns_polyConv_props
  obtain ⟨hInjXt, hMapXt⟩ := iritaniColumns_one_tensor_injective Ft (fun _ _ => rfl)
  have hsK_nz : sK.val ≠ 0 :=
    Submonoid.closure_induction (fun p hp => hp.1) one_ne_zero (fun a b _ _ ha hb => mul_ne_zero ha hb) sK.property
  obtain ⟨hD, eXt, heXtX, heXtC, hevalXt⟩ := masterBorelKirwanEvaluation X.over I r hr codimension g h
  let eXt_loop : BorelLoopCohomologyRing Ft ℂ ≃+* Polynomial (Polynomial HT) :=
    { toFun := Polynomial.map eXt.symm.toRingHom
      invFun := Polynomial.map eXt.toRingHom
      left_inv := fun p => by
        rw [Polynomial.map_map]
        have h1 : eXt.toRingHom.comp eXt.symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eXt.apply_symm_apply x
        rw [h1]
        apply Polynomial.ext; intro n; rw [Polynomial.coeff_map, RingHom.id_apply]
      right_inv := fun p => by
        rw [Polynomial.map_map]
        have h1 : eXt.symm.toRingHom.comp eXt.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eXt.symm_apply_apply x
        rw [h1]
        apply Polynomial.ext; intro n; rw [Polynomial.coeff_map, RingHom.id_apply]
      map_mul' := fun _ _ => Polynomial.map_mul _
      map_add' := fun _ _ => Polynomial.map_add _ }
  have heXt_loop_apply : ∀ p : BorelLoopCohomologyRing Ft ℂ, eXt_loop p = p.map eXt.symm.toRingHom := fun _ => rfl
  have heXt_loop_symm_apply : ∀ Q : Polynomial (Polynomial HT), eXt_loop.symm Q = Q.map eXt.toRingHom := fun _ => rfl
  obtain ⟨sPoly, pPoly, _, hDenUnit, hEqLoc, hEqEval⟩ := hReg_gk
  let denPoly : Polynomial (LaurentPolynomial HT) :=
    sPoly.map (Subalgebra.center ℂ (LaurentPolynomial HT)).val.toRingHom
  let negSet : Finset ℤ :=
    (denPoly.support.biUnion fun j => (denPoly.coeff j).coeff.support) ∪
    (pPoly.support.biUnion fun j => (pPoly.coeff j).coeff.support)
  let K : ℕ := negSet.sup fun n => (-n).toNat
  have hK_den : ∀ j ∈ denPoly.support, ∀ n ∈ (denPoly.coeff j).coeff.support, 0 ≤ n + (K : ℤ) := by
    intro j hj n hn
    have hmem : n ∈ negSet := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, hj, hn⟩)
    have hle : (-n).toNat ≤ K := Finset.le_sup (f := fun m : ℤ => (-m).toNat) hmem
    omega
  have hK_p : ∀ j ∈ pPoly.support, ∀ n ∈ (pPoly.coeff j).coeff.support, 0 ≤ n + (K : ℤ) := by
    intro j hj n hn
    have hmem : n ∈ negSet := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hn⟩)
    have hle : (-n).toNat ≤ K := Finset.le_sup (f := fun m : ℤ => (-m).toNat) hmem
    omega
  let liftLP (P_in : Polynomial (LaurentPolynomial HT)) : Polynomial (Polynomial HT) :=
    ∑ j ∈ P_in.support, ∑ n ∈ (P_in.coeff j).coeff.support,
      Polynomial.monomial (n + (K : ℤ)).toNat (Polynomial.monomial j ((P_in.coeff j).coeff n))
  let liftXt (Q : Polynomial (Polynomial HT)) : LocalizedBorelLoopCohomology Ft ℂ :=
    (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (eXt_loop.symm Q)
  have hliftXt_mul : ∀ Q₁ Q₂, liftXt (Q₁ * Q₂) = liftXt Q₁ * liftXt Q₂ := fun Q₁ Q₂ => by
    dsimp only [liftXt]; rw [map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hliftXt_add : ∀ Q₁ Q₂, liftXt (Q₁ + Q₂) = liftXt Q₁ + liftXt Q₂ := fun Q₁ Q₂ => by
    dsimp only [liftXt]; rw [map_add, TensorProduct.tmul_add]
  have hliftXt_sum : ∀ {α : Type} (s : Finset α) (fn : α → Polynomial (Polynomial HT)),
      liftXt (∑ x ∈ s, fn x) = ∑ x ∈ s, liftXt (fn x) := fun s fn =>
    Finset.induction_on s (by simp [liftXt]) (fun x s hx ih => by rw [Finset.sum_insert hx, Finset.sum_insert hx, hliftXt_add, ih])
  have hLP_sum_decomp : ∀ f : LaurentPolynomial HT,
      f = ∑ n ∈ f.coeff.support, LaurentPolynomial.C (f.coeff n) * LaurentPolynomial.T n := by
    intro f
    apply LaurentPolynomial.ext; intro m
    simp_rw [← LaurentPolynomial.single_eq_C_mul_T]
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    by_cases hm : m ∈ f.coeff.support
    · rw [Finset.sum_eq_single m]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro n _ hnm; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hnm)]
      · intro hnot; exact (hnot hm).elim
    · rw [Finsupp.notMem_support_iff.mp hm]
      exact (Finset.sum_eq_zero fun n hn => by
        have hne : m ≠ n := fun h => hm (h ▸ hn)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]).symm
  have hev2_LP_sum : ∀ {α : Type} (s : Finset α) (fn : α → Polynomial (LaurentPolynomial HT)),
      (∑ x ∈ s, fn x).eval₂ (fixedDivisorBorelLaurentEvaluation Ft) (localizedLambda Ft) =
        ∑ x ∈ s, (fn x).eval₂ (fixedDivisorBorelLaurentEvaluation Ft) (localizedLambda Ft) := by
    intro α s fn
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval₂_add, ih]
  have hliftLP_loc : ∀ (P_in : Polynomial (LaurentPolynomial HT)),
      (∀ j ∈ P_in.support, ∀ n ∈ (P_in.coeff j).coeff.support, 0 ≤ n + (K : ℤ)) →
      liftXt (liftLP P_in) =
        (localizedZ Ft) ^ K * P_in.eval₂ (fixedDivisorBorelLaurentEvaluation Ft) (localizedLambda Ft) := by
    intro P_in hP_K
    dsimp only [liftLP]
    rw [hliftXt_sum]
    conv_rhs => rw [Polynomial.as_sum_support P_in, hev2_LP_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hliftXt_sum, Polynomial.eval₂_monomial]
    conv_rhs => rw [hLP_sum_decomp (P_in.coeff j), map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnn : 0 ≤ n + (K : ℤ) := hP_K j hj n hn
    let a : HT := (P_in.coeff j).coeff n
    have hlam_tmul : localizedLambda Ft =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (borelLambda Ft ℂ) := by
      rw [localizedLambda_def Ft, Algebra.TensorProduct.algebraMap_apply,
        ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
        ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      let lam : Subring.center (BorelCohomologyRing Ft ℂ) :=
        ⟨borelLambda Ft ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm Ft ℂ x).symm⟩
      exact congrArg ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] ·)
        (borelLoopParamCenterHom_X_true Ft lam)
    have hz_tmul : localizedZ Ft =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.X := by
      rw [localizedZ_def Ft, Algebra.TensorProduct.algebraMap_apply,
        ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
        ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      let lam : Subring.center (BorelCohomologyRing Ft ℂ) :=
        ⟨borelLambda Ft ℂ, Subring.mem_center_iff.mpr fun x => (borelLambda_comm Ft ℂ x).symm⟩
      exact congrArg ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] ·)
        (borelLoopParamCenterHom_X_false Ft lam)
    have hpow_z : ∀ m : ℕ, (localizedZ Ft) ^ m =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (Polynomial.X ^ m) := by
      intro m
      induction m with
      | zero => simp [Algebra.TensorProduct.one_def]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, hz_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hpow_lam : ∀ m : ℕ, (localizedLambda Ft) ^ m =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (borelLambda Ft ℂ ^ m) := by
      intro m
      induction m with
      | zero => simp [Algebra.TensorProduct.one_def]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, hlam_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Polynomial.C_mul]
    have hLHS : liftXt (Polynomial.monomial (n + (K : ℤ)).toNat (Polynomial.monomial j a)) =
        (localizedZ Ft) ^ (n + (K : ℤ)).toNat * (embedOrdinaryToLocalized Ft a * (localizedLambda Ft) ^ j) := by
      dsimp only [liftXt]
      rw [heXt_loop_symm_apply, Polynomial.map_monomial, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
        map_mul, map_pow, heXtC, heXtX, hpow_z, hpow_lam,
        embedOrdinaryToLocalized_spec.1 Ft a, (trivialActionLocalizedHom_spec Ft (fun _ _ => rfl)).1,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
        ← Polynomial.C_mul, Polynomial.X_pow_mul]
    rw [hLHS, map_mul, (fixedDivisorBorelLaurentEvaluation_spec Ft).1 a]
    have hz_T : (localizedZ Ft) ^ K * (fixedDivisorBorelLaurentEvaluation Ft (LaurentPolynomial.T n)) =
        (localizedZ Ft) ^ (n + (K : ℤ)).toNat := by
      have hnat := (fixedDivisorBorelLaurentEvaluation_spec Ft).2.2
      rw [← localizedZ_def Ft] at hnat
      rw [← hnat K, ← hnat (n + (K : ℤ)).toNat, ← map_mul, ← LaurentPolynomial.T_add]
      congr 2; omega
    have hcomm_z : Commute (fixedDivisorBorelLaurentEvaluation Ft (LaurentPolynomial.T n))
        (embedOrdinaryToLocalized Ft a) := by
      rw [(fixedDivisorBorelLaurentEvaluation_spec Ft).2.1 n]
      exact Algebra.commutes _ _
    calc (localizedZ Ft) ^ (n + (K : ℤ)).toNat * (embedOrdinaryToLocalized Ft a * (localizedLambda Ft) ^ j)
        = ((localizedZ Ft) ^ K * fixedDivisorBorelLaurentEvaluation Ft (LaurentPolynomial.T n)) *
            (embedOrdinaryToLocalized Ft a * (localizedLambda Ft) ^ j) := by rw [hz_T]
      _ = (localizedZ Ft) ^ K *
            ((fixedDivisorBorelLaurentEvaluation Ft (LaurentPolynomial.T n) * embedOrdinaryToLocalized Ft a) *
              (localizedLambda Ft) ^ j) := by simp [mul_assoc]
      _ = (localizedZ Ft) ^ K *
            ((embedOrdinaryToLocalized Ft a * fixedDivisorBorelLaurentEvaluation Ft (LaurentPolynomial.T n)) *
              (localizedLambda Ft) ^ j) := by rw [hcomm_z.eq]
  let evD : Polynomial HT →+* HT :=
    Polynomial.eval₂RingHom' (RingHom.id HT) (DirectSum.of _ 2 (masterExceptionalDivisorClass X.over I g)) hD
  have hliftLP_eval : ∀ (P_in : Polynomial (LaurentPolynomial HT)),
      (∀ j ∈ P_in.support, ∀ n ∈ (P_in.coeff j).coeff.support, 0 ≤ n + (K : ℤ)) →
      ∀ i : ℤ, (LaurentPolynomial.T (K : ℤ) * P_in.eval exceptional.val).coeff i =
        if 0 ≤ i then evD ((liftLP P_in).coeff i.toNat) else 0 := by
    intro P_in hP_K i
    have hcs : ∀ {α : Type} (s : Finset α) (fn : α → Polynomial (Polynomial HT)) (m : ℕ),
        (∑ x ∈ s, fn x).coeff m = ∑ x ∈ s, (fn x).coeff m := by
      intro α s fn m
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih => simp [Finset.sum_insert hx, ih]
    have hev_LP_sum : ∀ {α : Type} (s : Finset α) (fn : α → Polynomial (LaurentPolynomial HT)),
        (∑ x ∈ s, fn x).eval exceptional.val = ∑ x ∈ s, (fn x).eval exceptional.val := by
      intro α s fn
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]
    dsimp only [liftLP]
    conv_lhs => rw [Polynomial.as_sum_support P_in, hev_LP_sum, Finset.mul_sum]
    have hLsum : ∀ {α : Type} (s : Finset α) (fn : α → LaurentPolynomial HT) (m : ℤ),
        (∑ x ∈ s, fn x).coeff m = ∑ x ∈ s, (fn x).coeff m := fun s fn m => by
      rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    rw [hLsum]
    by_cases hi : 0 ≤ i
    · rw [if_pos hi, hcs, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hcs, map_sum, Polynomial.eval_monomial, hexp_val]
      conv_lhs => rw [hLP_sum_decomp (P_in.coeff j), Finset.sum_mul, Finset.mul_sum, hLsum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnn : 0 ≤ n + (K : ℤ) := hP_K j hj n hn
      rw [Polynomial.coeff_monomial]
      have hCpow : (LaurentPolynomial.C (DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
            (masterExceptionalDivisorClass X.over I g))) ^ j =
          LaurentPolynomial.C ((DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
            (masterExceptionalDivisorClass X.over I g)) ^ j) :=
        (map_pow LaurentPolynomial.C (DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
          (masterExceptionalDivisorClass X.over I g)) j).symm
      rw [hCpow, ← LaurentPolynomial.single_eq_C_mul_T,
        ← mul_one (LaurentPolynomial.C ((DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
          (masterExceptionalDivisorClass X.over I g)) ^ j)),
        ← LaurentPolynomial.T_zero, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.single_mul_single, add_zero]
      change (AddMonoidAlgebra.single (K : ℤ) (1 : HT) *
          AddMonoidAlgebra.single n ((P_in.coeff j).coeff n *
            (DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
              (masterExceptionalDivisorClass X.over I g)) ^ j)).coeff i = _
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases heq : (K : ℤ) + n = i
      · rw [if_pos heq, show (n + (K : ℤ)).toNat = i.toNat by omega, Finsupp.single_eq_same]
        simp [evD, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_monomial]
      · rw [if_neg heq, Finsupp.single_eq_of_ne (by omega : i.toNat ≠ (n + (K : ℤ)).toNat), map_zero]
    · rw [if_neg hi]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.eval_monomial, hexp_val]
      rw [hLP_sum_decomp (P_in.coeff j), Finset.sum_mul, Finset.mul_sum, hLsum]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnn : 0 ≤ n + (K : ℤ) := hP_K j hj n hn
      have hCpow : (LaurentPolynomial.C (DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
            (masterExceptionalDivisorClass X.over I g))) ^ j =
          LaurentPolynomial.C ((DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
            (masterExceptionalDivisorClass X.over I g)) ^ j) :=
        (map_pow LaurentPolynomial.C (DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
          (masterExceptionalDivisorClass X.over I g)) j).symm
      rw [hCpow, ← LaurentPolynomial.single_eq_C_mul_T,
        ← mul_one (LaurentPolynomial.C ((DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
          (masterExceptionalDivisorClass X.over I g)) ^ j)),
        ← LaurentPolynomial.T_zero, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.single_mul_single, add_zero]
      change (AddMonoidAlgebra.single (K : ℤ) (1 : HT) *
          AddMonoidAlgebra.single n ((P_in.coeff j).coeff n *
            (DirectSum.of (fun n => (Hℂ (TopCat.of Ft) n : Type)) 2
              (masterExceptionalDivisorClass X.over I g)) ^ j)).coeff i = 0
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg (by omega)]
  let S_Xt : Polynomial (Polynomial HT) := mvToPolyPoly HT sK.val
  have hSXt_lift : liftXt S_Xt = algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Ft ℂ) sK.val := by
    dsimp only [liftXt, S_Xt]
    rw [← hMapXt eXt heXtX heXtC sK.val]
    rw [← heXt_loop_apply, eXt_loop.symm_apply_apply, Algebra.TensorProduct.algebraMap_apply,
      ← mul_one (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) _),
      ← Algebra.smul_def, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have hpolyXt_eq : liftLP denPoly * eXt_loop (pK.map rXt_ring) = S_Xt * liftLP pPoly := by
    apply eXt_loop.symm.injective
    apply sub_eq_zero.mp
    apply hInjXt
    rw [TensorProduct.tmul_sub, sub_eq_zero]
    change liftXt (liftLP denPoly * eXt_loop (pK.map rXt_ring)) = liftXt (S_Xt * liftLP pPoly)
    rw [hliftXt_mul, hliftXt_mul, hliftLP_loc denPoly hK_den, hliftLP_loc pPoly hK_p, hSXt_lift]
    have h1 : (masterBorelRestrictionHom X.over I g g_k).2.2 =
        Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] (pK.map rXt_ring) := by
      rw [hgk_pres, masterBorelRestrictionHom_apply]
      dsimp only
      have hpb := congrFun (localizedBorelPullback_eq_lTensor (R := ℂ) (Point.continuousMap g.special)
        (masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
          (iF := g.special) (by simp))) (Localization.mk 1 sK ⊗ₜ[MvPolynomial Bool ℂ] pK)
      refine hpb.trans ?_
      rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]
      congr 1
      refine (borelLoopPullback_apply (R := ℂ) (Point.continuousMap g.special)
        (masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
          (iF := g.special) (by simp)) pK).trans ?_
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_map, Polynomial.coeff_map]
      exact (congrArg (fun x => x.2.2) (masterBorelRestriction_apply (R := ℂ) X.over I g (pK.coeff n))).symm
    have hmul_sK : algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Ft ℂ) sK.val *
        (masterBorelRestrictionHom X.over I g g_k).2.2 = liftXt (eXt_loop (pK.map rXt_ring)) := by
      rw [h1, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have hs1 : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) sK.val *
          Localization.mk 1 sK = 1 := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul, Localization.mk_self]
      rw [hs1]
      dsimp only [liftXt]
      rw [eXt_loop.symm_apply_apply]
    rw [← hmul_sK]
    have hcomm_sK : Commute (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Ft ℂ) sK.val)
        ((localizedZ Ft) ^ K * denPoly.eval₂ (fixedDivisorBorelLaurentEvaluation Ft) (localizedLambda Ft)) :=
      Algebra.commutes _ _
    calc ((localizedZ Ft) ^ K * denPoly.eval₂ (fixedDivisorBorelLaurentEvaluation Ft) (localizedLambda Ft)) *
          (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Ft ℂ) sK.val *
            (masterBorelRestrictionHom X.over I g g_k).2.2)
        = algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Ft ℂ) sK.val *
          ((localizedZ Ft) ^ K * (denPoly.eval₂ (fixedDivisorBorelLaurentEvaluation Ft) (localizedLambda Ft) *
            (masterBorelRestrictionHom X.over I g g_k).2.2)) := by
          rw [← mul_assoc, ← hcomm_sK.eq, mul_assoc, mul_assoc]
      _ = _ := by rw [hEqLoc]
  let W_seq (i : ℤ) : Polynomial HT :=
    ((liftLP denPoly).sum fun j c => c * eXt.symm (rXt_ring (cSeq (i - (j : ℤ))))) -
      (if 0 ≤ i then (liftLP pPoly).coeff i.toNat else 0)
  have hW_bdd : ∃ N : ℤ, ∀ i > N, W_seq i = 0 := by
    obtain ⟨Nc, hNc⟩ := hcBdd
    refine ⟨max (Nc + ((liftLP denPoly).natDegree : ℤ)) ((liftLP pPoly).natDegree : ℤ), fun i hi => ?_⟩
    dsimp only [W_seq]
    have h1 : ((liftLP denPoly).sum fun j c => c * eXt.symm (rXt_ring (cSeq (i - (j : ℤ))))) = 0 := by
      dsimp only [Polynomial.sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ (liftLP denPoly).natDegree := Polynomial.le_natDegree_of_mem_supp j hj
      have hgt : i - (j : ℤ) > Nc := by omega
      rw [hNc (i - (j : ℤ)) hgt, map_zero, map_zero, mul_zero]
    have h2 : (if 0 ≤ i then (liftLP pPoly).coeff i.toNat else 0) = 0 := by
      split_ifs with h0i
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
    rw [h1, h2, sub_self]
  have hW_conv0 : ∀ i : ℤ, (S_Xt.sum fun j c => c * W_seq (i - (j : ℤ))) = 0 := by
    intro i
    have hsub_conv : (S_Xt.sum fun j c => c * W_seq (i - (j : ℤ))) =
        (S_Xt.sum fun j c => c * ((liftLP denPoly).sum fun m d => d * eXt.symm (rXt_ring (cSeq (i - (j : ℤ) - (m : ℤ)))))) -
        (S_Xt.sum fun j c => c * (if 0 ≤ i - (j : ℤ) then (liftLP pPoly).coeff (i - (j : ℤ)).toNat else 0)) := by
      dsimp only [W_seq, Polynomial.sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => mul_sub _ _ _
    rw [hsub_conv, ← hConv_mul S_Xt (liftLP denPoly) (fun j => eXt.symm (rXt_ring (cSeq j))) i,
      hConv_poly S_Xt (liftLP pPoly) i]
    have hcomm_S : S_Xt * liftLP denPoly = liftLP denPoly * S_Xt := by
      apply Polynomial.ext; intro n
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega))
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp; omega), rfl⟩)
        (fun p _ => ?_)
      change ((mvToPolyPolyC sK.val).map (Polynomial.mapRingHom (algebraMap ℂ HT))).coeff p.1 * (liftLP denPoly).coeff p.2 =
        (liftLP denPoly).coeff p.2 * ((mvToPolyPolyC sK.val).map (Polynomial.mapRingHom (algebraMap ℂ HT))).coeff p.1
      rw [Polynomial.coeff_map]
      change ((mvToPolyPolyC sK.val).coeff p.1).map (algebraMap ℂ HT) * (liftLP denPoly).coeff p.2 =
        (liftLP denPoly).coeff p.2 * ((mvToPolyPolyC sK.val).coeff p.1).map (algebraMap ℂ HT)
      apply Polynomial.ext; intro m
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_bij (fun q' _ => (q'.2, q'.1))
        (fun q' hq' => Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'; omega))
        (fun q₁ _ q₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun q' hq' => ⟨(q'.2, q'.1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'; omega), rfl⟩)
        (fun q' _ => ?_)
      rw [Polynomial.coeff_map]
      exact Algebra.commutes _ _
    rw [hcomm_S, hConv_mul (liftLP denPoly) S_Xt (fun j => eXt.symm (rXt_ring (cSeq j))) i]
    have hSXt_conv : ∀ m : ℤ,
        (S_Xt.sum fun j c => c * eXt.symm (rXt_ring (cSeq (m - (j : ℤ))))) =
        if 0 ≤ m then (eXt_loop (pK.map rXt_ring)).coeff m.toNat else 0 := by
      intro m
      have hm := congrArg (fun x => eXt.symm (rXt_ring x)) (hgk_conv m)
      dsimp only [S_Xt]
      rw [← hMapXt eXt heXtX heXtC sK.val]
      have hpull_alg : ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val).map rXt_ring =
          algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Ft ℂ) sK.val := by
        have h := (borelLoopPullback (R := ℂ) (Point.continuousMap g.special)
          (masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
            (iF := g.special) (by simp))).commutes sK.val
        have hbl := borelLoopPullback_apply (R := ℂ) (Point.continuousMap g.special)
          (masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
            (iF := g.special) (by simp))
          ((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val)
        refine (Polynomial.ext fun n => ?_).trans (hbl.symm.trans h)
        rw [Polynomial.coeff_map, Polynomial.coeff_map]
        exact congrArg (fun x => x.2.2) (masterBorelRestriction_apply (R := ℂ) X.over I g _)
      have heq_m : (((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Ft ℂ) sK.val).map eXt.symm.toRingHom).sum
            fun j c => c * eXt.symm (rXt_ring (cSeq (m - (j : ℤ))))) =
          eXt.symm (rXt_ring (((algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ)) sK.val).sum
            fun j c => c * cSeq (m - (j : ℤ)))) := by
        change _ = eXt.symm.toRingHom (rXt_ring _)
        rw [hConv_map rXt_ring _ cSeq m, hpull_alg,
          hConv_map eXt.symm.toRingHom _ (fun j => rXt_ring (cSeq j)) m]
        rfl
      rw [heq_m, hm]
      split_ifs with h0m
      · rw [heXt_loop_apply, Polynomial.coeff_map, Polynomial.coeff_map]; rfl
      · rw [map_zero, map_zero]
    have hsum_rew : ((liftLP denPoly).sum fun j c => c * (S_Xt.sum fun m d => d * eXt.symm (rXt_ring (cSeq (i - (j : ℤ) - (m : ℤ)))))) =
        ((liftLP denPoly).sum fun j c => c * (if 0 ≤ i - (j : ℤ) then (eXt_loop (pK.map rXt_ring)).coeff (i - (j : ℤ)).toNat else 0)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [hSXt_conv (i - (j : ℤ))]
    rw [hsum_rew, hConv_poly, hpolyXt_eq, sub_self]
  obtain ⟨hSXt_deg, hSXt_reg⟩ := hMv_reg HT sK.val hsK_nz
  have hSXt_reg' : ∀ x : Polynomial HT, S_Xt.coeff (mvToPolyPolyC sK.val).natDegree * x = 0 → x = 0 :=
    fun x hx => hSXt_reg 1 one_ne_zero x (by rw [map_one, Polynomial.C_1, one_mul]; exact hx)
  have hW_zero : ∀ i : ℤ, W_seq i = 0 := fun i =>
    hConv_cancel S_Xt (mvToPolyPolyC sK.val).natDegree hSXt_deg hSXt_reg' W_seq hW_bdd
      (i + ((mvToPolyPolyC sK.val).natDegree : ℤ) - 1) (fun m _ => hW_conv0 m) i (by omega)
  let uDen : LaurentPolynomial HT := LaurentPolynomial.T (K : ℤ) * denPoly.eval exceptional.val
  let diff (i : ℤ) : HT := masterKirwanMapTotal X.over I g h (cSeq i) - κ.coeff i
  have hdiff_conv : ∀ i : ℤ, ∑ m ∈ uDen.coeff.support, uDen.coeff m * diff (i - m) = 0 := by
    intro i
    have hW_ev := congrArg evD (sub_eq_zero.mp (hW_zero i))
    rw [hConv_map evD (liftLP denPoly) (fun j => eXt.symm (rXt_ring (cSeq j))) i] at hW_ev
    have hev_c : ∀ j, evD (eXt.symm (rXt_ring (cSeq j))) = masterKirwanMapTotal X.over I g h (cSeq j) :=
      fun j => (hevalXt (cSeq j)).symm
    have hLHS_conv : (((liftLP denPoly).map evD).sum fun j c => c * evD (eXt.symm (rXt_ring (cSeq (i - (j : ℤ)))))) =
        ∑ m ∈ uDen.coeff.support, uDen.coeff m * masterKirwanMapTotal X.over I g h (cSeq (i - m)) := by
      simp_rw [hev_c]
      dsimp only [Polynomial.sum]
      refine Finset.sum_bij_ne_zero (fun j _ _ => (j : ℤ)) ?_ ?_ ?_ ?_
      · intro j hj _
        rw [Finsupp.mem_support_iff]
        have hne := Polynomial.mem_support_iff.mp hj
        rw [Polynomial.coeff_map] at hne
        have heq := hliftLP_eval denPoly hK_den (j : ℤ)
        simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at heq
        exact heq.symm ▸ hne
      · intro j₁ _ _ j₂ _ _ h; exact Int.ofNat.inj h
      · intro m hm hnz
        have hm0 : 0 ≤ m := by
          by_contra hlt
          have h0 := hliftLP_eval denPoly hK_den m
          rw [if_neg hlt] at h0
          exact hnz (by rw [h0, zero_mul])
        refine ⟨m.toNat, ?_, ?_, Int.toNat_of_nonneg hm0⟩
        · rw [Polynomial.mem_support_iff, Polynomial.coeff_map]
          have h0 := hliftLP_eval denPoly hK_den m
          rw [if_pos hm0] at h0
          rw [← h0]
          exact Finsupp.mem_support_iff.mp hm
        · intro h0; apply hnz
          have heq := hliftLP_eval denPoly hK_den m
          rw [if_pos hm0] at heq
          rw [Polynomial.coeff_map, ← heq, Int.toNat_of_nonneg hm0] at h0
          exact h0
      · intro j _ _
        have heq := hliftLP_eval denPoly hK_den (j : ℤ)
        simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast] at heq
        rw [Polynomial.coeff_map, ← heq]
    have hMul_coeff : (uDen * κ).coeff i =
        ∑ m ∈ uDen.coeff.support, uDen.coeff m * κ.coeff (i - m) := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finsupp.sum]
      by_cases hmem : i - m ∈ κ.coeff.support
      · rw [Finset.sum_eq_single (i - m)]
        · simp
        · intro n _ hnm; rw [if_neg (by omega)]
        · intro hnot; exact (hnot hmem).elim
      · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hne : n ≠ i - m := fun h => hmem (h ▸ hn)
        rw [if_neg (by omega)]
    rw [hLHS_conv] at hW_ev
    have hW_ev' : ∑ m ∈ uDen.coeff.support, uDen.coeff m * masterKirwanMapTotal X.over I g h (cSeq (i - m)) =
        ∑ m ∈ uDen.coeff.support, uDen.coeff m * κ.coeff (i - m) := by
      rw [← hMul_coeff]
      have hEqEval_i : (LaurentPolynomial.T (K : ℤ) * pPoly.eval exceptional.val).coeff i = (uDen * κ).coeff i := by
        rw [← hEqEval, mul_assoc]
      rw [← hEqEval_i, hliftLP_eval pPoly hK_p i]
      exact hW_ev.trans (by split_ifs <;> simp)
    dsimp only [diff]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hW_ev', sub_self]
  let invU : LaurentPolynomial HT := ((hDenUnit.unit⁻¹ : (LaurentPolynomial HT)ˣ) : LaurentPolynomial HT) * LaurentPolynomial.T (-(K : ℤ))
  have hinvU_mul : invU * uDen = 1 := by
    dsimp only [invU, uDen]
    rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T (-(K : ℤ))), ← LaurentPolynomial.T_add,
      neg_add_cancel, LaurentPolynomial.T_zero, one_mul, hDenUnit.val_inv_mul]
  have hdiff_z : diff (z : ℤ) = 0 := by
    have h0 : ∑ a ∈ invU.coeff.support, invU.coeff a *
        (∑ m ∈ uDen.coeff.support, uDen.coeff m * diff ((z : ℤ) - a - m)) = 0 :=
      Finset.sum_eq_zero fun a _ => by rw [hdiff_conv ((z : ℤ) - a), mul_zero]
    have hgroup : ∑ a ∈ invU.coeff.support, invU.coeff a *
        (∑ m ∈ uDen.coeff.support, uDen.coeff m * diff ((z : ℤ) - a - m)) =
        ∑ s ∈ (invU.coeff.support ×ˢ uDen.coeff.support).image (fun p => p.1 + p.2),
          (invU * uDen).coeff s * diff ((z : ℤ) - s) := by
      have hpair : ∑ a ∈ invU.coeff.support, invU.coeff a *
          (∑ m ∈ uDen.coeff.support, uDen.coeff m * diff ((z : ℤ) - a - m)) =
          ∑ p ∈ invU.coeff.support ×ˢ uDen.coeff.support, (invU.coeff p.1 * uDen.coeff p.2) * diff ((z : ℤ) - (p.1 + p.2)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_assoc, sub_sub]
      rw [hpair, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ => p.1 + p.2)
        (fun p hp => Finset.mem_image_of_mem _ hp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), ← Finset.sum_mul]
      congr 1
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finsupp.sum]
    rw [hgroup, hinvU_mul] at h0
    have h1coeff : ∀ s : ℤ, (1 : LaurentPolynomial HT).coeff s = if s = 0 then 1 else 0 := fun s => by
      rw [← LaurentPolynomial.single_zero_one_eq_one, AddMonoidAlgebra.coeff_single]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [Finsupp.single_eq_of_ne hs, if_neg hs]
    rw [Finset.sum_eq_single (0 : ℤ)] at h0
    · simpa [h1coeff 0] using h0
    · intro s _ hs0
      rw [h1coeff s, if_neg hs0, zero_mul]
    · intro hnot
      have hc0 : (invU * uDen).coeff 0 = 0 := by
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [if_neg]
        intro hsum
        exact hnot (Finset.mem_image.mpr ⟨(a, m), Finset.mem_product.mpr ⟨ha, hm⟩, hsum⟩)
      rw [hinvU_mul, h1coeff 0, if_pos rfl] at hc0
      have hsub : Subsingleton HT := subsingleton_of_zero_eq_one hc0.symm
      exact Subsingleton.elim _ _
  exact (sub_eq_zero.mp hdiff_z).symm

end HodgeAtoms

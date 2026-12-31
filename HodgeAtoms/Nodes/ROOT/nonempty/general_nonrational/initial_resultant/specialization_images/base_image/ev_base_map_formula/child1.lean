module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.divisor_character.formal_exp.novikov_exp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap

public section

open scoped MvPowerSeries.WithPiTopology

namespace HodgeAtoms

variable {M U J V : Type} [AddCommMonoid M] [Fintype U] [Fintype J] {energy : M →+ ℝ}

local notation "K" => LaurentSeries ℂ
local notation "B" => TauCeti.NovikovSeries K M energy
local notation "S" => MvPowerSeries V B

/-- The parameter constant term of the actual base pullback on a single polynomial
Novikov monomial. The bulk and divisor coordinates specialize to B-valued series.
The divisor exponential splits into the complex exponential at the origin and
the formal exponential of the remaining positive-energy part. -/
@[blueprint "ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.base_image.ev_base_map_formula.child1"]
theorem evBaseMapFormula_child1
    {curveDegree : M →+ ℤ} {variableWeight : U → ℤ}
    (rings : CoefficientRingsData M U ℂ energy curveDegree variableWeight)
    (positive : ∀ β : M, β ≠ 0 → 0 < energy β)
    {bulk : U → S} {divisor : J → S} {constant : J → ℂ} {pairing : J → M →+ ℂ}
    {ψ : rings.polynomial →+* S}
    (hψ : IsTranslatedEulerCoefficientMap energy energy rings.polynomial
      (AddMonoidHom.id M) (0 : M →+ ℤ) pairing bulk divisor constant ψ)
    (β : M) (p : MvPolynomial U ℂ) :
    let raw : TauCeti.NovikovSeries (MvPowerSeries U ℂ) M energy :=
      TauCeti.NovikovSeries.single β (p : MvPowerSeries U ℂ)
    let f : rings.polynomial := ⟨raw, by
      apply (rings.polynomial_mem_iff _).mpr
      intro γ
      change (TauCeti.NovikovSeries.single β (p : MvPowerSeries U ℂ) :
        TauCeti.NovikovSeries (MvPowerSeries U ℂ) M energy).coeff γ ∈ _
      by_cases h : γ = β
      · subst γ
        rw [TauCeti.NovikovSeries.coeff_single_same]
        exact ⟨p, rfl⟩
      · rw [TauCeti.NovikovSeries.coeff_single_of_ne h]
        exact ⟨0, map_zero _⟩⟩
    let coeffB := (algebraMap (LaurentSeries ℂ) B).comp (algebraMap ℂ (LaurentSeries ℂ))
    let x0 := MvPowerSeries.constantCoeff ∘ bulk
    let d0 := MvPowerSeries.constantCoeff ∘ divisor
    let c := ∑ j : J, constant j * pairing j β
    MvPowerSeries.constantCoeff (ψ f) =
      TauCeti.NovikovSeries.single β (1 : K) * MvPolynomial.eval₂ coeffB x0 p *
        (coeffB (Complex.exp c) *
          NormedSpace.exp ((∑ j : J, d0 j * coeffB (pairing j β)) - coeffB c)) := by
  intro raw f coeffB x0 d0 c
  classical
  let : CharZero K := Algebra.charZero_of_charZero ℂ K
  let r := MvPowerSeries.constantCoeff (σ := V) (R := B)
  let e := MvPowerSeries.C (σ := V) (R := B)
  let z : S := (∑ j : J, divisor j * e (coeffB (pairing j β))) - e (coeffB c)
  have hEval : r (MvPolynomial.eval₂ (e.comp coeffB) bulk p) =
      MvPolynomial.eval₂ coeffB x0 p := by
    refine MvPolynomial.induction_on (motive := fun q =>
      r (MvPolynomial.eval₂ (e.comp coeffB) bulk q) = MvPolynomial.eval₂ coeffB x0 q)
      p ?_ ?_ ?_
    · intro a
      simp only [MvPolynomial.eval₂_C, RingHom.comp_apply]
      exact MvPowerSeries.constantCoeff_C _
    · intro p q hp hq
      simp only [MvPolynomial.eval₂_add, map_add, hp, hq]
    · intro p i hp
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hp,
        x0, r, Function.comp_apply]
  have hExp : r (NormedSpace.exp z) =
      NormedSpace.exp ((∑ j : J, d0 j * coeffB (pairing j β)) - coeffB c) := by
    have hconst : r z = (∑ j : J, d0 j * coeffB (pairing j β)) - coeffB c := by
      simp [z, r, e, d0, Function.comp_def]
    rw [← hconst]
    have hre (b : B) : r (e b) = b := MvPowerSeries.constantCoeff_C b
    have hC : Continuous e := MvPowerSeries.WithPiTopology.continuous_C
    have hr : Continuous r := MvPowerSeries.WithPiTopology.continuous_constantCoeff B
    have hclosed : Topology.IsClosedEmbedding e := by
      refine ⟨Topology.IsEmbedding.of_leftInverse hre hr hC, ?_⟩
      have hrange : Set.range e = {s : S | e (r s) = s} := by
        ext s
        constructor
        · rintro ⟨b, rfl⟩
          exact congrArg e (hre b)
        · intro hs
          exact ⟨r s, hs⟩
      rw [hrange]
      exact isClosed_eq (hC.comp hr) continuous_id
    have hCexp : e (NormedSpace.exp (r z)) = NormedSpace.exp (e (r z)) := by
      have hscalar (a : K) (b : B) : e (a • b) = a • e b := by
        rw [Algebra.smul_def a b, Algebra.smul_def a (e b), MvPowerSeries.algebraMap_apply]
        exact e.map_mul _ _
      simp only [NormedSpace.exp_eq_tsum K]
      rw [hclosed.map_tsum (fun n : ℕ => ((n.factorial : K)⁻¹) • (r z) ^ n)]
      simp only [hscalar, map_pow]
    rw [← hre (NormedSpace.exp (r z)), hCexp]
    have hcoeffB (u : ℂ) :
        coeffB u = TauCeti.NovikovSeries.single 0 (algebraMap ℂ K u) := by
      simp [coeffB]
    have hz : (r z).coeff 0 = 0 := by
      rw [hconst, TauCeti.NovikovSeries.coeff_sub, TauCeti.NovikovSeries.coeff_sum,
        sub_eq_zero]
      simp only [d0, Function.comp_apply, hcoeffB]
      simp only [TauCeti.NovikovSeries.coeff_mul_single_zero,
        TauCeti.NovikovSeries.coeff_single_same]
      change (∑ j : J, (MvPowerSeries.constantCoeff (divisor j)).coeff 0 *
        algebraMap ℂ K (pairing j β)) = algebraMap ℂ K c
      rw [show c = ∑ j : J, constant j * pairing j β from rfl, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hψ.divisorAtOrigin, map_mul]
    have hz' : (r (e (r z))).coeff 0 = 0 := by rw [hre, hz]
    let spec := (novikovFormalExp_spec (σ := V) («K» := K) energy positive).1
    apply TauCeti.NovikovSeries.ext
    intro γ
    obtain ⟨N, hN, hsum⟩ := spec z hz γ 0
    obtain ⟨L, hL, hsum'⟩ := spec (e (r z)) hz' γ 0
    change (MvPowerSeries.coeff 0 (NormedSpace.exp z)).coeff γ =
      (MvPowerSeries.coeff 0 (NormedSpace.exp (e (r z)))).coeff γ
    rw [hsum, hsum']
    have hpowers (k : ℕ) : (MvPowerSeries.coeff 0 (z ^ k)).coeff γ =
        (MvPowerSeries.coeff 0 ((e (r z)) ^ k)).coeff γ := by
      change (r (z ^ k)).coeff γ = (r ((e (r z)) ^ k)).coeff γ
      rw [map_pow, map_pow, hre]
    calc
      _ = ∑ k ∈ Finset.range (max N L),
          (MvPowerSeries.coeff 0 (z ^ k)).coeff γ * ((Nat.factorial k : K)⁻¹) := by
        apply Finset.sum_subset (Finset.range_mono (le_max_left N L))
        intro k _ hk
        rw [hN k (Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)), zero_mul]
      _ = ∑ k ∈ Finset.range (max N L),
          (MvPowerSeries.coeff 0 ((e (r z)) ^ k)).coeff γ * ((Nat.factorial k : K)⁻¹) := by
        simp only [hpowers]
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.range_mono (le_max_right N L))
        intro k _ hk
        rw [hL k (Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)), zero_mul]
  let polys (δ : M) : MvPolynomial U ℂ := if δ = β then p else 0
  have hpolys (δ : M) : (polys δ : MvPowerSeries U ℂ) = f.1.coeff δ := by
    change (polys δ : MvPowerSeries U ℂ) =
      (TauCeti.NovikovSeries.single β (p : MvPowerSeries U ℂ) :
        TauCeti.NovikovSeries (MvPowerSeries U ℂ) M energy).coeff δ
    by_cases h : δ = β
    · subst δ
      simp [polys, TauCeti.NovikovSeries.coeff_single_same]
    · simp [polys, h]
  have himage : ψ f =
      e (TauCeti.NovikovSeries.single β (1 : K)) *
        MvPolynomial.eval₂ (e.comp coeffB) bulk p *
        (e (coeffB (Complex.exp c)) * NormedSpace.exp z) := by
    ext I γ : 2
    have h := (hψ.coefficients f polys hpolys I γ).2
    dsimp only at h
    rw [finsum_eq_single _ β] at h
    · simpa only [polys, ite_eq_left rfl, AddMonoidHom.id_apply,
        AddMonoidHom.zero_apply, HahnSeries.single_zero_one, e, z, c, coeffB] using h
    · intro δ hδ
      simp [polys, hδ]
  change r (ψ f) = _
  have hre (t : B) : r (e t) = t := MvPowerSeries.constantCoeff_C t
  simp only [himage, map_mul, hEval, hExp, hre]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.laurent_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_stretch
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.finite_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.substituted_image

/-!
The value of a continuous substitution at an element without `z`, read as the substituted series.
-/

public section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false
set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Idx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])
local notation "expo[" enum "," ν "]" =>
  ((Prod.fst ν).sum (fun n k => Finsupp.single (enum (Subtype.val n)) k) +
    ∑ n ∈ Prod.snd ν, Finsupp.single (enum (Subtype.val n)) 1)
local notation "sign[" w "," enum "," ν "]" =>
  bulkKoszulSign w (List.map (fun n => enum (Subtype.val n)) (Finset.sort (Prod.snd ν))).get

/-- Let `σ` be a continuous substitution that keeps scalars and curve monomials and sends the bulk
variables to combinations of the elements `v i` with series `u i`. Let `x` have no `z` and
coefficients `c`, let `f` be the restriction of `c` to the slice and `out` the result of putting
`u` into `f`. An element `y` of the finite completion with series `out` is `σ x`. -/
theorem finiteSlice_substitution_value
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (M : Type) [AddCommMonoid M] (degM degMτ : M →+ ℤ) (wt wtτ : M →+ ℝ) (d dτ : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degM wt d)
    (dataτ : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degMτ wtτ dτ)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J] (p : K → ZMod 2)
    (cd : K → ℕ) (hpc : ∀ i, p i = (cd i : ZMod 2))
    (τ : K ↪ Pos) (hτ : StrictMono τ) (hcd : ∀ i, dτ (τ i) = cd i)
    (enum : Pos ≃ J) (w : J → ℤ) (hw : ∀ n, (w (enum n) : ZMod 2) = (d n : ZMod 2))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i)
    (hj : letI := laur.2.1
      letI := laur.2.2.1
      ∃ j : laur.1 →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ),
      ∀ s k (z : ℤ), ((j s).coeff k).coeff z =
        if 0 ≤ z then laur.2.2.2.2.1.2.2 z.toNat k s else 0)
    (stride : ℤ) (hstride : 0 < stride)
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (h1 : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i β n, ((u i).coeff β).coeff n ≠ 0 → (oddDegree p n : ZMod 2) = p i) :
    letI := laur.2.1
    letI := laur.2.2.1
    let hasSeries (f : 𝒮(p,e,LaurentSeries ℂ)) (y : coneBulkCompletedAlgebra dataτ) : Prop :=
      ∀ (β : M) (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ l, Odd (cd l) → n l ≤ 1) →
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] y) =
          if z = 0 ∧ stride ∣ k then ((f.coeff β).coeff n).coeff (k / stride) else 0
    ∀ (v : K → coneBulkCompletedAlgebra dataτ)
      (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ),
    (∀ i, v i ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τ)) →
    (∀ i, hasSeries (u i) (v i)) →
    (∀ s, σ (laurentConeBulkScalar degA laur M degM wt d data s) =
      laurentConeBulkScalar degA laur M degMτ wtτ dτ dataτ s) →
    (∀ β, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.1 β) =
      (laurentConeBulkGenerators degA laur M degMτ wtτ dτ dataτ).2.2.1 β) →
    (∀ a, σ ((laurentConeBulkGenerators degA laur M degM wt d data).2.2.2 a) =
      ∑ i, coords i (enum a) • v i) →
    (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
    ∀ (c : M → (J →₀ ℕ) → ℤ → ℂ) (x : coneBulkCompletedAlgebra data)
      (f out : 𝒮(p,e,LaurentSeries ℂ)) (y : coneBulkCompletedAlgebra dataτ),
      (∀ β m k, ¬ stride ∣ k → c β m k = 0) →
      (∀ β (ν : Idx[d]) z k, laur.presentation.coefficient z k (coneBulkCoefficient data β ν x) =
        if z = 0 then sign[w,enum,ν] • c β expo[enum,ν] k else 0) →
      (∀ β n k, ((f.coeff β).coeff n).coeff k =
        finiteSliceRestrictionCoefficient p coords (fun m => c β m (stride * k)) n) →
      NovikovSuperSubstitution p e u f out →
      y ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τ) → hasSeries out y → σ x = y := by
  let := laur.2.1
  let := laur.2.2.1
  intro hasSeries v σ hv hvseries hσs hσQ hσb htr c x f out y hc hx hf hsubst hy hyseries
  have hodd : ∀ m : K →₀ ℕ, OddSquarefree p m ↔ ∀ l, Odd (cd l) → m l ≤ 1 := by
    intro m
    rw [oddSquarefree_iff]
    refine forall_congr' fun l => ?_
    rw [hpc l, ZMod.natCast_eq_one_iff_odd]
  have hstrideNat : 0 < stride.toNat := Int.pos_iff_toNat_pos.mp hstride
  have hcast : (stride.toNat : ℤ) = stride := Int.toNat_of_nonneg hstride.le
  obtain ⟨u', f', out', hu', hf', hout', hsubst'⟩ :=
    exists_novikovSuperSubstitution_stretch p e stride.toNat hstrideNat u f out hsubst
  rw [hcast] at hu' hf' hout'
  obtain ⟨F, G, hF, hG, hIsLoopBulk⟩ :=
    exists_isLoopBulkSubstitution_of_novikovSuperSubstitution p e u' f' out' hsubst'
  have hfSRFC_zero (g : ((J) →₀ ℕ) → ℂ) (hg : ∀ m, g m = 0) (n : K →₀ ℕ) :
      finiteSliceRestrictionCoefficient p coords g n = 0 := by
    by_contra h
    obtain ⟨mu, _, _, hmu⟩ := finiteSliceRestrictionCoefficient_exists_term p coords g n h
    exact hmu (hg mu)
  let c' : M → (J →₀ ℕ) → ℤ → ℕ → ℂ := fun β m k z => if z = 0 then c β m k else 0
  have hc' : ∀ (β : M) (m : J →₀ ℕ) (k : ℤ) (z : ℕ),
      c' β m k z = if z = 0 then c β m k else 0 := fun _ _ _ _ => rfl
  have hu0 : ∀ i, ((u' i).coeff 0).coeff 0 = 0 := by
    intro i
    apply HahnSeries.ext
    funext k
    rw [hu' i 0 0 k]
    by_cases hk : stride ∣ k
    · rw [ite_eq_left hk, h1 i, HahnSeries.coeff_zero, HahnSeries.coeff_zero]
    · rw [ite_eq_right hk, HahnSeries.coeff_zero]
  have hpar' : ∀ i (β : M) (n : K →₀ ℕ),
      ((u' i).coeff β).coeff n ≠ 0 → (TauCeti.oddDegree p n : ZMod 2) = p i := by
    intro i β n hn
    have hnot : ((u i).coeff β).coeff n ≠ 0 := by
      intro hzero
      apply hn
      apply HahnSeries.ext
      funext k
      rw [hu' i β n k]
      by_cases hk : stride ∣ k
      · rw [ite_eq_left hk, hzero, HahnSeries.coeff_zero, HahnSeries.coeff_zero]
      · rw [ite_eq_right hk, HahnSeries.coeff_zero]
    exact hpar i β n hnot
  have hvseries' : ∀ i (β : M) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
      (∀ l, Odd (cd l) → n l ≤ 1) →
      laur.presentation.coefficient z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (v i)) =
        if z = 0 then (((u' i).coeff β).coeff n).coeff k else 0 := by
    intro i β n z k hnl
    rw [hvseries i β n z k hnl, hu' i β n k]
    by_cases hz : z = 0
    · by_cases hk : stride ∣ k
      · rw [ite_eq_left ⟨hz, hk⟩, ite_eq_left hz, ite_eq_left hk]
      · rw [ite_eq_right (fun h => hk h.2), ite_eq_left hz, ite_eq_right hk]
    · rw [ite_eq_right (fun h => hz h.1), ite_eq_right hz]
  have hc'x : ∀ (β : M) (ν : Idx[d]) (z : ℕ) (k : ℤ),
      laur.presentation.coefficient z k (coneBulkCoefficient data β ν x) = sign[w,enum,ν] • c' β expo[enum,ν] k z := by
    intro β ν z k
    rw [hx β ν z k, hc']
    by_cases hz : z = 0
    · rw [ite_eq_left hz, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hz, smul_zero]
  have hF' : ∀ (β : M) (n : K →₀ ℕ) (k z : ℤ),
      (((F.coeff β).coeff n).coeff k).coeff z =
        if 0 ≤ z then finiteSliceRestrictionCoefficient p coords (fun m => c' β m k z.toNat) n else 0 := by
    intro β n k z
    rw [hF β n k z]
    by_cases hz : 0 ≤ z
    · by_cases hz0 : z = 0
      · subst hz0
        rw [ite_eq_left (rfl : (0 : ℤ) = 0), hf' β n k, hf β n (k / stride),
          ite_eq_left (le_refl (0 : ℤ)), Int.toNat_zero]
        have hc'0 : ∀ m0 : J →₀ ℕ, c' β m0 k 0 = c β m0 k := by
          intro m0
          rw [hc', ite_eq_left rfl]
        rw [show (fun m0 : J →₀ ℕ => c' β m0 k 0) =
            fun m0 => c β m0 k from funext hc'0]
        by_cases hk : stride ∣ k
        · rw [ite_eq_left hk,
            show (fun m0 : J →₀ ℕ => c β m0 (stride * (k / stride))) =
              fun m0 => c β m0 k from
                funext fun m0 => by rw [Int.mul_ediv_cancel' hk]]
        · rw [ite_eq_right hk, hfSRFC_zero _ (fun m0 => hc β m0 k hk) n]
      · have hztn : z.toNat ≠ 0 :=
          fun h => hz0 (le_antisymm (Int.toNat_eq_zero.mp h) hz)
        rw [ite_eq_right hz0, ite_eq_left hz]
        have hc'z : ∀ m0 : J →₀ ℕ, c' β m0 k z.toNat = 0 :=
          fun m0 => by rw [hc', ite_eq_right hztn]
        rw [show (fun m0 : J →₀ ℕ => c' β m0 k z.toNat) =
            fun _ => 0 from funext hc'z, hfSRFC_zero _ (fun _ => rfl) n]
    · have hz0 : z ≠ 0 := by
        intro h
        subst h
        exact hz (le_refl 0)
      rw [ite_eq_right hz0, ite_eq_right hz]
  refine finiteSlice_series_ext laur τ cd hcd dataτ (σ x) y
    (finiteSlice_substitution_mem degA laur M degM degMτ wt wtτ d dτ data dataτ enum coords _
      v σ hv hσs hσQ hσb htr x) hy ?_
  intro β n z k hnl
  dsimp only
  have hstep := coneBulkSubstitution_restriction_coefficient_laurent degA laur M degM degMτ wt wtτ
    d dτ data dataτ e hpos hfin p τ hτ (fun i => by rw [hpc i, hcd i]) enum w hw coords hcoords hj
    u' hu0 hpar' v σ (fun i β n z k hn => hvseries' i β n z k ((hodd n).mp hn)) hσs hσQ hσb htr
    x F G c' hc'x hF' hIsLoopBulk β n z k ((hodd n).mpr hnl)
  refine Eq.trans hstep (Eq.trans ?_ (hyseries β n z k hnl).symm)
  by_cases hz : z = 0
  · rw [hG β n k (↑z), ite_eq_left (by exact_mod_cast hz), hout' β n k]
    by_cases hk : stride ∣ k
    · rw [ite_eq_left hk, ite_eq_left ⟨hz, hk⟩]
    · rw [ite_eq_right hk, ite_eq_right (fun h => hk h.2)]
  · rw [hG β n k (↑z), ite_eq_right (by exact_mod_cast hz),
      ite_eq_right (fun h => hz h.1)]

end HodgeAtoms

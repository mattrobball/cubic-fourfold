module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_blocks
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.sign.api
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_reduction
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.star_family_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.finite_factorization
public import Mathlib.Algebra.Polynomial.Coeff

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms

/-- The quantum connection in coefficients does not depend on the homogeneous basis of the cohomology
nor on the chosen complex extension of the pairing and of the descendant integrals. -/
theorem connection_basis_independent
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J] (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N N' : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) (b' : Module.Basis (Fin N') ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ i, ∃ x, b i = DirectSum.of _ (deg i) x)
    (deg' : Fin N' → ℕ) (hb' : ∀ i, ∃ x, b' i = DirectSum.of _ (deg' i) x)
    (B B' : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ] Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor cor' : effectiveNumericalCurveClasses Y.structureMap → ℕ → List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) → Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (hIn' : OrdinaryFundamentalSolutionInputs Y B' cor')
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hparity : ∀ (l : L) (m : J →₀ ℕ) (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * theta j)))
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hfin : ∀ (l : L) (m : J →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) |
        v s.2.1.1 s.2.1.2 ≠ 0 ∧ (∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0) ∧
        (exponent s.1, 0) + s.2.1 + s.2.2.sum = (l, m)}.Finite)
    (l : L) (m : J →₀ ℕ) :
    (∀ a, bulkVPrime Y theta exponent character b deg B cor τ v a l m =
      bulkVPrime Y theta exponent character b' deg' B' cor' τ v a l m) ∧
    ∀ (η : L →+ ℂ) (D : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ), (∃ x, D = DirectSum.of _ 2 x) →
      divisorVPrime Y theta exponent character b deg B cor η D τ v l m =
        divisorVPrime Y theta exponent character b' deg' B' cor' η D τ v l m := by
  classical
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Cc := effectiveNumericalCurveClasses Y.structureMap
  rcases ordinaryFundamentalSolutionInputs_unique Y B B' cor cor' hIn hIn' with ⟨rfl, rfl⟩
  have hstarFamily_zero : ∀ (hv0 : ∀ (l' : L) (m' : J →₀ ℕ), v l' m' = 0)
      (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H) (d₁ : Fin N₁ → ℕ)
      (B₁ : H ≃ₗ[ℂ] Module.Dual ℂ H)
      (cor₁ : Cc → ℕ → List H → Module.Dual ℂ H)
      (hIn₁ : OrdinaryFundamentalSolutionInputs Y B₁ cor₁)
      (t : ℤ) (ζ : L → (J →₀ ℕ) → H),
      bulkStarFamily Y theta exponent character b₁ d₁ B₁ cor₁ τ t ζ v l m = 0 := by
    intro hv0 N₁ b₁ d₁ B₁ cor₁ hIn₁ t ζ
    rw [bulkStarFamily_def]
    refine (finsum_congr fun s => ?_).trans finsum_zero
    by_cases hc : (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length
    · rw [if_pos hc]
      have h0 : v s.2.1.1 s.2.1.2 = 0 := hv0 _ _
      simp [h0, bulkProdOrd_eq_zero_of_right_zero Y b₁ d₁ B₁ cor₁ hIn₁]
    · rw [if_neg hc]
  by_cases hvzero : ∀ (l' : L) (m' : J →₀ ℕ), v l' m' = 0
  · refine ⟨fun a => ?_, fun η D hD => ?_⟩
    · refine Polynomial.ext fun k => B.injective (LinearMap.ext fun c => ?_)
      by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
      · rw [bulkVPrime_of_repeated Y theta exponent character b deg B cor τ v a l m hrep,
          bulkVPrime_of_repeated Y theta exponent character b' deg' B cor τ v a l m hrep]
      · have hm : ∀ j, Odd (theta j) → m j ≤ 1 :=
          fun j hj => not_lt.mp fun hlt => hrep ⟨j, hj, hlt⟩
        rw [bulkVPrime_of_not_repeated Y theta exponent character b deg B cor τ v a l m hrep,
          bulkVPrime_of_not_repeated Y theta exponent character b' deg' B cor τ v a l m hrep]
        rw [bulkStarTauV_eq_bulkStarFamily Y theta exponent character b deg B cor τ v a l m,
          bulkStarTauV_eq_bulkStarFamily Y theta exponent character b' deg' B cor τ v a l m]
        have hz1 := hstarFamily_zero hvzero N b deg B cor hIn (theta a)
          (fun l' m' => ((fourierLeftBulkCoefficient theta a m' : ℤ) : ℂ) •
            τ l' (m' + Finsupp.single a 1))
        have hz2 := hstarFamily_zero hvzero N' b' deg' B cor hIn (theta a)
          (fun l' m' => ((fourierLeftBulkCoefficient theta a m' : ℤ) : ℂ) •
            τ l' (m' + Finsupp.single a 1))
        rw [hz1, hz2]
    · refine Polynomial.ext fun k => B.injective (LinearMap.ext fun c => ?_)
      by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
      · rw [divisorVPrime_of_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
          divisorVPrime_of_repeated Y theta exponent character b' deg' B cor η D τ v l m hrep]
      · have hm : ∀ j, Odd (theta j) → m j ≤ 1 :=
          fun j hj => not_lt.mp fun hlt => hrep ⟨j, hj, hlt⟩
        rw [divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
          divisorVPrime_of_not_repeated Y theta exponent character b' deg' B cor η D τ v l m hrep]
        have hz1 := hstarFamily_zero hvzero N b deg B cor hIn 0 (divisorLetterFamily η D τ)
        have hz2 := hstarFamily_zero hvzero N' b' deg' B cor hIn 0 (divisorLetterFamily η D τ)
        rw [hz1, hz2]
  · push_neg at hvzero
    obtain ⟨l0, m0, hvm0⟩ := hvzero
    let ψ0 : (L × (J →₀ ℕ)) := (l0, m0)
    have hψ0 : v ψ0.1 ψ0.2 ≠ 0 := hvm0
    have hL : ∀ x : (L × (J →₀ ℕ)),
        {l' : List (L × (J →₀ ℕ)) | (∀ y ∈ l', τ y.1 y.2 ≠ 0) ∧ l'.sum = x}.Finite := by
      intro x
      let tgt : (L × (J →₀ ℕ)) := (exponent (0 : Cc), 0) + ψ0 + x
      have hF := hfin tgt.1 tgt.2
      let Fins := (hF.toFinset).image (fun s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) => s.2.2)
      refine Fins.finite_toSet.subset ?_
      intro l' hl
      have hl' : (∀ y ∈ l', τ y.1 y.2 ≠ 0) ∧ l'.sum = x := hl
      have hmem : ((0 : Cc), ψ0, l') ∈ hF.toFinset := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨hψ0, hl'.1, ?_⟩
        show (exponent (0 : Cc), 0) + ψ0 + l'.sum = tgt
        rw [hl'.2]
      exact Finset.mem_image.mpr ⟨((0 : Cc), ψ0, l'), hmem, rfl⟩
    let toInt : (J →₀ ℕ) →+ (J →₀ ℤ) :=
      { toFun := fun f => Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) f
        map_zero' := by
          ext j
          simp [Finsupp.mapRange_apply]
        map_add' := fun f g =>
          Finsupp.mapRange_add (f := fun n : ℕ => (n : ℤ)) (hf := by simp)
            (fun x y => by push_cast; ring) f g }
    have htoInt_apply : ∀ (f : J →₀ ℕ) (j : J), toInt f j = (f j : ℤ) := by
      intro f j
      change (Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) f) j = (f j : ℤ)
      rw [Finsupp.mapRange_apply]
    let ι : (L × (J →₀ ℕ)) →+ (L × (J →₀ ℤ)) :=
      { toFun := fun x => (x.1, toInt x.2)
        map_zero' := Prod.ext rfl (map_zero toInt)
        map_add' := fun x y => Prod.ext rfl (map_add toInt x.2 y.2) }
    have hι_inj : Function.Injective ι := by
      rintro ⟨l1, f1⟩ ⟨l2, f2⟩ h
      have hl : l1 = l2 := congrArg Prod.fst h
      have hf : toInt f1 = toInt f2 := congrArg Prod.snd h
      subst hl
      refine Prod.ext rfl ?_
      ext j
      have hj : (toInt f1) j = (toInt f2) j := congrArg (fun g : J →₀ ℤ => g j) hf
      rw [htoInt_apply, htoInt_apply] at hj
      exact_mod_cast hj
    let S : Set (L × (J →₀ ℕ)) := {x | τ x.1 x.2 ≠ 0}
    let Gbig : AddSubmonoid (L × (J →₀ ℤ)) := AddSubmonoid.closure (ι '' S)
    let A : AddSubmonoid (L × (J →₀ ℕ)) :=
      { carrier := {x | ι x ∈ Gbig}
        zero_mem' := by
          change ι 0 ∈ Gbig
          rw [map_zero]
          exact Gbig.zero_mem
        add_mem' := by
          intro x y hx hy
          change ι (x + y) ∈ Gbig
          rw [map_add]
          exact Gbig.add_mem hx hy }
    have hL_group : ∀ y : (L × (J →₀ ℤ)),
        {l' : List (L × (J →₀ ℤ)) |
          (∀ z ∈ l', z ∈ ι '' S) ∧ l'.sum = y}.Finite := by
      intro y
      by_cases hy : ∃ x : (L × (J →₀ ℕ)), ι x = y
      · obtain ⟨x, rfl⟩ := hy
        refine (Set.Finite.image (List.map ι) (hL x)).subset ?_
        intro l' hl'
        rcases hl' with ⟨hsub, hsum⟩
        let pre : (L × (J →₀ ℤ)) → (L × (J →₀ ℕ)) := fun z =>
          if hz : ∃ x : (L × (J →₀ ℕ)), ι x = z then Classical.choose hz else 0
        have hpre : ∀ z ∈ l', ι (pre z) = z ∧ τ (pre z).1 (pre z).2 ≠ 0 := by
          intro z hzmem
          have hz : ∃ x : (L × (J →₀ ℕ)), ι x = z := by
            obtain ⟨x, hxS, hxz⟩ := hsub z hzmem
            exact ⟨x, hxz⟩
          have heq : ι (pre z) = z := by
            dsimp only [pre]
            rw [dif_pos hz]
            exact Classical.choose_spec hz
          have hτz : τ (pre z).1 (pre z).2 ≠ 0 := by
            obtain ⟨x, hxS, hxz⟩ := hsub z hzmem
            have hxz' : pre z = x := hι_inj (heq.trans hxz.symm)
            rwa [hxz']
          exact ⟨heq, hτz⟩
        let l0 : List (L × (J →₀ ℕ)) := l'.map pre
        have hmap_sum : ∀ (l : List (L × (J →₀ ℕ))),
            (List.map ι l).sum = ι l.sum := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih => simp [map_add, ih]
        have hl0map : List.map ι l0 = l' := by
          dsimp only [l0]
          rw [List.map_map]
          trans List.map id l'
          · exact List.map_congr_left (fun z hz => (hpre z hz).1)
          · simp
        have hl0sum : l0.sum = x := by
          apply hι_inj
          have hmaps : ι l0.sum = (List.map ι l0).sum := (hmap_sum l0).symm
          rw [hmaps, hl0map, hsum]
        have hl0sub : ∀ z ∈ l0, z ∈ S := by
          intro z hz
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
          exact (hpre w hw).2
        exact ⟨l0, ⟨hl0sub, hl0sum⟩, hl0map⟩
      · refine Set.finite_empty.subset ?_
        intro l' hl'
        rcases hl' with ⟨hsub, hsum⟩
        let pre : (L × (J →₀ ℤ)) → (L × (J →₀ ℕ)) := fun z =>
          if hz : ∃ x : (L × (J →₀ ℕ)), ι x = z then Classical.choose hz else 0
        have hpre : ∀ z ∈ l', ι (pre z) = z := by
          intro z hzmem
          have hz : ∃ x : (L × (J →₀ ℕ)), ι x = z := by
            obtain ⟨x, hxS, hxz⟩ := hsub z hzmem
            exact ⟨x, hxz⟩
          dsimp only [pre]
          rw [dif_pos hz]
          exact Classical.choose_spec hz
        let l0 : List (L × (J →₀ ℕ)) := l'.map pre
        have hmap_sum : ∀ (l : List (L × (J →₀ ℕ))),
            (List.map ι l).sum = ι l.sum := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih => simp [map_add, ih]
        have hl0map : List.map ι l0 = l' := by
          dsimp only [l0]
          rw [List.map_map]
          trans List.map id l'
          · exact List.map_congr_left (fun z hz => hpre z hz)
          · simp
        exact hy ⟨l0.sum, by rw [← hmap_sum l0, hl0map, hsum]⟩
    have hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
      have hG := finiteFactorization_of_finite_support_lists (ι '' S) hL_group
      intro x hx
      let GFs := {gs : List (L × (J →₀ ℤ)) |
        (∀ z ∈ gs, z ∈ Gbig ∧ z ≠ 0) ∧ gs.sum = ι x}
      have hGFs : GFs.Finite := hG (ι x) hx
      have hmap_sum : ∀ (l : List (L × (J →₀ ℕ))),
          (List.map ι l).sum = ι l.sum := by
        intro l
        induction l with
        | nil => simp
        | cons a t ih => simp [map_add, ih]
      refine Set.Finite.of_finite_image (f := List.map ι) ?_ ?_
      · refine hGFs.subset ?_
        rintro gs ⟨fs, hfs, rfl⟩
        rcases hfs with ⟨hsub, hsum⟩
        refine ⟨?_, ?_⟩
        · intro z hz
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
          obtain ⟨hyA, hy0⟩ := hsub y hy
          refine ⟨hyA, ?_⟩
          intro h0
          apply hy0
          apply hι_inj
          rw [h0, map_zero]
        · rw [hmap_sum fs, hsum]
      · intro fs1 _ fs2 _ h
        exact List.map_injective_iff.mpr hι_inj h
    have hτA : ∀ l' m', (l', m') ∉ A → τ l' m' = 0 := by
      intro l' m' h
      by_contra hne
      apply h
      change ι (l', m') ∈ Gbig
      exact AddSubmonoid.subset_closure ⟨(l', m'), hne, rfl⟩
    have hfib : ∀ x : L, {d | exponent d = x}.Finite := by
      intro x
      let tgt : (L × (J →₀ ℕ)) := (x + ψ0.1, ψ0.2)
      have hF := hfin tgt.1 tgt.2
      let Fins := (hF.toFinset).image (fun s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) => s.1)
      refine Fins.finite_toSet.subset ?_
      intro d hd
      have hdx : exponent d = x := hd
      have hmem : (d, ψ0, ([] : List (L × (J →₀ ℕ)))) ∈ hF.toFinset := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨hψ0, by simp, ?_⟩
        show (exponent d, (0 : J →₀ ℕ)) + ψ0 + ([] : List (L × (J →₀ ℕ))).sum = tgt
        rw [show ([] : List (L × (J →₀ ℕ))).sum = (0 : L × (J →₀ ℕ)) by simp, add_zero, hdx]
        dsimp only [tgt]
        refine Prod.ext ?_ ?_
        · simp
        · simp
      exact Finset.mem_image.mpr ⟨(d, ψ0, []), hmem, rfl⟩
    have hτ00 : τ 0 0 = 0 := by
      by_contra h00
      let tgt : (L × (J →₀ ℕ)) := (exponent (0 : Cc), 0) + ψ0
      have hF := hfin tgt.1 tgt.2
      let Fl := hF.toFinset
      let N0 := Fl.sup (fun s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) => s.2.2.length)
      have hmem : ((0 : Cc), ψ0, List.replicate (N0 + 1) (0 : (L × (J →₀ ℕ)))) ∈ Fl := by
        rw [Set.Finite.mem_toFinset]
        refine ⟨hψ0, ?_, ?_⟩
        · intro y hy
          have hy0 : y = 0 := List.eq_of_mem_replicate hy
          rw [hy0]
          simpa using h00
        · show (exponent (0 : Cc), 0) + ψ0 +
              (List.replicate (N0 + 1) (0 : (L × (J →₀ ℕ)))).sum = tgt
          have hrep : (List.replicate (N0 + 1) (0 : (L × (J →₀ ℕ)))).sum = 0 := by simp
          rw [hrep, add_zero]
      have hle : (List.replicate (N0 + 1) (0 : (L × (J →₀ ℕ)))).length ≤ N0 := by
        dsimp only [N0]
        exact Finset.le_sup (s := Fl)
          (f := fun s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) => s.2.2.length) hmem
      rw [List.length_replicate] at hle
      omega
    have hle_of_eq : ∀ (d : Cc) (ψ φ : (L × (J →₀ ℕ))) (Λ : List (L × (J →₀ ℕ))),
        (exponent d, 0) + ψ + φ + Λ.sum = (l, m) → ψ.2 ≤ m := by
      intro d ψ φ Λ h
      have h2f : ψ.2 + (φ + Λ.sum).2 = m := by
        have h' := congrArg (fun z : (L × (J →₀ ℕ)) => z.2) h
        simpa only [Prod.snd_add, Prod.fst_zero, Prod.snd_zero, zero_add, add_assoc] using h'
      rw [Finsupp.le_iff]
      intro j hj
      have h2 := congrArg (fun f : J →₀ ℕ => f j) h2f
      simp only [Finsupp.add_apply] at h2
      omega
    refine ⟨fun a => ?_, fun η D hD => ?_⟩
    · let c0 : J →₀ ℕ := Finsupp.single a 1
      let ζbulk : L → (J →₀ ℕ) → H := fun l' m' =>
        ((fourierLeftBulkCoefficient theta a m' : ℤ) : ℂ) • τ l' (m' + c0)
      let σb : (J →₀ ℕ) → ℂ := fun m' => (bulkDerivSign theta a m' : ℂ)
      have hsign_bulk_gen : ∀ (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H)
          (d₁ : Fin N₁ → ℕ) (hb₁ : ∀ i, ∃ x, b₁ i = DirectSum.of _ (d₁ i) x),
          ∀ (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) (P : Fin N₁ →₀ ℕ),
          (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
          ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
            b₁.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
          bulkStarFamilySign theta (theta a) d₁ ψ φ Λ P =
            bulkStarSignIn theta ψ φ Λ * σb ψ.2 := by
        intro N₁ b₁ d₁ hb₁ ψ φ Λ P hlen hz
        let ϑ₁ : Fin N₁ → ℤ := fun i => if decide (d₁ i % 2 = 1) then (1 : ℤ) else 0
        have hpar : ∀ (i : Fin N₁) (s : (L × (J →₀ ℕ))), b₁.repr (τ s.1 s.2) i ≠ 0 →
            (Odd (bulkOddExp theta s.2) ↔ Odd (ϑ₁ i)) :=
          fun i s h => repr_parity Y theta τ hparity b₁ d₁ hb₁ i s h
        have hs := bulkDerivSign_prod_letters theta a ϑ₁
          (fun i s => b₁.repr (τ s.1 s.2) i) hpar Λ P hlen hz
        rw [bulkStarFamilySign_eq_bulkStarCoeff (theta := theta) (a := a) (deg := d₁),
          bulkStarCoeff_def]
        linear_combination
          (bulkStarSignIn theta ψ φ Λ * ((bulkDerivSign theta a ψ.2 : ℤ) : ℂ)) * hs
      let back : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) → Cc × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) := fun s =>
        match s.2.2 with
        | [] => (s.1, s.2.1, (0 : (L × (J →₀ ℕ))), [])
        | y :: ys => (s.1, s.2.1, (y.1, y.2 - c0), ys)
      let Tbulk : Finset (Cc × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ))) :=
        (((hfin l (m + c0)).toFinset.filter (fun s => s.2.2 ≠ [])).image back).filter
          (fun q => q.2.1.2 ≤ m ∧ v q.2.1.1 q.2.1.2 ≠ 0)
      have hTle_bulk : ∀ q ∈ Tbulk, q.2.1.2 ≤ m := fun q hq =>
        (Finset.mem_filter.mp hq).2.1
      have hTv_bulk : ∀ q ∈ Tbulk, v q.2.1.1 q.2.1.2 ≠ 0 := fun q hq =>
        (Finset.mem_filter.mp hq).2.2
      have hT_bulk : ∀ (d : Cc) (ψ φ : (L × (J →₀ ℕ))) (Λ : List (L × (J →₀ ℕ))),
          v ψ.1 ψ.2 ≠ 0 → ζbulk φ.1 φ.2 ≠ 0 →
          (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) →
          (exponent d, 0) + ψ + φ + Λ.sum = (l, m) →
          (d, ψ, φ, Λ) ∈ Tbulk := by
        intro d ψ φ Λ hv hζ hτ heq
        have hφτ : τ φ.1 (φ.2 + c0) ≠ 0 := by
          intro h0
          apply hζ
          dsimp only [ζbulk]
          rw [h0, smul_zero]
        let y0 : (L × (J →₀ ℕ)) := (φ.1, φ.2 + c0)
        let s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) := (d, ψ, y0 :: Λ)
        have hsS : s ∈ (hfin l (m + c0)).toFinset := by
          rw [Set.Finite.mem_toFinset]
          refine ⟨hv, ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · exact hφτ
            · exact hτ y hy
          · show (exponent d, (0 : J →₀ ℕ)) + ψ + (y0 :: Λ).sum = (l, m + c0)
            refine Prod.ext ?_ ?_
            · have h1 := congrArg (fun z : (L × (J →₀ ℕ)) => z.1) heq
              simp only [Prod.fst_add, Prod.fst_zero, zero_add, add_assoc] at h1
              simp only [List.sum_cons, y0, Prod.fst_add, add_assoc]
              rw [← h1]
            · ext j
              change (((exponent d, (0 : J →₀ ℕ)) + ψ + (y0 :: Λ).sum).2) j = (m + c0) j
              have h2 := congrArg (fun z : (L × (J →₀ ℕ)) => z.2 j) heq
              simp only [Prod.snd_add, Prod.fst_zero, Prod.snd_zero, Finsupp.add_apply,
                Finsupp.zero_apply, zero_add] at h2
              simp only [List.sum_cons, y0, Prod.snd_add, Finsupp.add_apply,
                Finsupp.zero_apply, zero_add]
              omega
        have hsne : s.2.2 ≠ [] := by
          dsimp only [s]
          exact List.cons_ne_nil _ _
        have hsub : (y0.1, y0.2 - c0) = φ := by
          refine Prod.ext rfl ?_
          ext j
          dsimp only [y0]
          rw [Finsupp.tsub_apply, Finsupp.add_apply]
          omega
        have hback_eq : back s = (d, ψ, φ, Λ) := by
          dsimp only [back, s]
          rw [hsub]
        have hleψ : ψ.2 ≤ m := hle_of_eq d ψ φ Λ heq
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s, ?_, hback_eq⟩, hleψ, hv⟩
        refine Finset.mem_filter.mpr ⟨hsS, hsne⟩
      have hζA_bulk : ∀ l' m', (l', m' + 1 • c0) ∉ A → ζbulk l' m' = 0 := by
        intro l' m' h
        have h' : (l', m' + c0) ∉ A := by simpa using h
        simp [ζbulk, hτA l' (m' + c0) h']
      refine Polynomial.ext fun k => B.injective (LinearMap.ext fun c => ?_)
      by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
      · rw [bulkVPrime_of_repeated Y theta exponent character b deg B cor τ v a l m hrep,
          bulkVPrime_of_repeated Y theta exponent character b' deg' B cor τ v a l m hrep]
      · have hm : ∀ j, Odd (theta j) → m j ≤ 1 :=
          fun j hj => not_lt.mp fun hlt => hrep ⟨j, hj, hlt⟩
        rw [bulkVPrime_of_not_repeated Y theta exponent character b deg B cor τ v a l m hrep,
          bulkVPrime_of_not_repeated Y theta exponent character b' deg' B cor τ v a l m hrep]
        rw [bulkStarTauV_eq_bulkStarFamily Y theta exponent character b deg B cor τ v a l m,
          bulkStarTauV_eq_bulkStarFamily Y theta exponent character b' deg' B cor τ v a l m]
        have hsign_b := hsign_bulk_gen N b deg hb
        have hsign_b' := hsign_bulk_gen N' b' deg' hb'
        have hstar := bulkStarFamily_coeff_basis_change (Y := Y) (theta := theta)
          (exponent := exponent) (character := character) (A := A) (hA := hA)
          (hfib := hfib) (B := B) (cor := cor) (hIn := hIn) (τ := τ) (v := v)
          (ζ := ζbulk) (c0 := c0) (nshift := 1) (t := theta a) (σ := σb)
          (hτA := hτA) (hζA := hζA_bulk) (hτ00 := hτ00) (hparity := hparity)
          (b := b) (deg := deg) (hb := hb) (b' := b') (deg' := deg') (hb' := hb')
          (l := l) (m := m) (k := k) (c := c) (hm := hm)
          (hsign := hsign_b) (hsign' := hsign_b')
          (T := Tbulk) (hTle := hTle_bulk) (hTv := hTv_bulk) (hT := hT_bulk)
        have hζb : (fun (l' : L) (m' : J →₀ ℕ) =>
            ((fourierLeftBulkCoefficient theta a m' : ℤ) : ℂ) • τ l' (m' + c0)) = ζbulk := rfl
        rw [hζb]
        simp only [Polynomial.coeff_add, map_add, LinearMap.add_apply, hstar]
    · let ζdiv : L → (J →₀ ℕ) → H := divisorLetterFamily η D τ
      let back1 : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) → Cc × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) := fun s =>
        match s.2.2 with
        | [] => (s.1, s.2.1, (0 : (L × (J →₀ ℕ))), [])
        | y :: ys => (s.1, s.2.1, y, ys)
      let Tdiv : Finset (Cc × (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ))) :=
        ((((hfin l m).toFinset.image (fun s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) =>
            (s.1, s.2.1, (0 : (L × (J →₀ ℕ))), s.2.2))) ∪
          ((hfin l m).toFinset.filter (fun s => s.2.2 ≠ [])).image back1)).filter
            (fun q => q.2.1.2 ≤ m ∧ v q.2.1.1 q.2.1.2 ≠ 0)
      have hTle_div : ∀ q ∈ Tdiv, q.2.1.2 ≤ m := fun q hq =>
        (Finset.mem_filter.mp hq).2.1
      have hTv_div : ∀ q ∈ Tdiv, v q.2.1.1 q.2.1.2 ≠ 0 := fun q hq =>
        (Finset.mem_filter.mp hq).2.2
      have hζA_div : ∀ l' m', (l', m' + 0 • (0 : J →₀ ℕ)) ∉ A → ζdiv l' m' = 0 := by
        intro l' m' h
        have h' : (l', m') ∉ A := by simpa using h
        have hne0 : (l', m') ≠ 0 := by
          intro h0
          exact h' (h0 ▸ A.zero_mem)
        dsimp only [ζdiv]
        rw [divisorLetterFamily_def, hτA l' m' h', smul_zero, if_neg hne0, zero_add]
      have hT_div : ∀ (d : Cc) (ψ φ : (L × (J →₀ ℕ))) (Λ : List (L × (J →₀ ℕ))),
          v ψ.1 ψ.2 ≠ 0 → ζdiv φ.1 φ.2 ≠ 0 →
          (∀ y ∈ Λ, τ y.1 y.2 ≠ 0) →
          (exponent d, 0) + ψ + φ + Λ.sum = (l, m) →
          (d, ψ, φ, Λ) ∈ Tdiv := by
        intro d ψ φ Λ hv hζ hτ heq
        have hleψ : ψ.2 ≤ m := hle_of_eq d ψ φ Λ heq
        have hmem_union : (d, ψ, φ, Λ) ∈
            ((hfin l m).toFinset.image (fun s : Cc × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) =>
              (s.1, s.2.1, (0 : (L × (J →₀ ℕ))), s.2.2))) ∪
            ((hfin l m).toFinset.filter (fun s => s.2.2 ≠ [])).image back1 := by
          by_cases hφ0 : φ = 0
          · refine Finset.mem_union.mpr (Or.inl ?_)
            refine Finset.mem_image.mpr ⟨(d, ψ, Λ), ?_, ?_⟩
            · rw [Set.Finite.mem_toFinset]
              refine ⟨hv, hτ, ?_⟩
              simpa [hφ0] using heq
            · rw [hφ0]
          · refine Finset.mem_union.mpr (Or.inr ?_)
            have hφτ : τ φ.1 φ.2 ≠ 0 := by
              intro h0
              apply hζ
              dsimp only [ζdiv]
              rw [divisorLetterFamily_def, h0, smul_zero, if_neg hφ0, zero_add]
            have hmem : (d, ψ, φ :: Λ) ∈
                (hfin l m).toFinset.filter (fun s => s.2.2 ≠ []) := by
              refine Finset.mem_filter.mpr ⟨?_, List.cons_ne_nil _ _⟩
              rw [Set.Finite.mem_toFinset]
              refine ⟨hv, ?_, ?_⟩
              · intro y hy
                rcases List.mem_cons.mp hy with rfl | hy
                · exact hφτ
                · exact hτ y hy
              · simpa [List.sum_cons, add_assoc] using heq
            refine Finset.mem_image.mpr ⟨(d, ψ, φ :: Λ), hmem, ?_⟩
            dsimp only [back1]
        exact Finset.mem_filter.mpr ⟨hmem_union, hleψ, hv⟩
      have hsign_div_gen : ∀ (N₁ : ℕ) (b₁ : Module.Basis (Fin N₁) ℂ H)
          (d₁ : Fin N₁ → ℕ) (hb₁ : ∀ i, ∃ x, b₁ i = DirectSum.of _ (d₁ i) x),
          ∀ (ψ φ : L × (J →₀ ℕ)) (Λ : List (L × (J →₀ ℕ))) (P : Fin N₁ →₀ ℕ),
          (P.toMultiset.sort (· ≤ ·)).length = Λ.length →
          ((Λ.zip (P.toMultiset.sort (· ≤ ·))).map fun p =>
            b₁.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
          bulkStarFamilySign theta 0 d₁ ψ φ Λ P =
            bulkStarSignIn theta ψ φ Λ * (fun _ : J →₀ ℕ => (1 : ℂ)) ψ.2 := by
        intro N₁ b₁ d₁ hb₁ ψ φ Λ P hlen hz
        rw [bulkStarFamilySign_of_even theta 0 (by simp) d₁ ψ φ Λ P]
        simp
      have hsign_d := hsign_div_gen N b deg hb
      have hsign_d' := hsign_div_gen N' b' deg' hb'
      refine Polynomial.ext fun k => B.injective (LinearMap.ext fun c => ?_)
      by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
      · rw [divisorVPrime_of_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
          divisorVPrime_of_repeated Y theta exponent character b' deg' B cor η D τ v l m hrep]
      · have hm : ∀ j, Odd (theta j) → m j ≤ 1 :=
          fun j hj => not_lt.mp fun hlt => hrep ⟨j, hj, hlt⟩
        rw [divisorVPrime_of_not_repeated Y theta exponent character b deg B cor η D τ v l m hrep,
          divisorVPrime_of_not_repeated Y theta exponent character b' deg' B cor η D τ v l m hrep]
        have hstar := bulkStarFamily_coeff_basis_change (Y := Y) (theta := theta)
          (exponent := exponent) (character := character) (A := A) (hA := hA)
          (hfib := hfib) (B := B) (cor := cor) (hIn := hIn) (τ := τ) (v := v)
          (ζ := ζdiv) (c0 := 0) (nshift := 0) (t := 0) (σ := fun _ => (1 : ℂ))
          (hτA := hτA) (hζA := hζA_div) (hτ00 := hτ00) (hparity := hparity)
          (b := b) (deg := deg) (hb := hb) (b' := b') (deg' := deg') (hb' := hb')
          (l := l) (m := m) (k := k) (c := c) (hm := hm)
          (hsign := hsign_d) (hsign' := hsign_d')
          (T := Tdiv) (hTle := hTle_div) (hTv := hTv_div) (hT := hT_div)
        have hζd : divisorLetterFamily η D τ = ζdiv := rfl
        rw [hζd]
        simp only [Polynomial.coeff_add, map_add, LinearMap.add_apply, hstar]

end HodgeAtoms

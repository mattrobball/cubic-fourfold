module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
import TauCeti.Algebra.MonoidAlgebra.Supported

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers

public noncomputable section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped Classical TensorProduct DirectSum

set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}

/-- A degree-`w` element of a degreewise completion built from compatible partial sums: if the
partial sums `∑_{i ∈ Pf N} t i` are the elements `r N` of `G w` and the new terms at stage `N + 1` lie in `J N`, some
element of the completion is concentrated in degree `w`, has level-`N` class the class of
`r N`, and every level lift of a map `f` sends it to `∑_{i ∈ Pf n} f (t i)`.
Stated over abstract quotient-component data so that no concrete completion is unfolded. -/
private theorem exists_degreewise_of_partialSums
    {R : Type} [CommRing R] {P : Type} {_ : Ring P} {_ : Algebra R P}
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (w : ℤ)
    {ι : Type} (t : ι → P) (Pf : ℕ → Finset ι) (hmono : ∀ N, Pf N ⊆ Pf (N + 1))
    (r : ℕ → G w) (hr : ∀ N, (r N : P) = ∑ i ∈ Pf N, t i)
    (hJ : ∀ N i, i ∈ Pf (N + 1) → i ∉ Pf N → t i ∈ J N) :
    ∃ x : degreewiseBulkCoordinateCompletion q,
      (∀ u, u ≠ w → degreewiseCompletionComponent q x u = 0) ∧
      (∀ N, (q.quotientTower w).limπ N (degreewiseCompletionComponent q x w) =
        (q.quotientTower w).limπ N
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (r N))) ∧
      (∀ (n : ℕ) {N : Type} {_ : AddCommGroup N} {_ : Module R N} (f : P →ₗ[R] N)
        (hf : ∀ z ∈ J n, f z = 0),
        degreewiseCompletionLevelLift q n f hf x = ∑ i ∈ Pf n, f (t i)) := by
  have hdiff : ∀ N, r (N + 1) - r N ∈ K w N := by
    intro N
    refine (q.kernel_iff w N _).mpr ?_
    rw [AddSubgroupClass.coe_sub, hr, hr]
    rw [← Finset.sum_sdiff_eq_sub (hmono N)]
    exact Submodule.sum_mem _ fun i hi =>
      hJ N i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  have hcompat : ∀ N, (q.quotientTower w).transition N
      (TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) (N + 1) (r (N + 1))) =
      TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) N (r N) := by
    intro N
    rw [quotientTower_transition_quotientsπ]
    exact (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff
      (J := K w) (hJ := q.kernel_antitone w) (n := N)).mpr (hdiff N)
  let y : (q.quotientTower w).lim :=
    ⟨fun N => TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) N (r N),
      (TauCeti.ModuleTower.mem_lim (F := q.quotientTower w)).mpr hcompat⟩
  have hc : ∀ u, degreewiseCompletionComponent q (degreewiseCompletionOf q w y) u =
      DirectSum.of (fun v => ↥((q.quotientTower v).lim)) w y u := by
    intro u
    rw [degreewiseCompletionComponent_eq_apply]
    rfl
  refine ⟨degreewiseCompletionOf q w y, ?_, ?_, ?_⟩
  · intro u hu
    rw [hc u]
    exact DirectSum.of_eq_of_ne (β := fun v => ↥((q.quotientTower v).lim)) w u y
      hu
  · intro N
    rw [hc w, DirectSum.of_eq_same, TauCeti.ModuleTower.limπ_apply]
    have h2 := LinearMap.congr_fun
      (TauCeti.ModuleTower.limπ_comp_toLimQuotients (K w) (q.kernel_antitone w) N) (r N)
    rw [LinearMap.comp_apply] at h2
    exact h2.symm
  · intro n N _ _ f hf
    rw [degreewiseCompletionLevelLift_of q n f hf w y (r n)
      (TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ (K w) (q.kernel_antitone w) n (r n)), hr]
    exact map_sum f t (Pf n)

/-- The cone-tensor coefficient at `(β, mb)` of a finite sum of basis terms
`(coeff p ⊗ [p.1]) ⊗ b_{toBulk p.2}`, with `toBulk` injective on the indices used, is the
coefficient of the unique term hitting `(β, mb)`, or zero if no index hits `mb`. -/
private theorem coneTensorCoefficient_partialSum
    {S : Type} [CommRing S] [Algebra ℂ S] {M : Type} [AddCommMonoid M]
    (dτ : Pos → ℕ) {K : Type}
    (toBulk : (K →₀ ℕ) → ({a : Pos // Even (dτ a)} →₀ ℕ) × Finset {a : Pos // Odd (dτ a)})
    (Good : Set (K →₀ ℕ)) (hinj : Set.InjOn toBulk Good) (coeff : M → (K →₀ ℕ) → S)
    (Pf : Finset (M × (K →₀ ℕ))) (hPf : ∀ p ∈ Pf, p.2 ∈ Good) (β : M)
    (mb : ({a : Pos // Even (dτ a)} →₀ ℕ) × Finset {a : Pos // Odd (dτ a)})
    (hmem : ∀ h : ∃ n ∈ Good, toBulk n = mb, (β, h.choose) ∈ Pf) :
    ∑ p ∈ Pf, coneTensorCoefficient (R := ℂ) (S := S) (M := M) dτ β mb
      ((coeff p.1 p.2 ⊗ₜ[ℂ] AddMonoidAlgebra.single p.1 (1 : ℂ)) ⊗ₜ[ℂ]
        (((MvPolynomial.basisMonomials {a : Pos // Even (dτ a)} ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := {a : Pos // Odd (dτ a)})).ExteriorAlgebra)
            (toBulk p.2))) =
      if h : ∃ n ∈ Good, toBulk n = mb then coeff β h.choose else 0 := by
  by_cases hex : ∃ n ∈ Good, toBulk n = mb
  · rw [dite_eq_left hex]
    rw [Finset.sum_eq_single (β, hex.choose)]
    · exact (coneTensorCoefficient_basis dτ β β mb (toBulk hex.choose)
        (coeff β hex.choose)).trans (if_pos ⟨hex.choose_spec.2, rfl⟩)
    · intro p hp hne
      refine (coneTensorCoefficient_basis dτ β p.1 mb (toBulk p.2) (coeff p.1 p.2)).trans
        (if_neg ?_)
      rintro ⟨h1, h2⟩
      exact hne (Prod.ext h2
        (hinj (hPf p hp) hex.choose_spec.1 (h1.trans hex.choose_spec.2.symm)))
    · exact fun hnot => absurd (hmem hex) hnot
  · rw [dite_eq_right hex]
    refine Finset.sum_eq_zero fun p hp => ?_
    exact (coneTensorCoefficient_basis dτ β p.1 mb (toBulk p.2) (coeff p.1 p.2)).trans
      (if_neg fun hcon => hex ⟨p.2, hPf p hp, hcon.1⟩)

/-- Degreewise closure from level classes: if `x` vanishes outside degree `w` and its level-`N`
class in degree `w` is the class of an element `r N` of `T`, then `x` lies in the degreewise
closure of `T`. The proofs `alg_mem'` and `hmul'` in the conclusion may differ from those in
the type of `q`. -/
private theorem degreewiseLimitIn_of_limπ
    {R : Type} [CommRing R] {P : Type} {_ : Ring P} {_ : Algebra R P}
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem alg_mem' : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul hmul' : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul) (T : Submodule R P) (w : ℤ)
    (r : ℕ → G w) (hr : ∀ N, (r N : P) ∈ T) (x : degreewiseBulkCoordinateCompletion q)
    (hx0 : ∀ u, u ≠ w → degreewiseCompletionComponent q x u = 0)
    (hxlim : ∀ N, (q.quotientTower w).limπ N (degreewiseCompletionComponent q x w) =
      (q.quotientTower w).limπ N
        (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) (r N))) :
    degreewiseLimitIn (alg_mem := alg_mem') (hmul := hmul') q T x := by
  obtain rfl : hmul' = hmul := rfl
  obtain rfl : alg_mem' = alg_mem := rfl
  intro w' N
  by_cases hw : w' = w
  · subst w'
    exact ⟨r N, hr N, hxlim N⟩
  · refine ⟨0, T.zero_mem, ?_⟩
    rw [hx0 w' hw, map_zero, map_zero]
    exact (map_zero _).symm

/-- Membership in the actual grading from degreewise data: if `x` vanishes outside degree `w`
and lies in the degreewise closure of the parity-`p` part of the raw algebra, then `x` lies in
the `(w, p)` piece of an actual cone-bulk grading. -/
private theorem mem_actualGrading_of_degreewise
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    {G : ℤ × ZMod 2 → Submodule R (coneBulkCompletedAlgebra data)}
    {P : ZMod 2 → Submodule R (coneBulkCompletedAlgebra data)}
    {F : ℕ → Ideal (coneBulkCompletedAlgebra data)}
    (hG : IsActualConeBulkStructure data AlgEquiv.refl G P F) (w : ℤ) (p : ZMod 2)
    (x : degreewiseBulkCoordinateCompletion data.quotData)
    (hx0 : ∀ u, u ≠ w → degreewiseCompletionComponent data.quotData x u = 0)
    (hlim : degreewiseLimitIn data.quotData ((coneBulkPureTensorSpan R S M d ⊤
      ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).map
        (bulkSuperParityEquiv R d).toLinearMap)).comap
      (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
        (bulkSuperParityEquiv R d)).toLinearMap) x) :
    x ∈ G (w, p) :=
  (hG.1 w p x).mpr ⟨hx0, hlim⟩

theorem coneBulkSeries_exists
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    (hfinite : ∀ B : ℝ, {β | wt β < B}.Finite)
    {dτ : Pos → ℕ} (dataτ : ConeBulkCompletionData ℂ S GS M degM wt dτ)
    {G : ℤ × ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ)}
    {P : ZMod 2 → Submodule ℂ (coneBulkCompletedAlgebra dataτ)}
    {F : ℕ → Ideal (coneBulkCompletedAlgebra dataτ)}
    (hG : IsActualConeBulkStructure dataτ AlgEquiv.refl G P F)
    {K : Type} [Fintype K] {δ : K → ℕ} (τIndex : K ↪ Pos) (hτ : ∀ i, dτ (τIndex i) = δ i)
    (w₀ : ℤ) (p₀ : ZMod 2)
    (coeff : M → (K →₀ ℕ) → S)
    (hhom : ∀ β (n : K →₀ ℕ), (∀ j, Odd (δ j) → n j ≤ 1) → coeff β n ≠ 0 →
      coeff β n ∈ GS (w₀ - degM β - n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ)))) ∧
      n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2)) = p₀) :
    ∃ x : coneBulkCompletedAlgebra dataτ,
      x ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τIndex) ∧
      x ∈ G (w₀, p₀) ∧
      coneBulkCoefficient dataτ 0 (0, ∅) x = coeff 0 0 ∧
      ∀ β (n : K →₀ ℕ), (∀ j, Odd (δ j) → n j ≤ 1) →
        coneBulkCoefficient dataτ β
          ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
            (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))) x = coeff β n := by
  let E : Type := {a : Pos // Even (dτ a)}
  let O : Type := {a : Pos // Odd (dτ a)}
  let BulkIdx : Type := (E →₀ ℕ) × Finset O
  let SuperPoly : Type := MvPolynomial E ℂ ⊗[ℂ] ExteriorAlgebra ℂ (O →₀ ℂ)
  let Raw : Type := (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] SuperPoly
  let B : Module.Basis BulkIdx ℂ SuperPoly :=
    (MvPolynomial.basisMonomials E ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra
  let Good : Set (K →₀ ℕ) := {n | ∀ j, Odd (δ j) → n j ≤ 1}
  let toBulk := embedBulkIndex dτ τIndex
  let Surv : ℕ → Set BulkIdx := fun N =>
    {mb | (∀ a : E, (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧ (N + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)}
  obtain ⟨htoBulk_zero, htoBulk_inj, htoBulk_supp, htoBulk_bideg⟩ := embedBulkIndex_spec dτ δ τIndex hτ
  let term : M → (K →₀ ℕ) → Raw := fun β n =>
    (coeff β n ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] B (toBulk n)
  have hterm_gr : ∀ β n, n ∈ Good → term β n ∈ dataτ.grading w₀ := by
    intro β n hn
    by_cases hc : coeff β n = 0
    · dsimp only [term]; rw [hc, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
      exact (dataτ.grading w₀).zero_mem
    · obtain ⟨hs, _⟩ := hhom β n hn hc
      have hm : AddMonoidAlgebra.single β (1 : ℂ) ∈
          AddMonoidAlgebra.gradeBy ℂ degM (degM β) := by
        intro c hcs
        have hne := Finsupp.mem_support_iff.mp hcs
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
        split_ifs at hne with hcb
        · exact congrArg degM hcb.symm
        · exact absurd rfl hne
      let bd := n.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ)))
      let bp := n.sum (fun j m => (m : ZMod 2) * (δ j : ZMod 2))
      have hb_hom : B (toBulk n) ∈
          CountableSuperPolynomialAlgebra.homogeneousComponent ℂ dτ (bd, bp) :=
        Submodule.subset_span ⟨toBulk n, htoBulk_bideg n hn, rfl⟩
      have hb : B (toBulk n) ∈
          ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ dτ (bd, p) :=
        le_iSup (fun p => CountableSuperPolynomialAlgebra.homogeneousComponent ℂ dτ (bd, p))
          bp hb_hom
      obtain ⟨hS_int, hG_eq⟩ := dataτ.grading_eq
      let Gs : TauCeti.InternalGrading ℂ S ℤ := ⟨GS, hS_int⟩
      let Gm : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ M) ℤ :=
        ⟨AddMonoidAlgebra.gradeBy ℂ degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
      let Gb : TauCeti.InternalGrading ℂ SuperPoly ℤ :=
        ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ dτ (u, p),
          (superPolyBulkFiltration ℂ dτ).2.1⟩
      have hw_eq : ((w₀ - degM β - bd) + degM β) + bd = w₀ := by ring
      rw [hG_eq, ← hw_eq]
      exact TauCeti.InternalGrading.tmul_mem_tensorProduct (Gs.tensorProduct Gm) Gb
        (TauCeti.InternalGrading.tmul_mem_tensorProduct Gs Gm hs hm) hb
  have hSurv_mono : ∀ N : ℕ, Surv N ⊆ Surv (N + 1) := by
    intro N mb ⟨hE, hO⟩
    refine ⟨fun a => ⟨fun hle => ?_, fun hgt => (hE a).2 (by omega)⟩,
      fun a ha => ⟨le_trans (hO a ha).1 (Nat.le_succ _), Nat.zero_lt_succ _⟩⟩
    by_cases h1 : a.1.1 ≤ N + 1
    · exact lt_of_lt_of_le ((hE a).1 h1) (Nat.le_succ _)
    · rw [(hE a).2 (by omega)]; omega
  have hgoodSurv_fin : ∀ N : ℕ, {n : K →₀ ℕ | n ∈ Good ∧ toBulk n ∈ Surv N}.Finite := by
    intro N
    refine Set.Finite.of_finite_image
      (((superPolyBulkFiltration ℂ dτ).2.2.2.2.2.2.2.1 N).subset ?_)
      (htoBulk_inj.mono fun _ h => h.1)
    rintro _ ⟨n, ⟨_, hnS⟩, rfl⟩; exact hnS
  let Mfin : ℕ → Finset M := fun N => (hfinite ((N + 1 : ℕ) : ℝ)).toFinset
  let Nfin : ℕ → Finset (K →₀ ℕ) := fun N => (hgoodSurv_fin N).toFinset
  let Pfin : ℕ → Finset (M × (K →₀ ℕ)) := fun N => Mfin N ×ˢ Nfin N
  have hPfin_good : ∀ N p, p ∈ Pfin N → p.2 ∈ Good := fun N p hp => by
    simp only [Pfin, Nfin, Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
    exact hp.2.1
  have hPfin_sub : ∀ N : ℕ, Pfin N ⊆ Pfin (N + 1) := by
    intro N ⟨β, n⟩ hmem
    simp only [Pfin, Mfin, Nfin, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hmem ⊢
    exact ⟨lt_of_lt_of_le hmem.1 (by exact_mod_cast Nat.le_succ _),
      hmem.2.1, hSurv_mono N hmem.2.2⟩
  have hterm_J : ∀ N p, p ∈ Pfin (N + 1) → p ∉ Pfin N → term p.1 p.2 ∈ dataτ.J N := by
    intro N p hp1 hp2
    have h := coneBulk_term_mem_ideal dataτ N (coeff p.1 p.2) p.1 (toBulk p.2) (by
      by_cases hβ : wt p.1 < ((N + 1 : ℕ) : ℝ)
      · refine Or.inr fun hsurv => hp2 ?_
        simp only [Pfin, Mfin, Nfin, Finset.mem_product, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq]
        exact ⟨hβ, hPfin_good (N + 1) p hp1, hsurv⟩
      · exact Or.inl (le_of_not_gt hβ))
    exact h
  let r : ℕ → dataτ.grading w₀ := fun N => ⟨∑ p ∈ Pfin N, term p.1 p.2,
    (dataτ.grading w₀).sum_mem fun p hp => hterm_gr p.1 p.2 (hPfin_good N p hp)⟩
  have hQ := exists_degreewise_of_partialSums dataτ.quotData w₀
    (fun p => term p.1 p.2) Pfin hPfin_sub r (fun N => rfl) hterm_J
  refine hQ.elim fun x hx => ?_
  have hx0 := hx.1
  have hxlim := hx.2.1
  have hxlift := hx.2.2
  have hcoeff_all : ∀ (β : M) (mb : BulkIdx),
      coneBulkCoefficient dataτ β mb x =
        if h : ∃ n ∈ Good, toBulk n = mb then coeff β h.choose else 0 := by
    intro β mb
    rw [coneBulkCoefficient_eq_levelLift dataτ β mb x, hxlift]
    obtain ⟨hwtL, hsurvE, hsurvO⟩ := coneBulk_mem_surv_coeffLevel wt (dτ := dτ) β mb
    exact coneTensorCoefficient_partialSum dτ toBulk Good htoBulk_inj coeff _
      (hPfin_good _) β mb (fun hex => by
        simp only [Pfin, Mfin, Nfin, Finset.mem_product, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq]
        exact ⟨hwtL, hex.choose_spec.1, hex.choose_spec.2.symm ▸ ⟨hsurvE, hsurvO⟩⟩)
  have hcoeff_good : ∀ (β : M) (n : K →₀ ℕ), n ∈ Good →
      coneBulkCoefficient dataτ β (toBulk n) x = coeff β n := by
    intro β n hn
    rw [hcoeff_all β (toBulk n), dite_eq_left ⟨n, hn, rfl⟩]
    obtain ⟨hc1, hc2⟩ := Exists.choose_spec (⟨n, hn, rfl⟩ : ∃ n' ∈ Good, toBulk n' = toBulk n)
    have hchoose := htoBulk_inj hc1 hn hc2
    exact congrArg (coeff β) hchoose
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rw [mem_finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)]
    intro β mb hbad
    have hnone : ¬ ∃ n ∈ Good, toBulk n = mb := by
      rintro ⟨n, _, rfl⟩
      rcases hbad with ⟨a, ha, hnot⟩ | ⟨a, ha, hnot⟩
      · exact hnot ((htoBulk_supp n).1 a ha)
      · exact hnot ((htoBulk_supp n).2 a ha)
    have h := hcoeff_all β mb
    rw [dif_neg hnone] at h
    exact h
  · refine mem_actualGrading_of_degreewise dataτ hG w₀ p₀ x hx0
      (degreewiseLimitIn_of_limπ dataτ.quotData _ w₀ r ?_ x hx0 hxlim)
    intro N
    show (∑ p ∈ Pfin N, term p.1 p.2) ∈ _
    refine Submodule.sum_mem _ fun p hp => ?_
    have hn := hPfin_good N p hp
    beta_reduce
    by_cases hc : coeff p.1 p.2 = 0
    · have h0 : term p.1 p.2 = 0 := by
        dsimp only [term]; rw [hc, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
      rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨_, hpar⟩ := hhom p.1 p.2 hn hc
      let bd := p.2.sum (fun j m => (m : ℤ) * (2 - (δ j : ℤ)))
      have hb_hom : B (toBulk p.2) ∈
          CountableSuperPolynomialAlgebra.homogeneousComponent ℂ dτ (bd, p₀) := by
        rw [← hpar]
        exact Submodule.subset_span ⟨toBulk p.2, htoBulk_bideg p.2 hn, rfl⟩
      have hb_sup : B (toBulk p.2) ∈
          ⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ dτ (w, p₀) :=
        le_iSup (fun w => CountableSuperPolynomialAlgebra.homogeneousComponent ℂ dτ (w, p₀))
          bd hb_hom
      refine Submodule.mem_comap.mpr ?_
      dsimp only [term]
      rw [LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
      exact Submodule.subset_span ⟨coeff p.1 p.2, trivial, AddMonoidAlgebra.single p.1 (1 : ℂ),
        bulkSuperParityEquiv ℂ dτ (B (toBulk p.2)), ⟨B (toBulk p.2), hb_sup, rfl⟩, rfl⟩
  · have h := hcoeff_good 0 0 (fun j _ => Nat.zero_le 1)
    have h0 : toBulk 0 = (0, ∅) := htoBulk_zero
    rw [h0] at h
    exact h
  · intro β n hn
    have h := hcoeff_good β n hn
    generalize hm : ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))) = m
    have e : toBulk n = m := (embedBulkIndex_eq dτ τIndex n).trans hm
    rw [e] at h
    exact h

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading.super_poly_parity_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkPureTensorSpan
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.FiniteType

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- On the pre-completion algebra `P = (S ⊗_R R[M]) ⊗_R R[b]` of any `ConeBulkCompletionData`,
there exists a family of `R`-linear parity projections `π : ZMod 2 → (P →ₗ[R] P)` cutting out
the cone-bulk parity submodules, preserving every integer degree piece `data.grading w` and every
filtration ideal `data.J n`, such that the parity submodules contain the `R`-scalars in parity
`0`, are multiplicative, obey the Koszul sign rule, and each canonical bulk generator
`(1 ⊗ 1) ⊗ b_k` lies in `data.grading (2 - d k)` and in parity `d k mod 2`. -/
@[blueprint "cone_bulk_parity_split"]
theorem coneBulkCompletion_parity_split
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) :
    let parity (p : ZMod 2) :=
      (coneBulkPureTensorSpan R S M d ⊤
        ((⨆ w : ℤ, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p)).map
          (bulkSuperParityEquiv R d).toLinearMap)).comap
        (TensorProduct.congr (LinearEquiv.refl R (S ⊗[R] AddMonoidAlgebra R M))
          (bulkSuperParityEquiv R d)).toLinearMap
    let Spec {P' : Type} [Ring P'] [Algebra R P'] {G' K' J' am hm}
        (_ : QuotientComponentProductData (R := R) (P := P') G' K' J' am hm)
        (par : ZMod 2 → Submodule R P') : Prop :=
      ∃ π : ZMod 2 → (P' →ₗ[R] P'),
        (∀ x : P', π 0 x + π 1 x = x) ∧
        (∀ (p₁ p₂ : ZMod 2) (x : P'), π p₁ (π p₂ x) = if p₁ = p₂ then π p₁ x else 0) ∧
        (∀ (p : ZMod 2) (x : P'), x ∈ par p ↔ π p x = x) ∧
        (∀ (p : ZMod 2) (w : ℤ) (x : G' w), π p (x : P') ∈ G' w) ∧
        (∀ (p : ZMod 2) (n : ℕ) (x : P'), x ∈ J' n → π p x ∈ J' n) ∧
        (∀ r : R, algebraMap R P' r ∈ par 0) ∧
        (∀ (p₁ p₂ : ZMod 2) (x y : P'),
          x ∈ par p₁ → y ∈ par p₂ → x * y ∈ par (p₁ + p₂)) ∧
        (∀ (p₁ p₂ : ZMod 2) (x y : P'),
          x ∈ par p₁ → y ∈ par p₂ →
            x * y = if p₁ = 1 ∧ p₂ = 1 then -(y * x) else y * x)
    Spec data.quotData parity ∧
      (∀ k : {a : ℕ // 0 < a},
        (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) ∈
            data.grading (2 - (d k : ℤ)) ∧
        (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) ∈
            parity (d k : ZMod 2)) := by
  classical
  intro parity Spec
  dsimp only [Spec]
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let SuperPoly : Type := TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
  let SM : Type := TensorProduct R S (AddMonoidAlgebra R M)
  let P : Type := TensorProduct R SM SuperPoly
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  letI : Ring SM := Algebra.TensorProduct.instRing
  letI : Algebra R SM := Algebra.TensorProduct.instAlgebra
  letI : Ring P := Algebra.TensorProduct.instRing
  letI : Algebra R P := Algebra.TensorProduct.instAlgebra
  let H := CountableSuperPolynomialAlgebra.homogeneousComponent R d
  let parityB (p : ZMod 2) : Submodule R SuperPoly := ⨆ w : ℤ, H (w, p)
  let GBw (w : ℤ) : Submodule R SuperPoly := ⨆ p : ZMod 2, H (w, p)
  -- Step 1: Unpack parity splitting, multiplicativity, Koszul sign rule and generator degrees on `SuperPoly`.
  obtain ⟨πB, hπB_add, hπB_idem, hπB_mem_parityB, hπB_of_mem_parityB, hπB_GB, hπB_JB,
    hparityB_one, hparityB_mul, hparityB_comm, hnatBulk_mem_H⟩ := superPoly_parity_split (R := R) d
  -- Step 2: Lift `πB` to `πP = id ⊗ πB` on `P = SM ⊗ SuperPoly` and identify `parity p`.
  let πP (p : ZMod 2) : P →ₗ[R] P := TensorProduct.map (LinearMap.id : SM →ₗ[R] SM) (πB p)
  have hπP_add : ∀ x : P, πP 0 x + πP 1 x = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul sm b =>
      have h0 : πP 0 (sm ⊗ₜ[R] b) = sm ⊗ₜ[R] (πB 0 b) :=
        TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB 0) sm b
      have h1 : πP 1 (sm ⊗ₜ[R] b) = sm ⊗ₜ[R] (πB 1 b) :=
        TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB 1) sm b
      rw [h0, h1]
      exact (TensorProduct.tmul_add sm (πB 0 b) (πB 1 b)).symm.trans
        (congrArg (sm ⊗ₜ[R] ·) (hπB_add b))
    | add x y ihx ihy =>
      rw [map_add, map_add]
      calc (πP 0 x + πP 0 y) + (πP 1 x + πP 1 y)
          = (πP 0 x + πP 1 x) + (πP 0 y + πP 1 y) := by abel
        _ = x + y := by rw [ihx, ihy]
  have hπP_idem : ∀ (p₁ p₂ : ZMod 2) (x : P),
      πP p₁ (πP p₂ x) = if p₁ = p₂ then πP p₁ x else 0 := by
    intro p₁ p₂ x
    induction x using TensorProduct.inductionOn with
    | tmul sm b =>
      have h2 : πP p₂ (sm ⊗ₜ[R] b) = sm ⊗ₜ[R] (πB p₂ b) :=
        TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB p₂) sm b
      have h12 : πP p₁ (sm ⊗ₜ[R] (πB p₂ b)) = sm ⊗ₜ[R] (πB p₁ (πB p₂ b)) :=
        TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB p₁) sm (πB p₂ b)
      have h1 : πP p₁ (sm ⊗ₜ[R] b) = sm ⊗ₜ[R] (πB p₁ b) :=
        TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB p₁) sm b
      rw [h2, h12, hπB_idem, h1]
      split_ifs
      · rfl
      · exact TensorProduct.tmul_zero _ _
    | add x y ihx ihy =>
      rw [map_add, map_add, ihx, ihy]
      split_ifs
      · exact (map_add (πP p₁) x y).symm
      · exact add_zero 0
  let Sp (p : ZMod 2) : Submodule R P :=
    Submodule.span R {x : P | ∃ (s : S) (m : AddMonoidAlgebra R M), ∃ b ∈ parityB p,
      x = (s ⊗ₜ[R] m) ⊗ₜ[R] b}
  have hparity_eq_Sp : ∀ p : ZMod 2, parity p = Sp p := by
    intro p
    let f := bulkSuperParityEquiv R d
    let Φ := TensorProduct.congr (LinearEquiv.refl R SM) f
    apply le_antisymm
    · intro x hx
      have hΦx : Φ x ∈ coneBulkPureTensorSpan R S M d ⊤ ((parityB p).map f.toLinearMap) := hx
      have hpred : ∀ y ∈ coneBulkPureTensorSpan R S M d ⊤ ((parityB p).map f.toLinearMap),
          Φ.symm y ∈ Sp p := by
        intro y hy
        refine Submodule.span_induction (p := fun z _ => Φ.symm z ∈ Sp p) ?_
          (by rw [map_zero]; exact (Sp p).zero_mem)
          (fun a b _ _ ha hb => by rw [map_add]; exact (Sp p).add_mem ha hb)
          (fun r a _ ha => by rw [map_smul]; exact (Sp p).smul_mem r ha) hy
        rintro _ ⟨s, -, m, _, ⟨b, hb, rfl⟩, rfl⟩
        have hsymm : Φ.symm ((s ⊗ₜ[R] m) ⊗ₜ[R] f.toLinearMap b) = (s ⊗ₜ[R] m) ⊗ₜ[R] b := by
          simp [Φ, f]
        rw [hsymm]
        exact Submodule.subset_span ⟨s, m, b, hb, rfl⟩
      simpa using hpred (Φ x) hΦx
    · rw [Submodule.span_le]
      rintro _ ⟨s, m, b, hb, rfl⟩
      change Φ ((s ⊗ₜ[R] m) ⊗ₜ[R] b) ∈
        coneBulkPureTensorSpan R S M d ⊤ ((parityB p).map f.toLinearMap)
      have hfwd : Φ ((s ⊗ₜ[R] m) ⊗ₜ[R] b) = (s ⊗ₜ[R] m) ⊗ₜ[R] f b := rfl
      rw [hfwd]
      exact Submodule.subset_span ⟨s, trivial, m, f b, ⟨b, hb, rfl⟩, rfl⟩
  have hπP_mem_Sp : ∀ (p : ZMod 2) (x : P), πP p x ∈ Sp p := by
    intro p x
    induction x using TensorProduct.inductionOn with
    | tmul sm b =>
      induction sm using TensorProduct.inductionOn with
      | tmul s m =>
        have htm : πP p ((s ⊗ₜ[R] m) ⊗ₜ[R] b) = (s ⊗ₜ[R] m) ⊗ₜ[R] (πB p b) :=
          TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB p) (s ⊗ₜ[R] m) b
        rw [htm]
        exact Submodule.subset_span ⟨s, m, πB p b, hπB_mem_parityB p b, rfl⟩
      | add sm₁ sm₂ ih₁ ih₂ =>
        rw [TensorProduct.add_tmul, map_add]
        exact (Sp p).add_mem ih₁ ih₂
    | add x y ihx ihy => rw [map_add]; exact (Sp p).add_mem ihx ihy
  have hπP_parity : ∀ (p : ZMod 2) (x : P), x ∈ parity p ↔ πP p x = x := by
    intro p x
    rw [hparity_eq_Sp]
    constructor
    · intro hx
      refine Submodule.span_induction (p := fun y _ => πP p y = y) ?_ (map_zero _)
        (fun a b _ _ ha hb => by rw [map_add, ha, hb])
        (fun r a _ ha => by rw [map_smul, ha]) hx
      rintro _ ⟨s, m, b, hb, rfl⟩
      exact (TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB p) (s ⊗ₜ[R] m) b).trans
        (by rw [LinearMap.id_apply, hπB_of_mem_parityB p b hb])
    · intro hx
      rw [← hx]
      exact hπP_mem_Sp p x
  -- Step 3: `πP p` preserves `data.grading w` and `data.J n`.
  obtain ⟨hS_int, hgrading_eq⟩ := data.grading_eq
  let GS_ig : TauCeti.InternalGrading R S ℤ := ⟨GS, hS_int⟩
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let GB : TauCeti.InternalGrading R SuperPoly ℤ :=
    ⟨GBw, (superPolyBulkFiltration R d).2.1⟩
  let GSM : TauCeti.InternalGrading R SM ℤ := TauCeti.InternalGrading.tensorProduct GS_ig GM
  have hπP_G : ∀ (p : ZMod 2) (w : ℤ) (x : data.grading w), πP p (x : P) ∈ data.grading w := by
    intro p w x
    rcases x with ⟨x, hx⟩
    dsimp only
    rw [hgrading_eq] at hx ⊢
    refine GSM.tensorProduct_piece_le_of_add_eq GB
      (C := ((GSM.tensorProduct GB).piece w).comap (πP p)) ?_ hx
    intro u v huv sm hsm b hb
    change πP p (sm ⊗ₜ[R] b) ∈ (GSM.tensorProduct GB).piece w
    have htm : πP p (sm ⊗ₜ[R] b) = sm ⊗ₜ[R] (πB p b) :=
      TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB p) sm b
    rw [htm, ← huv]
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm (hπB_GB p v b hb)
  have hπP_J : ∀ (p : ZMod 2) (n : ℕ) (x : P), x ∈ data.J n → πP p x ∈ data.J n := by
    intro p n x hx
    have hJn := data.J_eq n
    have hx' : x ∈ (data.J n).restrictScalars R := hx
    change πP p x ∈ (data.J n).restrictScalars R
    rw [hJn] at hx' ⊢
    refine Submodule.span_induction
      (p := fun y _ => πP p y ∈ Submodule.span R _) ?_
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx'
    rintro _ ⟨s, m, b, rfl, hm | hb⟩
    · have htm : πP p ((s ⊗ₜ[R] m) ⊗ₜ[R] b) = (s ⊗ₜ[R] m) ⊗ₜ[R] (πB p b) :=
        TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB p) (s ⊗ₜ[R] m) b
      rw [htm]
      exact Submodule.subset_span ⟨s, m, πB p b, rfl, Or.inl hm⟩
    · have htm : πP p ((s ⊗ₜ[R] m) ⊗ₜ[R] b) = (s ⊗ₜ[R] m) ⊗ₜ[R] (πB p b) :=
        TensorProduct.map_tmul (LinearMap.id : SM →ₗ[R] SM) (πB p) (s ⊗ₜ[R] m) b
      rw [htm]
      exact Submodule.subset_span ⟨s, m, πB p b, rfl, Or.inr (hπB_JB p n b hb)⟩
  -- Step 4: Scalar image, multiplicativity, and Koszul sign rule on `parity`.
  have hparity_alg : ∀ r : R, algebraMap R P r ∈ parity 0 := by
    intro r
    rw [hparity_eq_Sp]
    have halg : algebraMap R P r =
        ((algebraMap R S r) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly) := rfl
    rw [halg]
    exact Submodule.subset_span ⟨algebraMap R S r, 1, 1, hparityB_one, rfl⟩
  have hparity_mul : ∀ (p₁ p₂ : ZMod 2) (x y : P),
      x ∈ parity p₁ → y ∈ parity p₂ → x * y ∈ parity (p₁ + p₂) := by
    intro p₁ p₂ x y hx hy
    rw [hparity_eq_Sp] at hx hy ⊢
    refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ Sp (p₁ + p₂))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨s₁, m₁, b₁, hb₁, rfl⟩ ⟨s₂, m₂, b₂, hb₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.subset_span ⟨s₁ * s₂, m₁ * m₂, b₁ * b₂, hparityB_mul p₁ p₂ hb₁ hb₂, rfl⟩
    · intro a _; rw [zero_mul]; exact (Sp _).zero_mem
    · intro a _; rw [mul_zero]; exact (Sp _).zero_mem
    · intro a b c _ _ _ ha hb; rw [add_mul]; exact (Sp _).add_mem ha hb
    · intro a b c _ _ _ hb hc; rw [mul_add]; exact (Sp _).add_mem hb hc
    · intro r a b _ _ h; rw [smul_mul_assoc]; exact (Sp _).smul_mem r h
    · intro r a b _ _ h; rw [mul_smul_comm]; exact (Sp _).smul_mem r h
  have hparity_comm : ∀ (p₁ p₂ : ZMod 2) (x y : P),
      x ∈ parity p₁ → y ∈ parity p₂ →
        x * y = if p₁ = 1 ∧ p₂ = 1 then -(y * x) else y * x := by
    intro p₁ p₂ x y hx hy
    rw [hparity_eq_Sp] at hx hy
    refine Submodule.span_induction₂
      (p := fun a b _ _ => a * b = if p₁ = 1 ∧ p₂ = 1 then -(b * a) else b * a)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨s₁, m₁, b₁, hb₁, rfl⟩ ⟨s₂, m₂, b₂, hb₂, rfl⟩
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have hcommB := hparityB_comm p₁ p₂ hb₁ hb₂
      have hs : s₁ * s₂ = s₂ * s₁ := mul_comm s₁ s₂
      have hm : m₁ * m₂ = m₂ * m₁ := mul_comm m₁ m₂
      rw [hs, hm, hcommB]
      split_ifs <;> simp [TensorProduct.tmul_neg]
    · intro a _; simp
    · intro a _; simp
    · intro a b c _ _ _ ha hb
      split_ifs at ha hb ⊢ <;> simp only [add_mul, mul_add, ha, hb, neg_add]
    · intro a b c _ _ _ hb hc
      split_ifs at hb hc ⊢ <;> simp only [add_mul, mul_add, hb, hc, neg_add]
    · intro r a b _ _ h
      split_ifs at h ⊢ <;> simp only [smul_mul_assoc, mul_smul_comm, h, smul_neg]
    · intro r a b _ _ h
      split_ifs at h ⊢ <;> simp only [smul_mul_assoc, mul_smul_comm, h, smul_neg]
  -- Step 5: Bulk generator `(1 ⊗ 1) ⊗ natBulkGenerator R d k` lies in `data.grading (2 - d k)` and `parity (d k)`.
  have hbulk_deg : ∀ k : {a : ℕ // 0 < a},
      (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) ∈
          data.grading (2 - (d k : ℤ)) ∧
      (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) ∈
          parity (d k : ZMod 2) := by
    intro k
    have hkH := hnatBulk_mem_H k
    have hkGB : natBulkGenerator R d k ∈ GB.piece (2 - (d k : ℤ)) :=
      (le_iSup (fun p : ZMod 2 => H (2 - (d k : ℤ), p)) (d k : ZMod 2)) hkH
    have hkPar : natBulkGenerator R d k ∈ parityB (d k : ZMod 2) :=
      (le_iSup (fun w : ℤ => H (w, (d k : ZMod 2))) (2 - (d k : ℤ))) hkH
    refine ⟨?_, ?_⟩
    · -- Decompose `1 : S` using `hS_int`; the `w ≠ 0` terms vanish in `P` because `1_P ∈ data.grading 0`.
      let eS : (⨁ w : ℤ, ↥(GS w)) ≃ₗ[R] S :=
        LinearEquiv.ofBijective (DirectSum.coeLinearMap GS) hS_int
      let d1 : ⨁ w : ℤ, ↥(GS w) := eS.symm (1 : S)
      have h1S : (1 : S) = ∑ w ∈ d1.support, (d1 w : S) := by
        conv_lhs => rw [← eS.apply_symm_apply (1 : S)]
        change DirectSum.coeLinearMap GS d1 = _
        rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
      have hGM_one : (1 : AddMonoidAlgebra R M) ∈ GM.piece 0 :=
        SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R degM)
      have hGB_one : (1 : SuperPoly) ∈ GB.piece 0 := (superPolyBulkFiltration R d).2.2.1
      have hterm_mem : ∀ w : ℤ,
          (((d1 w : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)) ∈ data.grading w := by
        intro w
        rw [hgrading_eq]
        have hsm : ((d1 w : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ∈ GSM.piece w := by
          simpa using TauCeti.InternalGrading.tmul_mem_tensorProduct GS_ig GM (d1 w).2 hGM_one
        simpa using TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm hGB_one
      have h1P_mem : (1 : P) ∈ data.grading 0 := data.quotData.one_mem
      have h1P_sum : (1 : P) = ∑ w ∈ d1.support,
          (((d1 w : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)) := by
        have h1P : (1 : P) = ((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly) := rfl
        rw [h1P, h1S, TensorProduct.sum_tmul, TensorProduct.sum_tmul]
      have hds_zero : ∀ {M' : Type} [AddCommMonoid M'] [Module R M']
          (G' : ℤ → Submodule R M') (_ : DirectSum.IsInternal G')
          (s : Finset ℤ) (f : ℤ → M') (_ : ∀ u, f u ∈ G' u)
          (_ : (∑ u ∈ s, f u) ∈ G' 0) (w : ℤ), w ∈ s → w ≠ 0 → f w = 0 := by
        intro M' _ _ G' hG' s f hf hsum w hw hw0
        let sSum : ⨁ u : ℤ, ↥(G' u) := ∑ u ∈ s, DirectSum.of (fun i => ↥(G' i)) u ⟨f u, hf u⟩
        let sZero : ⨁ u : ℤ, ↥(G' u) := DirectSum.of (fun i => ↥(G' i)) 0 ⟨∑ u ∈ s, f u, hsum⟩
        have hcoe : DirectSum.coeAddMonoidHom G' sSum = DirectSum.coeAddMonoidHom G' sZero := by
          simp only [sSum, sZero, map_sum, DirectSum.coeAddMonoidHom_of]
        have heq := congrArg (fun g : ⨁ u : ℤ, ↥(G' u) => (g w : M')) (hG'.1 hcoe)
        have hL : (sSum w : M') = f w := by
          dsimp only [sSum]
          rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single w]
          · rw [DirectSum.of_eq_same]
          · intro u _ huw; rw [DirectSum.of_eq_of_ne u w _ huw.symm]
          · intro hw'; exact (hw' hw).elim
        have hR : (sZero w : M') = 0 := by
          dsimp only [sZero]
          rw [DirectSum.of_eq_of_ne 0 w _ hw0]; rfl
        exact hL.symm.trans (heq.trans hR)
      have hzero_ne : ∀ w ∈ d1.support, w ≠ 0 →
          (((d1 w : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)) = 0 :=
        fun w hw hw0 => hds_zero data.grading data.quotData.internal d1.support
          (fun u => ((d1 u : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly))
          hterm_mem (h1P_sum ▸ h1P_mem) w hw hw0
      have hbk_eq : (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) =
          ∑ w ∈ d1.support,
            (((d1 w : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) := by
        rw [h1S, TensorProduct.sum_tmul, TensorProduct.sum_tmul]
      rw [hbk_eq]
      refine Submodule.sum_mem _ fun w hw => ?_
      by_cases hw0 : w = 0
      · subst hw0
        rw [hgrading_eq]
        have hsm : ((d1 0 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ∈ GSM.piece 0 := by
          simpa using TauCeti.InternalGrading.tmul_mem_tensorProduct GS_ig GM (d1 0).2 hGM_one
        simpa using TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm hkGB
      · have hmul0 :
            (((d1 w : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) =
            (((d1 w : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)) *
            (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            mul_one, one_mul, one_mul]
        rw [hmul0, hzero_ne w hw hw0, zero_mul]
        exact (data.grading _).zero_mem
    · rw [hparity_eq_Sp]
      exact Submodule.subset_span ⟨1, 1, natBulkGenerator R d k, hkPar, rfl⟩
  exact ⟨⟨πP, hπP_add, hπP_idem, hπP_parity, hπP_G, hπP_J, hparity_alg, hparity_mul,
    hparity_comm⟩, hbulk_deg⟩

end HodgeAtoms.BlowupCoefficientRings

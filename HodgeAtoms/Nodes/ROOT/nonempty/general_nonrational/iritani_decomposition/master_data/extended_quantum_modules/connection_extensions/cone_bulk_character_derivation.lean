module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_character_raw_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.completion_derivation_transport

public section

open scoped TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- The continuous curve-character derivation on the general cone completion. -/
@[blueprint "cone_bulk_character_derivation"]
theorem coneBulkCharacterDerivation
    (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S]
    (GS : ℤ → Submodule R S)
    (hS_int : DirectSum.IsInternal GS)
    (hS_one : (1 : S) ∈ GS 0)
    (hS_mul : ∀ u v (x : GS u) (y : GS v), (x : S) * (y : S) ∈ GS (u + v))
    (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {a : ℕ // 0 < a} → ℕ) (χ : M →+ R)
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (hdata : data = coneBulkGradedCompletion R S GS hS_int hS_one hS_mul
      M degM wt hwt d)
    (qdata : _) (hqdata : qdata = data.quotData) :
    let C := degreewiseBulkCoordinateCompletion qdata
    let can := degreewiseCompletionCanonicalMap qdata
    let s₀ (s : S) : C := can ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] 1)
    let Q₀ (c : M) : C :=
      can (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] 1)
    let b₀ (i : {a : ℕ // 0 < a}) : C :=
      can (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
        natBulkGenerator R d i)
    ∀ (A : AlgCat R) (hA : A = C),
      let lift : C → A := (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
      letI : TopologicalSpace A :=
        (congrArg (fun B : AlgCat R => TopologicalSpace B) hA).symm.mp
          (degreewiseCompletionTopology qdata)
      ∃ (D : A →ₗ[R] A),
        Continuous D ∧ D 1 = 0 ∧
        (∀ f g, D (f * g) = D f * g + f * D g) ∧
        (∀ s : S, D (lift (s₀ s)) = 0) ∧
        (∀ c, D (lift (Q₀ c)) = χ c • lift (Q₀ c)) ∧
        (∀ i, D (lift (b₀ i)) = 0) := by
  classical
  subst qdata
  let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
  let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
  let SuperPoly : Type :=
    TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
  let SM : Type := TensorProduct R S (AddMonoidAlgebra R M)
  let P : Type := TensorProduct R SM SuperPoly
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  letI : Ring SM := Algebra.TensorProduct.instRing
  letI : Algebra R SM := Algebra.TensorProduct.instAlgebra
  letI : Ring P := Algebra.TensorProduct.instRing
  letI : Algebra R P := Algebra.TensorProduct.instAlgebra
  let f : P →ₗ[R] P := coneBulkCharacterRaw R S M d χ
  obtain ⟨hf_one, hf_mul, hf_s, hf_Q, hf_b⟩ :=
    coneBulkCharacterRaw_derivation R S M d χ
  have hweight_supported : ∀ (T : Set M) (m : AddMonoidAlgebra R M),
      m ∈ AddMonoidAlgebra.supported R R T →
      ((AddMonoidAlgebra.weightDerivation χ :
        AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M) m) ∈
        AddMonoidAlgebra.supported R R T := by
    intro T m hm
    rw [AddMonoidAlgebra.mem_supported'] at hm ⊢
    intro c hc
    rw [show ((AddMonoidAlgebra.weightDerivation χ :
        AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M) m) =
        AddMonoidAlgebra.weightDerivation χ m from rfl,
      AddMonoidAlgebra.coeff_weightDerivation, hm c hc, mul_zero]
  have hf_apply : ∀ (s : S) (m : AddMonoidAlgebra R M) (b : SuperPoly),
      f ((s ⊗ₜ[R] m) ⊗ₜ[R] b) =
        (s ⊗ₜ[R] ((AddMonoidAlgebra.weightDerivation χ :
          AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M) m)) ⊗ₜ[R] b := by
    intro s m b
    show coneBulkCharacterRaw R S M d χ ((s ⊗ₜ[R] m) ⊗ₜ[R] b) = _
    rw [coneBulkCharacterRaw_eq]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  have hf_grad : ∀ w x, x ∈ data.grading w → f x ∈ data.grading w := by
    intro w x hx
    obtain ⟨hS_int', hgrad_eq⟩ := data.grading_eq
    rw [hgrad_eq] at hx ⊢
    let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let GB : TauCeti.InternalGrading R SuperPoly ℤ :=
      ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p),
        (superPolyBulkFiltration R d).2.1⟩
    let GS_ig : TauCeti.InternalGrading R S ℤ := ⟨GS, hS_int'⟩
    let GSM := TauCeti.InternalGrading.tensorProduct GS_ig GM
    refine GSM.tensorProduct_piece_le_of_add_eq GB
      (C := ((GSM.tensorProduct GB).piece w).comap f)
      (fun u₁ u₂ hu sm hsm b hb => ?_) hx
    refine GS_ig.tensorProduct_piece_le_of_add_eq GM
      (C := ((GSM.tensorProduct GB).piece w).comap
        (f.comp ((TensorProduct.mk R SM SuperPoly).flip b)))
      (fun v₁ v₂ hv s hs m hm => ?_) hsm
    change f ((s ⊗ₜ[R] m) ⊗ₜ[R] b) ∈ (GSM.tensorProduct GB).piece w
    rw [hf_apply, ← hu]
    refine TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB ?_ hb
    rw [← hv]
    refine TauCeti.InternalGrading.tmul_mem_tensorProduct GS_ig GM hs ?_
    have hm' : m ∈ AddMonoidAlgebra.supported R R (degM ⁻¹' {v₂}) := hm
    exact hweight_supported (degM ⁻¹' {v₂}) m hm'
  have hf_J : ∀ n x, x ∈ data.J n → f x ∈ data.J n := by
    intro n x hx
    change x ∈ (data.J n).restrictScalars R at hx
    change f x ∈ (data.J n).restrictScalars R
    rw [data.J_eq n] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hxmem =>
      obtain ⟨s, m, b, rfl, hmb⟩ := hxmem
      refine Submodule.subset_span ⟨s,
        (AddMonoidAlgebra.weightDerivation χ :
          AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M) m, b, ?_, ?_⟩
      · rw [hf_apply]
      · cases hmb with
        | inl hm => exact Or.inl (hweight_supported _ m hm)
        | inr hb => exact Or.inr hb
    | zero =>
      exact @Eq.subst _ (fun y => y ∈ Submodule.span R _) _ _
        (map_zero f).symm (Submodule.zero_mem _)
    | add u v _ _ hu hv =>
      exact (map_add f u v) ▸ Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      exact (map_smul f c u) ▸ Submodule.smul_mem _ c hu
  obtain ⟨Z, hZcont, hZ1, hZleib, hZcan⟩ :=
    liftQuotientCompletionMap_spec data.quotData f hf_grad hf_J
  show ∀ (A : AlgCat R) (hA : A = degreewiseBulkCoordinateCompletion data.quotData),
    let lift : degreewiseBulkCoordinateCompletion data.quotData → A :=
      (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
    letI : TopologicalSpace A :=
      (congrArg (fun B : AlgCat R => TopologicalSpace B) hA).symm.mp
        (degreewiseCompletionTopology data.quotData)
    ∃ (D : A →ₗ[R] A),
      Continuous D ∧ D 1 = 0 ∧
      (∀ f g, D (f * g) = D f * g + f * D g) ∧
      (∀ s : S, D (lift (degreewiseCompletionCanonicalMap data.quotData
        ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)))) = 0) ∧
      (∀ c, D (lift (degreewiseCompletionCanonicalMap data.quotData
        (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
          (1 : SuperPoly)))) =
        χ c • lift (degreewiseCompletionCanonicalMap data.quotData
          (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
            (1 : SuperPoly)))) ∧
      (∀ i, D (lift (degreewiseCompletionCanonicalMap data.quotData
        (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          natBulkGenerator R d i))) = 0)
  intro A hA
  have hlift_can_zero :
      (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
        (degreewiseCompletionCanonicalMap data.quotData (0 : P)) = 0 := by
    cases hA
    exact map_zero _
  have hlift_can_smul : ∀ (r : R) (x : P),
      (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
        (degreewiseCompletionCanonicalMap data.quotData (r • x)) =
        r • (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
          (degreewiseCompletionCanonicalMap data.quotData x) := by
    intro r x
    cases hA
    exact map_smul _ r x
  have hZcan0 :
      Z (degreewiseCompletionCanonicalMap data.quotData
        (0 : TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
          SuperPoly)) =
        degreewiseCompletionCanonicalMap data.quotData
          (0 : TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
            SuperPoly) := by
    rw [hZcan, map_zero, map_zero]
  obtain ⟨D, hDcont, hD1, hDleib, hDeq, -, -, -⟩ :=
    completionDerivation_transport hA
      (degreewiseCompletionTopology data.quotData)
      Z hZcont (hZ1 hf_one) (hZleib hf_mul)
      (degreewiseCompletionCanonicalMap data.quotData
        (0 : TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
          SuperPoly))
      (fun _ : Empty => degreewiseCompletionCanonicalMap data.quotData
        (0 : TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
          SuperPoly))
      (fun _ : Empty => degreewiseCompletionCanonicalMap data.quotData
        (0 : TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M))
          SuperPoly))
      hZcan0 (fun _ => hZcan0.trans (map_zero _))
        (fun _ => hZcan0.trans (map_zero _))
  refine ⟨D, hDcont, hD1, hDleib, ?_, ?_, ?_⟩
  · intro s
    rw [hDeq]
    show (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
        (Z (degreewiseCompletionCanonicalMap data.quotData
          ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)))) = 0
    rw [hZcan,
      show f ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)) = 0
        from hf_s s]
    exact hlift_can_zero
  · intro c
    rw [hDeq]
    show (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
        (Z (degreewiseCompletionCanonicalMap data.quotData
          (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
            (1 : SuperPoly)))) =
      χ c • (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
        (degreewiseCompletionCanonicalMap data.quotData
          (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
            (1 : SuperPoly)))
    rw [hZcan,
      show f (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
          (1 : SuperPoly)) =
        χ c • (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
          (1 : SuperPoly)) from hf_Q c,
      hlift_can_smul]
  · intro i
    rw [hDeq]
    show (congrArg (fun B : AlgCat R => (B : Type)) hA).symm.mp
        (Z (degreewiseCompletionCanonicalMap data.quotData
          (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
            natBulkGenerator R d i))) = 0
    rw [hZcan,
      show f (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          natBulkGenerator R d i) = 0 from hf_b i]
    exact hlift_can_zero

end HodgeAtoms

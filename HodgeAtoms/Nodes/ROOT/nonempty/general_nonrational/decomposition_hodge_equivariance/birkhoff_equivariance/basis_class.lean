module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.dec.components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
import TauCeti.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.LinearAlgebra.Basis.Pi
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- A direct sum of bases is a basis indexed by the sigma type of the component index types. -/
theorem directSum_basis_of (Iota : ℕ → Type) (M : ℕ → Type)
    [∀ q, AddCommGroup (M q)] [∀ q, Module ℂ (M q)]
    (b : ∀ q, Module.Basis (Iota q) ℂ (M q)) :
    ∃ B : Module.Basis (Σ q, Iota q) ℂ (DirectSum ℕ M),
      ∀ i, B i = DirectSum.of M i.1 (b i.1 i.2) := by
  classical
  refine ⟨DFinsupp.basis b, fun i => ?_⟩
  rw [DFinsupp.basis_apply (R := ℂ) b i]
  exact (DirectSum.single_eq_lof ℂ i.1 (b i.1 i.2)).trans
    (DirectSum.lof_eq_of ℂ ℕ M i.1 (b i.1 i.2))

/-- A basis of the tensor product of a split direct sum, assembled from bases of the two
factors after scalar extension to the complex numbers. -/
theorem splitBasis
    {IX : Type} {ιZ : ℕ → Type} {m : ℕ}
    (VX VZ VB : Type)
    [AddCommGroup VX] [Module ℚ VX]
    [AddCommGroup VZ] [Module ℚ VZ]
    [AddCommGroup VB] [Module ℚ VB]
    (dec : (VX × (Fin m → VZ)) →ₗ[ℚ] VB) (hdec : Function.Bijective dec)
    (BX : Module.Basis IX ℂ (ℂ ⊗[ℚ] VX))
    (BZ : Module.Basis (Σ q, ιZ q) ℂ (ℂ ⊗[ℚ] VZ))
    [Finite (Σ q, ιZ q)] :
    ∃ B : Module.Basis (IX ⊕ (Σ q, Fin m × ιZ q)) ℂ (ℂ ⊗[ℚ] VB),
      (∀ i, B (Sum.inl i) =
        (dec ∘ₗ LinearMap.inl ℚ VX (Fin m → VZ)).baseChange ℂ (BX i)) ∧
      (∀ (q : ℕ) (l : Fin m) (j : ιZ q),
        B (Sum.inr ⟨q, l, j⟩) =
          (dec ∘ₗ LinearMap.inr ℚ VX (Fin m → VZ) ∘ₗ
            LinearMap.single ℚ (fun _ : Fin m => VZ) l).baseChange ℂ (BZ ⟨q, j⟩)) := by
  classical
  have hbc : ∀ {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
      [Module ℚ M] [Module ℚ N] [Module ℚ P]
      (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] P) (u : ℂ ⊗[ℚ] M),
      g.baseChange ℂ (f.baseChange ℂ u) = (g ∘ₗ f).baseChange ℂ u := by
    intro M N P _ _ _ _ _ _ f g u
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  let A := VX × (Fin m → VZ)
  let decEquivA : A ≃ₗ[ℚ] VB := LinearEquiv.ofBijective dec hdec
  have hdecEqA : decEquivA.toLinearMap = dec := rfl
  let step1 : (ℂ ⊗[ℚ] A) ≃ₗ[ℂ] ((ℂ ⊗[ℚ] VX) × (ℂ ⊗[ℚ] (Fin m → VZ))) :=
    TensorProduct.prodRight ℚ ℂ ℂ VX (Fin m → VZ)
  let ePi : (ℂ ⊗[ℚ] (∀ _ : Fin m, VZ)) ≃ₗ[ℂ] ∀ _ : Fin m, ℂ ⊗[ℚ] VZ :=
    TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => VZ)
  let splitA : ((ℂ ⊗[ℚ] VX) × (∀ _ : Fin m, ℂ ⊗[ℚ] VZ)) ≃ₗ[ℂ] ℂ ⊗[ℚ] A :=
    (LinearEquiv.prodCongr (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] VX)) ePi.symm).trans step1.symm
  let decC : (ℂ ⊗[ℚ] A) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VB) := decEquivA.baseChange ℚ ℂ A VB
  let srcVbEquiv : ((ℂ ⊗[ℚ] VX) × (∀ _ : Fin m, ℂ ⊗[ℚ] VZ)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VB) :=
    splitA.trans decC
  have hinl_prod : ∀ u : ℂ ⊗[ℚ] VX,
      step1 ((LinearMap.inl ℚ VX (Fin m → VZ)).baseChange ℂ u) = (u, 0) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul c a =>
        show (TensorProduct.prodRight ℚ ℂ ℂ VX (Fin m → VZ))
          ((LinearMap.inl ℚ VX (Fin m → VZ)).baseChange ℂ (c ⊗ₜ[ℚ] a)) = (c ⊗ₜ[ℚ] a, 0)
        simp [LinearMap.baseChange_tmul, LinearMap.inl_apply, TensorProduct.prodRight_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hinr_prod : ∀ u : ℂ ⊗[ℚ] (Fin m → VZ),
      step1 ((LinearMap.inr ℚ VX (Fin m → VZ)).baseChange ℂ u) = (0, u) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul c a =>
        show (TensorProduct.prodRight ℚ ℂ ℂ VX (Fin m → VZ))
          ((LinearMap.inr ℚ VX (Fin m → VZ)).baseChange ℂ (c ⊗ₜ[ℚ] a)) = (0, c ⊗ₜ[ℚ] a)
        simp [LinearMap.baseChange_tmul, LinearMap.inr_apply, TensorProduct.prodRight_tmul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hsingle_piRight_symm : ∀ (l : Fin m) (y₀ : ℂ ⊗[ℚ] VZ),
      ePi.symm (Pi.single l y₀) =
        (LinearMap.single ℚ (fun _ : Fin m => VZ) l).baseChange ℂ y₀ := by
    intro l y₀
    induction y₀ using TensorProduct.inductionOn with
    | tmul c a =>
        show (TensorProduct.piRight ℚ ℂ ℂ (fun _ : Fin m => VZ)).symm
          (Pi.single l (c ⊗ₜ[ℚ] a)) =
            (LinearMap.single ℚ (fun _ : Fin m => VZ) l).baseChange ℂ (c ⊗ₜ[ℚ] a)
        simp [TensorProduct.piRight_symm_single, LinearMap.baseChange_tmul, LinearMap.single_apply]
    | add x y hx hy => rw [Pi.single_add, map_add, map_add, hx, hy]
  have hsplit_inl : ∀ x : ℂ ⊗[ℚ] VX,
      splitA (x, 0) = (LinearMap.inl ℚ VX (Fin m → VZ)).baseChange ℂ x := by
    intro x
    have h1 : (LinearEquiv.prodCongr (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] VX)) ePi.symm) (x, 0) =
        (x, 0) := by
      rw [LinearEquiv.prodCongr_apply]
      exact Prod.ext rfl (map_zero ePi.symm)
    show step1.symm ((LinearEquiv.prodCongr (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] VX)) ePi.symm)
      (x, 0)) = _
    rw [h1, LinearEquiv.symm_apply_eq]
    exact (hinl_prod x).symm
  have hsplit_inr : ∀ (l : Fin m) (y₀ : ℂ ⊗[ℚ] VZ),
      splitA (0, Pi.single l y₀) = (LinearMap.inr ℚ VX (Fin m → VZ) ∘ₗ
        LinearMap.single ℚ (fun _ : Fin m => VZ) l).baseChange ℂ y₀ := by
    intro l y₀
    have h1 : (LinearEquiv.prodCongr (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] VX)) ePi.symm)
        (0, Pi.single l y₀) =
        (0, (LinearMap.single ℚ (fun _ : Fin m => VZ) l).baseChange ℂ y₀) := by
      rw [LinearEquiv.prodCongr_apply, hsingle_piRight_symm]
      exact Prod.ext rfl rfl
    show step1.symm ((LinearEquiv.prodCongr (LinearEquiv.refl ℂ (ℂ ⊗[ℚ] VX)) ePi.symm)
      (0, Pi.single l y₀)) = _
    rw [h1, LinearEquiv.symm_apply_eq, LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact (hinr_prod _).symm
  let σZ : Fin m × (Σ q, ιZ q) ≃ (Σ q, Fin m × ιZ q) :=
    { toFun := fun p => ⟨p.2.1, p.1, p.2.2⟩
      invFun := fun p => (p.2.1, ⟨p.1, p.2.2⟩)
      left_inv := fun p => by rcases p with ⟨l, ⟨d, i⟩⟩; rfl
      right_inv := fun p => by rcases p with ⟨d, l, i⟩; rfl }
  let bSrcZ : Module.Basis (Fin m × (Σ q, ιZ q)) ℂ (∀ _ : Fin m, ℂ ⊗[ℚ] VZ) :=
    Module.Basis.ofEquivFun (BZ.piEquivFun (Fin m))
  let bSrcZ' : Module.Basis (Σ q, Fin m × ιZ q) ℂ (∀ _ : Fin m, ℂ ⊗[ℚ] VZ) :=
    bSrcZ.reindex σZ
  let bSrcD : Module.Basis (IX ⊕ (Σ q, Fin m × ιZ q)) ℂ
      ((ℂ ⊗[ℚ] VX) × (∀ _ : Fin m, ℂ ⊗[ℚ] VZ)) := BX.prod bSrcZ'
  let bVB : Module.Basis (IX ⊕ (Σ q, Fin m × ιZ q)) ℂ (ℂ ⊗[ℚ] VB) := bSrcD.map srcVbEquiv
  have hsrcZ : ∀ (l : Fin m) (i : Σ q, ιZ q), bSrcZ (l, i) = Pi.single l (BZ i) := by
    intro l i
    funext l'
    show (Module.Basis.ofEquivFun (BZ.piEquivFun (Fin m))) (l, i) l' =
      (Pi.single l (BZ i) : ∀ _ : Fin m, ℂ ⊗[ℚ] VZ) l'
    rw [Module.Basis.coe_ofEquivFun]
    by_cases hl : l' = l
    · subst hl
      rw [Pi.single_eq_same]
      show (BZ.piEquivFun (Fin m)).symm (Pi.single (l', i) 1) l' = BZ i
      apply BZ.repr.injective
      apply Finsupp.ext
      intro j
      rw [Module.Basis.repr_piEquivFun_symm_apply, Module.Basis.repr_self_apply]
      simp [Pi.single_apply, eq_comm]
    · rw [Pi.single_eq_of_ne hl]
      show (BZ.piEquivFun (Fin m)).symm (Pi.single (l, i) 1) l' = 0
      apply BZ.repr.injective
      rw [map_zero]
      apply Finsupp.ext
      intro j
      rw [Module.Basis.repr_piEquivFun_symm_apply]
      simp [Pi.single_apply, Prod.mk.injEq, hl]
  have hbSrcZ' : ∀ (d : ℕ) (l : Fin m) (j : ιZ d),
      bSrcZ' ⟨d, l, j⟩ = Pi.single l (BZ ⟨d, j⟩) := by
    intro d l j
    show (bSrcZ.reindex σZ) ⟨d, l, j⟩ = _
    rw [Module.Basis.reindex_apply]
    show bSrcZ (σZ.symm ⟨d, l, j⟩) = _
    rw [show σZ.symm ⟨d, l, j⟩ = (l, ⟨d, j⟩) from rfl, hsrcZ]
  have hb_inl : ∀ i : IX, bVB (Sum.inl i) =
      (dec ∘ₗ LinearMap.inl ℚ VX (Fin m → VZ)).baseChange ℂ (BX i) := by
    intro i
    rw [show bVB (Sum.inl i) = srcVbEquiv (bSrcD (Sum.inl i)) from
      Module.Basis.map_apply bSrcD srcVbEquiv _]
    rw [show bSrcD (Sum.inl i) = (BX i, 0) from
      Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)]
    show decC (splitA (BX i, 0)) = _
    rw [hsplit_inl]
    show (decEquivA.toLinearMap.baseChange ℂ)
      ((LinearMap.inl ℚ VX (Fin m → VZ)).baseChange ℂ (BX i)) = _
    rw [hdecEqA]
    exact hbc _ _ _
  have hb_inr : ∀ (q : ℕ) (l : Fin m) (j : ιZ q), bVB (Sum.inr ⟨q, l, j⟩) =
      (dec ∘ₗ LinearMap.inr ℚ VX (Fin m → VZ) ∘ₗ
        LinearMap.single ℚ (fun _ : Fin m => VZ) l).baseChange ℂ (BZ ⟨q, j⟩) := by
    intro q l j
    rw [show bVB (Sum.inr ⟨q, l, j⟩) = srcVbEquiv (bSrcD (Sum.inr ⟨q, l, j⟩)) from
      Module.Basis.map_apply bSrcD srcVbEquiv _]
    rw [show bSrcD (Sum.inr ⟨q, l, j⟩) = (0, bSrcZ' ⟨q, l, j⟩) from
      Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _) (Module.Basis.prod_apply_inr_snd _ _ _)]
    show decC (splitA (0, bSrcZ' ⟨q, l, j⟩)) = _
    rw [hbSrcZ', hsplit_inr]
    show (decEquivA.toLinearMap.baseChange ℂ)
      ((LinearMap.inr ℚ VX (Fin m → VZ) ∘ₗ
        LinearMap.single ℚ (fun _ : Fin m => VZ) l).baseChange ℂ (BZ ⟨q, j⟩)) = _
    rw [hdecEqA]
    exact hbc _ _ _
  exact ⟨bVB, hb_inl, hb_inr⟩

/-- A degree-preserving endomorphism of a tensor product of a direct sum acts on basis
coefficients only between equal degrees for a homogeneous basis. -/
theorem gradedAction_repr
    {K : Type} [Fintype K] [DecidableEq K]
    (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℚ (V k)]
    (b : Module.Basis K ℂ (ℂ ⊗[ℚ] DirectSum ℕ V))
    (delta : K → ℕ)
    (hb : ∀ i, b i ∈ LinearMap.range
      ((DirectSum.lof ℚ ℕ V (delta i)).baseChange ℂ))
    (phi : (ℂ ⊗[ℚ] DirectSum ℕ V) →ₗ[ℂ] (ℂ ⊗[ℚ] DirectSum ℕ V))
    (hphi : ∀ k : ℕ, (LinearMap.range
      ((DirectSum.lof ℚ ℕ V k).baseChange ℂ)).map phi =
        LinearMap.range ((DirectSum.lof ℚ ℕ V k).baseChange ℂ))
    (i j : K) (h : b.repr (phi (b i)) j ≠ 0) : delta j = delta i := by
  classical
  let M := ℂ ⊗[ℚ] DirectSum ℕ V
  let W : ℕ → Submodule ℂ M := fun k =>
    LinearMap.range ((DirectSum.lof ℚ ℕ V k).baseChange ℂ)
  let q : ℕ → M →ₗ[ℂ] M := fun k =>
    (DirectSum.lof ℚ ℕ V k ∘ₗ DirectSum.component ℚ ℕ V k).baseChange ℂ
  have hbc_apply : ∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module ℚ A] [Module ℚ B] [Module ℚ C]
      (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (u : ℂ ⊗[ℚ] A),
      g.baseChange ℂ (f.baseChange ℂ u) = (g ∘ₗ f).baseChange ℂ u := by
    intro A B C _ _ _ _ _ _ f g u
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have hq_mem : ∀ (k : ℕ) {x : M}, x ∈ W k → q k x = x := by
    intro k x hx
    obtain ⟨u, rfl⟩ := hx
    show ((DirectSum.lof ℚ ℕ V k ∘ₗ DirectSum.component ℚ ℕ V k).baseChange ℂ)
        ((DirectSum.lof ℚ ℕ V k).baseChange ℂ u) =
      (DirectSum.lof ℚ ℕ V k).baseChange ℂ u
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    rw [hbc_apply (DirectSum.lof ℚ ℕ V k) (DirectSum.component ℚ ℕ V k)]
    rw [DirectSum.component_comp_lof_same, LinearMap.baseChange_id, LinearMap.id_apply]
  have hq_ne : ∀ (k j : ℕ), j ≠ k → ∀ {x : M}, x ∈ W j → q k x = 0 := by
    intro k j hjk x hx
    obtain ⟨u, rfl⟩ := hx
    show ((DirectSum.lof ℚ ℕ V k ∘ₗ DirectSum.component ℚ ℕ V k).baseChange ℂ)
        ((DirectSum.lof ℚ ℕ V j).baseChange ℂ u) = 0
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    rw [hbc_apply (DirectSum.lof ℚ ℕ V j) (DirectSum.component ℚ ℕ V k)]
    have hcomp : DirectSum.component ℚ ℕ V k ∘ₗ DirectSum.lof ℚ ℕ V j = 0 := by
      rw [DirectSum.component_comp_lof]
      simp [hjk]
    rw [hcomp]
    simp
  have hq_basis : ∀ (k : ℕ) (j : K), q k (b j) =
      if delta j = k then b j else 0 := by
    intro k j
    by_cases hjk : delta j = k
    · rw [if_pos hjk]
      exact hq_mem k (by rw [← hjk]; exact hb j)
    · rw [if_neg hjk]
      exact hq_ne k (delta j) hjk (hb j)
  have hxW : phi (b i) ∈ W (delta i) := by
    have hmap : Submodule.map phi (W (delta i)) = W (delta i) := hphi (delta i)
    rw [← hmap]
    exact ⟨b i, hb i, rfl⟩
  have hfix : q (delta i) (phi (b i)) = phi (b i) := hq_mem (delta i) hxW
  let x := phi (b i)
  let k := delta i
  have hq_apply : q k x = ∑ j : K, b.repr x j • (if delta j = k then b j else 0) := by
    calc q k x = q k (∑ j : K, b.repr x j • b j) := by rw [b.sum_repr x]
      _ = ∑ j : K, b.repr x j • (if delta j = k then b j else 0) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hq_basis k j]
  have hrepr_q : b.repr (q k x) j = if delta j = k then b.repr x j else 0 := by
    rw [hq_apply, map_sum]
    have hterm : ∀ i : K, b.repr (b.repr x i • (if delta i = k then b i else 0)) j =
        if i = j then (if delta i = k then b.repr x i else 0) else 0 := by
      intro i
      by_cases hik : delta i = k
      · rw [if_pos hik, map_smul, b.repr_self]
        simp [Finsupp.single_apply, hik, smul_eq_mul]
      · rw [if_neg hik, smul_zero, map_zero]
        simp [hik]
    have hsum : (∑ i : K, b.repr (b.repr x i • (if delta i = k then b i else 0))) j =
        ∑ i : K, (if i = j then (if delta i = k then b.repr x i else 0) else 0) := by
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, hterm]
    rw [hsum]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact False.elim (hj (Finset.mem_univ _))
  have H : b.repr x j = b.repr (q k x) j := by
    rw [show q k x = x from hfix]
  rw [hrepr_q] at H
  by_cases hjk : delta j = k
  · exact hjk
  · rw [if_neg hjk] at H
    exact (h H).elim

/-- The inverse of the total Betti comparison sends the degree-`k` summand of ordinary complex
cohomology into the degree-`k` summand of the tensor product of rational cohomology. -/
theorem eulerBetti_symm_mem (Y : SmoothProjectiveComplexVariety) (k : ℕ)
    (x : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :
    (eulerBettiComparison Y).symm
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))).symm
        (DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint Y.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) k x)) ∈
    LinearMap.range ((DirectSum.lof ℚ ℕ
      (fun d : ℕ => (AlgebraicTopology.Singular.Cohomology ℚ
        (TopCat.of (ComplexPoint Y.over)) d : Type)) k).baseChange ℂ) := by
  classical
  let T := TopCat.of (ComplexPoint Y.over)
  let Mfam : ℕ → Type := fun d =>
    (AlgebraicTopology.Singular.Cohomology ℚ T d : Type)
  let Hfam : ℕ → Type := fun n =>
    (T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let V := DirectSum ℕ Mfam
  let E : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] DirectSum ℕ Hfam :=
    (eulerBettiComparison Y).trans (complexBettiToTauCeti T)
  let W : ℕ → Submodule ℂ (ℂ ⊗[ℚ] V) := fun d =>
    LinearMap.range ((DirectSum.lof ℚ ℕ Mfam d).baseChange ℂ)
  let Wd : ℕ → Submodule ℂ (DirectSum ℕ Hfam) := fun d =>
    LinearMap.range (DirectSum.lof ℂ ℕ Hfam d)
  let w0 : ℂ ⊗[ℚ] V :=
    (eulerBettiComparison Y).symm
      ((complexBettiToTauCeti T).symm (DirectSum.of Hfam k x))
  change w0 ∈ W k
  have hE_of_one : ∀ (d : ℕ) (y : Mfam d),
      E ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of Mfam d y) ∈ Wd d := by
    intro d y
    have h1 := complexBettiToTauCeti_eulerBettiComparison_one_tmul Y
      (J := Fin 1) (fun _ : Fin 1 => DirectSum.of Mfam d y) 0
    rw [bulkCorrelatorInsertion_eq_def] at h1
    rw [DirectSum.map_of] at h1
    have hlem : E ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of Mfam d y) =
        complexBettiToTauCeti T (eulerBettiComparison Y
          ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of Mfam d y)) := rfl
    rw [hlem, h1]
    change _ ∈ LinearMap.range (DirectSum.lof ℂ ℕ Hfam d)
    exact ⟨_, rfl⟩
  have hE_of : ∀ (d : ℕ) (y : Mfam d) (c : ℂ),
      E (c ⊗ₜ[ℚ] DirectSum.of Mfam d y) ∈ Wd d := by
    intro d y c
    have hsm : c ⊗ₜ[ℚ] DirectSum.of Mfam d y =
        c • ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of Mfam d y) :=
      TensorProduct.tmul_eq_smul_one_tmul c (DirectSum.of Mfam d y)
    rw [hsm, map_smul]
    exact (Wd d).smul_mem c (hE_of_one d y)
  have hE_W : ∀ (d : ℕ), ∀ z ∈ W d, E z ∈ Wd d := by
    intro d z hz
    obtain ⟨u, rfl⟩ := hz
    induction u using TensorProduct.inductionOn with
    | tmul c y =>
        rw [LinearMap.baseChange_tmul, DirectSum.lof_eq_of]
        exact hE_of d y c
    | add u v hu hv =>
        rw [map_add, map_add]
        exact (Wd d).add_mem hu hv
  let dR : (ℂ ⊗[ℚ] V) ≃ₗ[ℂ] DirectSum ℕ (fun d => ℂ ⊗[ℚ] Mfam d) :=
    TensorProduct.directSumRight ℚ ℂ ℂ Mfam
  have hdR_lof : ∀ (d : ℕ) (u : ℂ ⊗[ℚ] Mfam d),
      dR.symm (DirectSum.lof ℂ ℕ (fun n => ℂ ⊗[ℚ] Mfam n) d u) =
        (DirectSum.lof ℚ ℕ Mfam d).baseChange ℂ u := by
    intro d u
    induction u using TensorProduct.inductionOn with
    | tmul c y =>
        rw [LinearMap.baseChange_tmul, TensorProduct.directSumRight_symm_lof_tmul]
    | add u v hu hv =>
        rw [map_add, map_add, hu, hv, map_add]
  have hdecomp : ∀ w : ℂ ⊗[ℚ] V,
      ∃ Sfin : Finset ℕ, ∃ ws : ℕ → (ℂ ⊗[ℚ] V),
        (∀ d ∈ Sfin, ws d ∈ W d) ∧ w = ∑ d ∈ Sfin, ws d := by
    intro w
    let z := dR w
    let ws : ℕ → (ℂ ⊗[ℚ] V) := fun d =>
      (DirectSum.lof ℚ ℕ Mfam d).baseChange ℂ (z d)
    refine ⟨z.support, ws, ?_, ?_⟩
    · intro d _
      exact ⟨z d, rfl⟩
    · calc w = dR.symm (dR w) := (dR.symm_apply_apply w).symm
        _ = dR.symm z := rfl
        _ = dR.symm (∑ d ∈ z.support,
              DirectSum.of (fun n => ℂ ⊗[ℚ] Mfam n) d (z d)) := by
              rw [DirectSum.sum_support_of z]
        _ = ∑ d ∈ z.support,
              dR.symm (DirectSum.of (fun n => ℂ ⊗[ℚ] Mfam n) d (z d)) := by
              rw [map_sum]
        _ = ∑ d ∈ z.support, ws d := by
              refine Finset.sum_congr rfl fun d _ => ?_
              change dR.symm (DirectSum.of (fun n => ℂ ⊗[ℚ] Mfam n) d (z d)) =
                (DirectSum.lof ℚ ℕ Mfam d).baseChange ℂ (z d)
              rw [show DirectSum.of (fun n => ℂ ⊗[ℚ] Mfam n) d (z d) =
                DirectSum.lof ℂ ℕ (fun n => ℂ ⊗[ℚ] Mfam n) d (z d) from
                (DirectSum.lof_eq_of ℂ ℕ (fun n => ℂ ⊗[ℚ] Mfam n) d (z d)).symm]
              exact hdR_lof d (z d)
  have hEw : E w0 = DirectSum.of Hfam k x := by
    change complexBettiToTauCeti T (eulerBettiComparison Y
      ((eulerBettiComparison Y).symm ((complexBettiToTauCeti T).symm
        (DirectSum.of Hfam k x)))) = DirectSum.of Hfam k x
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  obtain ⟨Sfin, ws, hWmem, hsum⟩ := hdecomp w0
  have hzero : ∀ d ∈ Sfin, d ≠ k → ws d = 0 := by
    intro d hd hdk
    have hEsum : E w0 = ∑ e ∈ Sfin, E (ws e) := by
      rw [hsum, map_sum]
    have hcomp0 : DirectSum.component ℂ ℕ Hfam d (E w0) = 0 := by
      rw [hEw]
      change DirectSum.component ℂ ℕ Hfam d (DirectSum.of Hfam k x) = 0
      rw [show DirectSum.of Hfam k x = DirectSum.lof ℂ ℕ Hfam k x from
        (DirectSum.lof_eq_of ℂ ℕ Hfam k x).symm]
      rw [DirectSum.component.of]
      have hkd : ¬ (k = d) := fun hkd => hdk hkd.symm
      simp [hkd]
    have hsumComp : DirectSum.component ℂ ℕ Hfam d (∑ e ∈ Sfin, E (ws e)) =
        DirectSum.component ℂ ℕ Hfam d (E (ws d)) := by
      rw [map_sum]
      refine Finset.sum_eq_single d ?_ ?_
      · intro e he hed
        obtain ⟨y, hy⟩ := hE_W e (ws e) (hWmem e he)
        rw [← hy, DirectSum.component.of]
        simp [hed]
      · intro hdnot
        exact False.elim (hdnot hd)
    have hcompD : DirectSum.component ℂ ℕ Hfam d (E (ws d)) = 0 := by
      rw [← hsumComp, ← hEsum, hcomp0]
    obtain ⟨y, hy⟩ := hE_W d (ws d) (hWmem d hd)
    have hy0 : y = 0 := by
      have h1 : DirectSum.component ℂ ℕ Hfam d (E (ws d)) = y := by
        rw [← hy, DirectSum.component.of]
        simp
      rw [← h1]
      exact hcompD
    have hE0 : E (ws d) = 0 := by
      rw [← hy, hy0, map_zero]
    exact E.injective (hE0.trans (map_zero E).symm)
  by_cases hk : k ∈ Sfin
  · have hw : w0 = ws k := by
      rw [hsum]
      refine Finset.sum_eq_single k ?_ ?_
      · intro d hd hdk
        exact hzero d hd hdk
      · intro hknot
        exact False.elim (hknot hk)
    rw [hw]
    exact hWmem k hk
  · have hw : w0 = 0 := by
      rw [hsum]
      exact Finset.sum_eq_zero fun d hd =>
        hzero d hd (fun hdk => hk (hdk ▸ hd))
    rw [hw]
    exact Submodule.zero_mem _

/-- The Hodge action on the blowup cohomology is represented by matrices in the basis assembled
from the bases of the base and center cohomology; the matrices are block diagonal for cohomological
parity. -/
theorem birkhoffBasis
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)] :
    let K := Idx(ιX,ιZ,r)
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let cn := masterCenterNormalData X I r hr codimension
    let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
    letI : IsProjective X.over.hom := X.projective
    letI : SmoothOfRelativeDimension n YB.hom :=
      smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
    letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
    letI : IsProjective YB.hom :=
      cn.2.2.2.2.2.2.2.2.2.2.2.1
    let HB := smoothProjectiveBettiHodgeStructure YB
    let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
    letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
    let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
    let dec := blowupDecompositionMap X.over.hom n r I hr hrn
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let decX := dec ∘ₗ LinearMap.inl ℚ _ _
    let embedX (v : HX) :=
      decX.baseChange ℂ ((eulerBettiComparison X).symm
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
    let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
    let TC := TopCat.of (ComplexPoint cn.1.over)
    let TZ := TopCat.of (ComplexPoint YZ)
    let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
    let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
    let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
    let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
    let decZ (l : Fin (r - 1)) :=
      dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let embedZ (l : Fin (r - 1)) (v : HC) :=
      (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
    let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
      (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
      (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
    let action := hodgeGroupComplexPointActionHom VB HB
    ∃ b : Module.Basis K ℂ (ℂ ⊗[ℚ] VB),
      (∀ i, b i = basisClass i) ∧
      ∀ pt, ∃ U : Matrix K K ℂ,
        (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
        IsUnit U ∧
        (∀ i j, U i j ≠ 0 → p i = p j) := by
  classical
  let K := Idx(ιX,ιZ,r)
  let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
  let cn := masterCenterNormalData X I r hr codimension
  let YB := Over.mk (I.blowUpπ ≫ X.over.hom)
  letI : IsProjective X.over.hom := X.projective
  letI : SmoothOfRelativeDimension n YB.hom :=
    smoothOfRelativeDimension_blowUpπ_comp X.over.hom n r I hrn
  letI : Smooth YB.hom := SmoothOfRelativeDimension.smooth (n := n) (f := YB.hom)
  letI : IsProjective YB.hom :=
    cn.2.2.2.2.2.2.2.2.2.2.2.1
  let HB := smoothProjectiveBettiHodgeStructure YB
  let VB := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
  letI : FiniteDimensional ℚ VB := (componentwiseBettiHodgeFacts YB).1
  let fixed := Offline.hodgeGroupComplexFixedSubspace VB HB
  let dec := blowupDecompositionMap X.over.hom n r I hr hrn
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let decX := dec ∘ₗ LinearMap.inl ℚ _ _
  let embedX (v : HX) :=
    decX.baseChange ℂ ((eulerBettiComparison X).symm
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint X.over))).symm v))
  let YZ := Over.mk (I.subschemeι ≫ X.over.hom)
  let TC := TopCat.of (ComplexPoint cn.1.over)
  let TZ := TopCat.of (ComplexPoint YZ)
  let VC := ⨁ d : ℕ, (Cohomology ℚ TC d : Type)
  let VZ := ⨁ d : ℕ, (Cohomology ℚ TZ d : Type)
  let isoZ : TZ ⟶ TC := TopCat.ofHom (Point.continuousMap cn.2.1.inv)
  let pullZ : VC →ₗ[ℚ] VZ := DirectSum.lmap fun d => cohomologyMap ℚ d isoZ
  let decZ (l : Fin (r - 1)) :=
    dec ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ LinearMap.single ℚ _ l ∘ₗ pullZ
  let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
  let embedZ (l : Fin (r - 1)) (v : HC) :=
    (decZ l).baseChange ℂ ((eulerBettiComparison cn.1).symm ((complexBettiToTauCeti TC).symm v))
  let basisClass : K → ℂ ⊗[ℚ] VB := Sum.elim
    (fun i => embedX (DirectSum.of _ i.1 (bX i.1 i.2)))
    (fun i => embedZ i.2.1 (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of _ i.1 (bZ i.1 i.2.2))))
  let action := hodgeGroupComplexPointActionHom VB HB
  change ∃ b : Module.Basis K ℂ (ℂ ⊗[ℚ] VB),
    (∀ i, b i = basisClass i) ∧
    ∀ pt, ∃ U : Matrix K K ℂ,
      (∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j) ∧
      IsUnit U ∧
      (∀ i j, U i j ≠ 0 → p i = p j)
  have hBHA := blowupHodgeAction X.over.hom n r I hr hrn
  have hdecBij : Function.Bijective dec := hBHA.1
  obtain ⟨χX, χZ, -, -, hpresAll⟩ := hBHA.2.2
  let TCX := TopCat.of (ComplexPoint X.over)
  let HXf : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let HZf : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint YZ)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let HCf : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint cn.1.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let VXr : ℕ → Type := fun d => (AlgebraicTopology.Singular.Cohomology ℚ TCX d : Type)
  let VCr : ℕ → Type := fun d => (AlgebraicTopology.Singular.Cohomology ℚ TC d : Type)
  let VZr : ℕ → Type := fun d => (AlgebraicTopology.Singular.Cohomology ℚ TZ d : Type)
  let VXsum := DirectSum ℕ VXr
  let eX : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ ≃ₗ[ℂ] (ℂ ⊗[ℚ] VXsum) :=
    (complexBettiToTauCeti TCX).symm.trans (eulerBettiComparison X).symm
  let bCX : Module.Basis (Σ d, ιX d) ℂ (ℂ ⊗[ℚ] VXsum) := (DFinsupp.basis bX).map eX
  let isoTCZ : TC ≅ TZ := TopCat.isoOfHomeo (Point.isoMapHomeomorph cn.2.1)
  let hzHom : TC ⟶ TZ := isoTCZ.hom
  let hzInv : TZ ⟶ TC := isoTCZ.inv
  have hzc1 : hzHom ≫ hzInv = 𝟙 TC := isoTCZ.hom_inv_id
  have hzc2 : hzInv ≫ hzHom = 𝟙 TZ := isoTCZ.inv_hom_id
  let hdegZ : ∀ d : ℕ,
      (TopCat.of TZ).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d →ₗ[ℂ]
        (TopCat.of TC).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
    fun d => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) hzHom d).hom
  let hdegZInv : ∀ d : ℕ,
      (TopCat.of TC).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d →ₗ[ℂ]
        (TopCat.of TZ).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
    fun d => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) hzInv d).hom
  have hdegZ_left : ∀ d, hdegZInv d ∘ₗ hdegZ d = LinearMap.id := by
    intro d
    ext x
    have hcat := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) hzInv hzHom d
    rw [hzc2, TopCat.singularCohomologyMap_id] at hcat
    have hx := congrArg (fun φ => ModuleCat.Hom.hom φ x) hcat
    exact hx.symm
  have hdegZ_right : ∀ d, hdegZ d ∘ₗ hdegZInv d = LinearMap.id := by
    intro d
    ext x
    have hcat := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) hzHom hzInv d
    rw [hzc1, TopCat.singularCohomologyMap_id] at hcat
    have hx := congrArg (fun φ => ModuleCat.Hom.hom φ x) hcat
    exact hx.symm
  let pullYC : OrdinaryCohomologyRing (ComplexPoint YZ) ℂ ≃ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ :=
    LinearEquiv.ofLinearMap (DirectSum.lmap hdegZ) (DirectSum.lmap hdegZInv)
      (by rw [← DirectSum.lmap_comp, funext hdegZ_right, DirectSum.lmap_id])
      (by rw [← DirectSum.lmap_comp, funext hdegZ_left, DirectSum.lmap_id])
  have hpullYC : ∀ w : OrdinaryCohomologyRing (ComplexPoint YZ) ℂ,
      pullYC w = ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) w := by
    have hapi := ordinaryCohomologyPullback_toLinearMap (K := ℂ)
      (X := TopCat.of (ComplexPoint cn.1.over)) (Z := TopCat.of (ComplexPoint YZ))
      (f := hzHom)
    have hfmap : hzHom.hom = Point.continuousMap cn.2.1.hom := rfl
    rw [hfmap] at hapi
    have hto : pullYC.toLinearMap =
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)).toLinearMap := by
      rw [hapi]
      rfl
    intro w
    rw [show pullYC w = pullYC.toLinearMap w from rfl]
    rw [hto]
    rfl
  have hdegZ_left' : ∀ d, cohomologyMap ℚ d hzHom ∘ₗ cohomologyMap ℚ d isoZ =
      LinearMap.id := by
    intro d
    have hcat := AlgebraicTopology.Singular.cohomologyMap_comp ℚ d hzHom hzInv
    rw [hzc1, AlgebraicTopology.Singular.cohomologyMap_id] at hcat
    exact hcat.symm
  have hdegZ_right' : ∀ d, cohomologyMap ℚ d isoZ ∘ₗ cohomologyMap ℚ d hzHom =
      LinearMap.id := by
    intro d
    have hcat := AlgebraicTopology.Singular.cohomologyMap_comp ℚ d hzInv hzHom
    rw [hzc2, AlgebraicTopology.Singular.cohomologyMap_id] at hcat
    exact hcat.symm
  let pullZEquiv : VC ≃ₗ[ℚ] VZ := by
    refine LinearEquiv.ofLinearMap pullZ
      (DirectSum.lmap (fun d => cohomologyMap ℚ d hzHom)) ?_ ?_
    · have this := funext hdegZ_left'
      change DirectSum.lmap (fun d => cohomologyMap ℚ d hzHom) ∘ₗ
        DirectSum.lmap (fun d => cohomologyMap ℚ d isoZ) = LinearMap.id
      rw [← DirectSum.lmap_comp, this, DirectSum.lmap_id]
    · have this := funext hdegZ_right'
      change DirectSum.lmap (fun d => cohomologyMap ℚ d isoZ) ∘ₗ
        DirectSum.lmap (fun d => cohomologyMap ℚ d hzHom) = LinearMap.id
      rw [← DirectSum.lmap_comp, this, DirectSum.lmap_id]
  let eCone : OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ ≃ₗ[ℂ] (ℂ ⊗[ℚ] VC) :=
    (complexBettiToTauCeti TC).symm.trans (eulerBettiComparison cn.1).symm
  let pullZBase : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] (ℂ ⊗[ℚ] VZ) := pullZEquiv.baseChange ℚ ℂ VC VZ
  have hpullZBase : ∀ y : ℂ ⊗[ℚ] VC, pullZBase y = pullZ.baseChange ℂ y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c v =>
        show (pullZEquiv.toLinearMap.baseChange ℂ) (c ⊗ₜ[ℚ] v) =
          pullZ.baseChange ℂ (c ⊗ₜ[ℚ] v)
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
        congr 1
    | add x y hx hy => simp [map_add, hx, hy]
  let eZ : OrdinaryCohomologyRing (ComplexPoint YZ) ℂ ≃ₗ[ℂ] (ℂ ⊗[ℚ] VZ) :=
    pullYC.trans (eCone.trans pullZBase)
  let bCZ : Module.Basis (Σ d, ιZ d) ℂ (ℂ ⊗[ℚ] VZ) := (DFinsupp.basis bZ).map eZ
  obtain ⟨bVB, hb_inl, hb_inr⟩ := splitBasis VXsum VZ VB dec hdecBij bCX bCZ
  have hdecX : ∀ u : ℂ ⊗[ℚ] VXsum,
      decX.baseChange ℂ u = dec.baseChange ℂ
        ((LinearMap.inl ℚ VXsum (Fin (r - 1) → VZ)).baseChange ℂ u) := by
    intro u
    show (dec ∘ₗ LinearMap.inl ℚ VXsum (Fin (r - 1) → VZ)).baseChange ℂ u = _
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
  let decZn (l : Fin (r - 1)) := dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
    LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l
  have hdecZn : ∀ (l : Fin (r - 1)) (y : ℂ ⊗[ℚ] VZ),
      (decZn l).baseChange ℂ y = dec.baseChange ℂ
        ((LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
          LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ y) := by
    intro l y
    show ((dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
      LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ) y = _
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
      LinearMap.comp_apply]
  have hdecZnpull : ∀ (l : Fin (r - 1)) (y : ℂ ⊗[ℚ] VC),
      (decZ l).baseChange ℂ y = (decZn l).baseChange ℂ (pullZ.baseChange ℂ y) := by
    intro l y
    show ((dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
      LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l ∘ₗ pullZ).baseChange ℂ) y =
      ((dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
        LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ)
        (pullZ.baseChange ℂ y)
    simp only [LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hbCX : ∀ (d : ℕ) (j : ιX d), bCX ⟨d, j⟩ =
      eX (DirectSum.of HXf d (bX d j)) := by
    intro d j
    have hB : DFinsupp.basis bX ⟨d, j⟩ = DirectSum.of HXf d (bX d j) := by
      rw [DFinsupp.basis_apply]
      rfl
    show eX ((DFinsupp.basis bX) ⟨d, j⟩) = _
    rw [hB]
  have hbCZ : ∀ (d : ℕ) (j : ιZ d),
      bCZ ⟨d, j⟩ = pullZBase (eCone (ordinaryCohomologyPullback ℂ
        (Point.continuousMap cn.2.1.hom)
        (DirectSum.of HZf d (bZ d j)))) := by
    intro d j
    have hB : DFinsupp.basis bZ ⟨d, j⟩ = DirectSum.of HZf d (bZ d j) := by
      rw [DFinsupp.basis_apply]
      rfl
    show eZ ((DFinsupp.basis bZ) ⟨d, j⟩) = _
    rw [hB]
    show (pullYC.trans (eCone.trans pullZBase))
      (DirectSum.of HZf d (bZ d j)) = _
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hpullYC]
  have hbvb_inl : ∀ (d : ℕ) (j : ιX d), bVB (Sum.inl ⟨d, j⟩) =
      decX.baseChange ℂ (eX (DirectSum.of HXf d (bX d j))) := by
    intro d j
    rw [show bVB (Sum.inl ⟨d, j⟩) =
      (dec ∘ₗ LinearMap.inl ℚ VXsum (Fin (r - 1) → VZ)).baseChange ℂ (bCX ⟨d, j⟩) from
      hb_inl ⟨d, j⟩]
    rw [hbCX d j]
    rfl
  have hbvb_inr : ∀ (d : ℕ) (l : Fin (r - 1)) (j : ιZ d),
      bVB (Sum.inr ⟨d, l, j⟩) =
      (decZn l).baseChange ℂ (bCZ ⟨d, j⟩) := by
    intro d l j
    rw [show bVB (Sum.inr ⟨d, l, j⟩) =
      (dec ∘ₗ LinearMap.inr ℚ VXsum (Fin (r - 1) → VZ) ∘ₗ
        LinearMap.single ℚ (fun _ : Fin (r - 1) => VZ) l).baseChange ℂ (bCZ ⟨d, j⟩) from
      hb_inr d l j]
  have hbasis : ∀ i : K, bVB i = basisClass i := by
    intro i
    cases i with
    | inl i =>
        cases i with
        | mk d j =>
            rw [hbvb_inl d j]
            show decX.baseChange ℂ (eX (DirectSum.of HXf d (bX d j))) =
              basisClass (Sum.inl ⟨d, j⟩)
            show decX.baseChange ℂ (eX (DirectSum.of HXf d (bX d j))) =
              embedX (DirectSum.of HXf d (bX d j))
            rfl
    | inr i =>
        cases i with
        | mk d p =>
            cases p with
            | mk l j =>
                rw [hbvb_inr d l j]
                have hemb : embedZ l (ordinaryCohomologyPullback ℂ
                    (Point.continuousMap cn.2.1.hom)
                    (DirectSum.of HZf d (bZ d j))) =
                    (decZn l).baseChange ℂ (pullZBase (eCone (ordinaryCohomologyPullback ℂ
                      (Point.continuousMap cn.2.1.hom)
                      (DirectSum.of HZf d (bZ d j))))) := by
                  show (decZ l).baseChange ℂ (eCone (ordinaryCohomologyPullback ℂ
                    (Point.continuousMap cn.2.1.hom)
                    (DirectSum.of HZf d (bZ d j)))) = _
                  rw [hdecZnpull, ← hpullZBase]
                show (decZn l).baseChange ℂ (bCZ ⟨d, j⟩) =
                  embedZ l (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
                    (DirectSum.of HZf d (bZ d j)))
                rw [hbCZ d j]
                exact hemb.symm
  refine ⟨bVB, hbasis, ?_⟩
  intro pt
  let U : Matrix K K ℂ := LinearMap.toMatrix bVB bVB (action pt).toLinearMap
  set_option maxRecDepth 4000 in
  have hvec : ∀ i, action pt (basisClass i) = ∑ j : K, U j i • basisClass j := by
    intro i
    rw [← hbasis i, show action pt (bVB i) =
      ∑ j : K, (bVB.repr (action pt (bVB i))) j • bVB j from
      (bVB.sum_repr (action pt (bVB i))).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (bVB.repr ((action pt).toLinearMap (bVB i))) j • bVB j = U j i • basisClass j
    rw [hbasis j]
    congr 1
    show (bVB.repr ((action pt).toLinearMap (bVB i))) j =
      LinearMap.toMatrix bVB bVB (action pt).toLinearMap j i
    rw [LinearMap.toMatrix_apply]
  have hunit : IsUnit U := by
    have hcomp : (action pt).toLinearMap.comp (action pt).symm.toLinearMap = LinearMap.id := by
      ext x
      simp [LinearEquiv.apply_symm_apply]
    have hcomp' : (action pt).toLinearMap * (action pt).symm.toLinearMap = 1 := by
      rw [Module.End.mul_eq_comp]
      exact hcomp
    have hmat : U * LinearMap.toMatrix bVB bVB (action pt).symm.toLinearMap = 1 := by
      have h1 : U * LinearMap.toMatrix bVB bVB (action pt).symm.toLinearMap
          = LinearMap.toMatrix bVB bVB
            ((action pt).toLinearMap * (action pt).symm.toLinearMap) :=
        (LinearMap.toMatrix_mul _ _ _).symm
      rw [h1, hcomp', LinearMap.toMatrix_one]
    have hcomp2 : (action pt).symm.toLinearMap.comp (action pt).toLinearMap = LinearMap.id := by
      ext x
      simp [LinearEquiv.symm_apply_apply]
    have hcomp2' : (action pt).symm.toLinearMap * (action pt).toLinearMap = 1 := by
      rw [Module.End.mul_eq_comp]
      exact hcomp2
    have hmat2 : LinearMap.toMatrix bVB bVB (action pt).symm.toLinearMap * U = 1 := by
      have h2 : LinearMap.toMatrix bVB bVB (action pt).symm.toLinearMap * U
          = LinearMap.toMatrix bVB bVB
            ((action pt).symm.toLinearMap * (action pt).toLinearMap) :=
        (LinearMap.toMatrix_mul _ _ _).symm
      rw [h2, hcomp2', LinearMap.toMatrix_one]
    exact ⟨⟨U, LinearMap.toMatrix bVB bVB (action pt).symm.toLinearMap, hmat, hmat2⟩, rfl⟩
  refine ⟨U, hvec, hunit, ?_⟩
  let VBr : ℕ → Type := fun d =>
    (AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint YB)) d : Type)
  let W : ℕ → Submodule ℂ (ℂ ⊗[ℚ] DirectSum ℕ VBr) := fun k =>
    LinearMap.range ((DirectSum.lof ℚ ℕ VBr k).baseChange ℂ)
  let delta : K → ℕ := Sum.elim (fun i => i.1) (fun i => i.1 + 2 * i.2.1.val + 2)
  have hbc_apply : ∀ {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
      [Module ℚ M] [Module ℚ N] [Module ℚ P]
      (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] P) (u : ℂ ⊗[ℚ] M),
      g.baseChange ℂ (f.baseChange ℂ u) = (g ∘ₗ f).baseChange ℂ u := by
    intro M N P _ _ _ _ _ _ f g u
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have hcomp_fst : decX = DirectSum.lmap (fun k : ℕ => cohomologyMap ℚ k
      (TopCat.ofHom (Point.continuousMap
        (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ X.over.hom) ⟶
          Over.mk X.over.hom)))) := by
    change blowupDecompositionMap X.over.hom n r I hr hrn ∘ₗ
      LinearMap.inl ℚ _ _ = _
    rw [← blowupDecompositionMapComponents_fst X.over.hom n r I hr hrn,
      blowupDecompositionMapComponents_fst_eq_lmap X.over.hom n r I hr hrn]
  have hdecX_lof : ∀ (d : ℕ) (u : ℂ ⊗[ℚ] VXr d),
      decX.baseChange ℂ ((DirectSum.lof ℚ ℕ VXr d).baseChange ℂ u) =
        (DirectSum.lof ℚ ℕ VBr d).baseChange ℂ
          ((cohomologyMap ℚ d (TopCat.ofHom (Point.continuousMap
            (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ X.over.hom) ⟶
              Over.mk X.over.hom)))).baseChange ℂ u) := by
    intro d u
    rw [hcomp_fst, hbc_apply]
    have hlmap : (DirectSum.lmap (fun k : ℕ => cohomologyMap ℚ k
        (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ X.over.hom) ⟶
            Over.mk X.over.hom))))) ∘ₗ (DirectSum.lof ℚ ℕ VXr d) =
        (DirectSum.lof ℚ ℕ VBr d) ∘ₗ cohomologyMap ℚ d (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ X.over.hom) ⟶
            Over.mk X.over.hom))) := by
      apply LinearMap.ext
      intro x
      exact DirectSum.lmap_lof (fun k : ℕ => cohomologyMap ℚ k
        (TopCat.ofHom (Point.continuousMap
          (Over.homMk I.blowUpπ rfl : Over.mk (I.blowUpπ ≫ X.over.hom) ⟶
            Over.mk X.over.hom)))) d x
    rw [hlmap, LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hpullZ_lof : ∀ (d : ℕ) (u : ℂ ⊗[ℚ] VCr d),
      pullZ.baseChange ℂ ((DirectSum.lof ℚ ℕ VCr d).baseChange ℂ u) =
        (DirectSum.lof ℚ ℕ VZr d).baseChange ℂ
          ((cohomologyMap ℚ d isoZ).baseChange ℂ u) := by
    intro d u
    have hlmap : pullZ ∘ₗ (DirectSum.lof ℚ ℕ VCr d) =
        (DirectSum.lof ℚ ℕ VZr d) ∘ₗ cohomologyMap ℚ d isoZ := by
      apply LinearMap.ext
      intro x
      change DirectSum.lmap (fun d : ℕ => cohomologyMap ℚ d isoZ)
        (DirectSum.lof ℚ ℕ VCr d x) = _
      exact DirectSum.lmap_lof (fun d : ℕ => cohomologyMap ℚ d isoZ) d x
    rw [hbc_apply (f := DirectSum.lof ℚ ℕ VCr d) (g := pullZ),
      hlmap, LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hmem_inl : ∀ (d : ℕ) (j : ιX d),
      basisClass (Sum.inl ⟨d, j⟩) ∈ W d := by
    intro d j
    have h4 := eulerBetti_symm_mem X d (bX d j)
    obtain ⟨u, hu⟩ := h4
    show embedX (DirectSum.of HXf d (bX d j)) ∈ W d
    show decX.baseChange ℂ (eX (DirectSum.of HXf d (bX d j))) ∈ W d
    have hu' : (DirectSum.lof ℚ ℕ VXr d).baseChange ℂ u =
        eX (DirectSum.of HXf d (bX d j)) := hu
    rw [← hu', hdecX_lof d u]
    exact LinearMap.mem_range_self _ _
  have hmem_inr : ∀ (d : ℕ) (l : Fin (r - 1)) (j : ιZ d),
      basisClass (Sum.inr ⟨d, l, j⟩) ∈ W (d + 2 * l.val + 2) := by
    intro d l j
    have hv_of : ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
        (DirectSum.of HZf d (bZ d j)) =
        DirectSum.of HCf d
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) hzHom d).hom (bZ d j)) := by
      have h := ordinaryCohomologyPullback_of (Point.continuousMap cn.2.1.hom) d (bZ d j)
      exact h
    let aZ : (TopCat.of (ComplexPoint cn.1.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) hzHom d).hom (bZ d j)
    have hmem : eCone (DirectSum.of HCf d aZ) ∈
        LinearMap.range ((DirectSum.lof ℚ ℕ VCr d).baseChange ℂ) :=
      eulerBetti_symm_mem cn.1 d aZ
    obtain ⟨u, hu⟩ := hmem
    show embedZ l (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
      (DirectSum.of HZf d (bZ d j))) ∈ W (d + 2 * l.val + 2)
    show (decZ l).baseChange ℂ (eCone (ordinaryCohomologyPullback ℂ
      (Point.continuousMap cn.2.1.hom) (DirectSum.of HZf d (bZ d j)))) ∈
      W (d + 2 * l.val + 2)
    rw [hv_of]
    show (decZ l).baseChange ℂ (eCone (DirectSum.of HCf d aZ)) ∈
      W (d + 2 * l.val + 2)
    rw [← hu]
    show (decZ l).baseChange ℂ ((DirectSum.lof ℚ ℕ VCr d).baseChange ℂ u) ∈
      W (d + 2 * l.val + 2)
    have hdecZ_eq : decZ l = decZn l ∘ₗ pullZ := rfl
    rw [hdecZ_eq, LinearMap.baseChange_comp, LinearMap.comp_apply, hpullZ_lof d u]
    rw [hbc_apply (f := DirectSum.lof ℚ ℕ VZr d) (g := decZn l)]
    have hsnd := blowupDecompositionMapComponents_snd_lof X.over.hom n r I hr hrn l d
    have hdecZn_eq : decZn l = (blowupDecompositionMapComponents X.over.hom n r I hr hrn).2 l :=
      (blowupDecompositionMapComponents_snd X.over.hom n r I hr hrn l).symm
    rw [hdecZn_eq, hsnd, LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact LinearMap.mem_range_self _ _
  have hbW : ∀ i : K, bVB i ∈ W (delta i) := by
    intro i
    rw [hbasis i]
    cases i with
    | inl i =>
        cases i with
        | mk d j => exact hmem_inl d j
    | inr i =>
        cases i with
        | mk d p =>
            cases p with
            | mk l j => exact hmem_inr d l j
  have hp_delta : ∀ i : K, (delta i : ZMod 2) = p i := by
    intro i
    cases i with
    | inl i =>
        cases i with
        | mk d j => rfl
    | inr i =>
        cases i with
        | mk d pp =>
            cases pp with
            | mk l j =>
                show ((d + 2 * l.val + 2 : ℕ) : ZMod 2) = (d : ZMod 2)
                have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
                push_cast
                rw [h2]
                ring
  intro i j hij
  have hphi : ∀ k : ℕ, (W k).map (action pt).toLinearMap = W k := by
    intro k
    exact ((hpresAll pt).2.2.1).1 k
  have hUij : bVB.repr ((action pt).toLinearMap (bVB j)) i ≠ 0 := by
    dsimp [U] at hij
    rwa [LinearMap.toMatrix_apply] at hij
  have hdelta : delta i = delta j := by
    refine gradedAction_repr VBr bVB delta hbW (action pt).toLinearMap hphi j i ?_
    exact hUij
  calc p i = (delta i : ZMod 2) := (hp_delta i).symm
    _ = (delta j : ZMod 2) := by rw [hdelta]
    _ = p j := hp_delta j

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ.api
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling
import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential.api
import HodgeAtoms.Nodes.change.ordinary_rational_descendant_potential_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.api
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Ring.TransferInstance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling.descendant_list_helpers.api

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators DirectSum TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

open scoped Classical in
private def cdfPowerFiber (Q : Type*) [Fintype Q] [LinearOrder Q] (p : ℕ →₀ ℕ) : Finset ((ℕ ×ₗ Q) →₀ ℕ) :=
  let ks : List ℕ := p.toMultiset.sort (· ≤ ·)
  (Finset.univ : Finset (Fin ks.length → Q)).image fun f =>
    Multiset.toFinsupp
      ((List.ofFn fun r : Fin ks.length => (toLex (ks.get r, f r) : ℕ ×ₗ Q)) : Multiset (ℕ ×ₗ Q))

open scoped Classical in
private def cdfTransCoeff {I Q : Type*} [LinearOrder I] [LinearOrder Q]
    (C : I → Q → ℂ) (oddI : I → Bool) (oddQ : Q → Bool)
    (m : (ℕ ×ₗ I) →₀ ℕ) (mQ : (ℕ ×ₗ Q) →₀ ℕ) : ℂ :=
  if (∀ j, oddI (ofLex j).2 = true → m j ≤ 1) ∧ (∀ j, oddQ (ofLex j).2 = true → mQ j ≤ 1) ∧
      m.mapDomain (fun j : ℕ ×ₗ I => (ofLex j).1) = mQ.mapDomain (fun j : ℕ ×ₗ Q => (ofLex j).1) then
    let u0 := mQ.toMultiset.sort (· ≤ ·)
    ∑ l ∈ m.toMultiset.toList.permutations.toFinset,
      (-1 : ℂ) ^ descendantOddInv (fun j : ℕ ×ₗ I => oddI (ofLex j).2) l *
        descendantListProdM (fun (j₁ : ℕ ×ₗ I) (j₂ : ℕ ×ₗ Q) =>
          if (ofLex j₁).1 = (ofLex j₂).1 then C (ofLex j₁).2 (ofLex j₂).2 else 0) l u0
  else 0

private structure CdfSuperDual (B : Type*) where
  fst : B
  snd : B

@[instance_reducible]
private def cdfSuperDualRing {B : Type*} [Ring B] (σ : B →+* B) : Ring (CdfSuperDual B) :=
  let e : CdfSuperDual B ≃ TrivSqZeroExt B B :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun x => ⟨x.fst, x.snd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let instRing : Ring (TrivSqZeroExt B B) :=
    @TrivSqZeroExt.ring B B _ _ σ.toModule Semiring.toOppositeModule
      (@SMulCommClass.mk B Bᵐᵒᵖ B σ.toModule.toSMul _
        (fun r s b => (mul_assoc (σ r) b (MulOpposite.unop s)).symm))
  @Equiv.ring (CdfSuperDual B) (TrivSqZeroExt B B) e instRing

private theorem cdf_exists_homogeneous_rational_basis_with_unit
    (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (oneIndex : I) (_one : basis oneIndex = 1)
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c) :
    let X := ComplexPoint Y.over
    let Hq := OrdinaryCohomologyRing X ℚ
    let H := OrdinaryCohomologyRing X ℂ
    let change : Hq →+ H := DirectSum.map (rationalToComplexCohomology (TopCat.of X))
    ∃ (M : ℕ) (qbasis : Module.Basis (Fin M) ℚ Hq) (qOne : Fin M) (qdeg : Fin M → ℕ)
      (C : I → Fin M → ℂ) (Cinv : Fin M → I → ℂ),
      qbasis qOne = 1 ∧
      (∀ q, ∃ c, qbasis q = DirectSum.of _ (qdeg q) c) ∧
      (∀ i q, C i q ≠ 0 → qdeg q = degree i) ∧
      (∀ q i, Cinv q i ≠ 0 → degree i = qdeg q) ∧
      (∀ i, basis i = ∑ q : Fin M, C i q • change (qbasis q)) ∧
      (∀ q, change (qbasis q) = ∑ i : I, Cinv q i • basis i) ∧
      (∀ i j, ∑ q : Fin M, C i q * Cinv q j = if i = j then 1 else 0) ∧
      (∀ q r, ∑ i : I, Cinv q i * C i r = if q = r then 1 else 0) ∧
      (∀ q, C oneIndex q = if q = qOne then 1 else 0) ∧
      (∀ i, Cinv qOne i = if i = oneIndex then 1 else 0) := by
  classical
  intro X Hq H change
  let T : TopCat.{0} := TopCat.of X
  have : AlgebraicGeometry.Smooth Y.over.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth N Y.over.hom
  have hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology n) :=
    HodgeAtoms.finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y.over
  let HqP : ℕ → Type := fun n =>
    ↥(T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
  let HCP : ℕ → Type := fun n =>
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  have heDeg_exists : ∃ eDeg : ∀ n : ℕ, (ℂ ⊗[ℚ] HqP n) ≃ₗ[ℂ] HCP n,
      ∀ (n : ℕ) (z : ℂ) (x : HqP n),
        eDeg n (z ⊗ₜ[ℚ] x) = z • rationalToComplexCohomology T n x := by
    let HQ_U : ℕ → ModuleCat ℚ := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let HC_U : ℕ → ModuleCat ℂ := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    let uQ (n : ℕ) : HQ_U n ≃ₗ[ℚ] HqP n :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ T).1).toLinearEquiv
    let uC (n : ℕ) : HC_U n ≃ₗ[ℂ] HCP n :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1).toLinearEquiv
    let _ : ∀ n, Module ℚ (HC_U n) := fun n => Module.compHom (HC_U n) (algebraMap ℚ ℂ)
    let compU (n : ℕ) : (ℂ ⊗[ℚ] HQ_U n) ≃ₗ[ℂ] HC_U n :=
      ((@complexCoefficients.{0} X inferInstance n).2.2.2.1 hfinite).1.choose
    refine ⟨fun n => (LinearEquiv.baseChange ℚ ℂ _ _ (uQ n).symm).trans ((compU n).trans (uC n)), ?_⟩
    intro n z x
    let coeff := @complexCoefficients.{0} X inferInstance n
    have hmap : (compU n).toLinearMap = coeff.1.2 := (coeff.2.2.2.1 hfinite).1.choose_spec
    have hcc : coeff.1.1 = ((rationalToComplexBettiCoefficients T).1.2.1 n).hom :=
      congrArg Prod.fst coeff.2.1
    have h1 : compU n (z ⊗ₜ[ℚ] (uQ n).symm x) = z • coeff.1.1 ((uQ n).symm x) := by
      have h := coeff.2.2.1 ((uQ n).symm x) z
      change coeff.1.2 (TensorProduct.comm ℚ (HQ_U n) ℂ (((uQ n).symm x) ⊗ₜ[ℚ] z)) =
        z • coeff.1.1 ((uQ n).symm x) at h
      rw [TensorProduct.comm_tmul, ← hmap] at h
      exact h
    change uC n (compU n (z ⊗ₜ[ℚ] (uQ n).symm x)) = z • rationalToComplexCohomology T n x
    rw [h1, map_smul, hcc]
    rfl
  obtain ⟨eDeg, heDeg_tmul⟩ := heDeg_exists
  let oneQ0 : HqP 0 := T.singularCohomologyZeroOne (k := ℚ)
  let oneC0 : HCP 0 := T.singularCohomologyZeroOne (k := ℂ)
  have honeQ : (1 : Hq) = DirectSum.of HqP 0 oneQ0 := by
    change DirectSum.of HqP 0 ((T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ
      (ModuleCat.of ℚ ℚ)).homologyπ 0 (T.constSingularCocycle ℚ (𝟙 _))) = DirectSum.of HqP 0 oneQ0
    congr 1
    exact (TopCat.singularCohomologyZeroOne_def (k := ℚ) T).symm
  have honeC : (1 : H) = DirectSum.of HCP 0 oneC0 := by
    change DirectSum.of HCP 0 ((T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ)).homologyπ 0 (T.constSingularCocycle ℂ (𝟙 _))) = DirectSum.of HCP 0 oneC0
    congr 1
    exact (TopCat.singularCohomologyZeroOne_def (k := ℂ) T).symm
  have hchange_one : change (1 : Hq) = (1 : H) := by
    rw [honeQ, honeC]
    change DirectSum.map (rationalToComplexCohomology T) (DirectSum.of HqP 0 oneQ0) = _
    rw [DirectSum.map_of]
    congr 1
    exact ChernPairing.changeQC_zeroOne T
  have honeH_ne : (1 : H) ≠ 0 := by
    rw [← _one]
    exact basis.ne_zero oneIndex
  have honeQ0_ne : oneQ0 ≠ 0 := by
    intro h0
    apply honeH_ne
    rw [← hchange_one, honeQ, h0, map_zero, map_zero]
  have hdeg_one : degree oneIndex = 0 := by
    obtain ⟨c, hc⟩ := _homogeneous oneIndex
    by_contra hne
    have h0 := congrArg (DirectSum.component ℂ ℕ HCP 0) (_one.symm.trans hc)
    rw [honeC] at h0
    change (DirectSum.of HCP 0 oneC0) 0 = (DirectSum.of HCP (degree oneIndex) c) 0 at h0
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)] at h0
    exact honeH_ne (by rw [honeC, h0, map_zero])
  let S : Finset ℕ := Finset.univ.image degree
  have h0S : (0 : ℕ) ∈ S := by
    rw [← hdeg_one]
    exact Finset.mem_image_of_mem degree (Finset.mem_univ oneIndex)
  have hHC_zero : ∀ n : ℕ, n ∉ S → Subsingleton (HCP n) := by
    intro n hn
    refine ⟨fun x y => ?_⟩
    have hzero : ∀ v : HCP n, v = 0 := by
      intro v
      have hv := basis.sum_repr (DirectSum.of HCP n v)
      have hcomp := congrArg (DirectSum.component ℂ ℕ HCP n) hv
      change (DirectSum.component ℂ ℕ HCP n) (∑ i, basis.repr (DirectSum.of HCP n v) i • basis i) =
        (DirectSum.of HCP n v) n at hcomp
      rw [DirectSum.of_eq_same, map_sum] at hcomp
      rw [← hcomp]
      refine Finset.sum_eq_zero fun i _ => ?_
      obtain ⟨c, hc⟩ := _homogeneous i
      rw [map_smul, hc]
      change basis.repr (DirectSum.of HCP n v) i • (DirectSum.of HCP (degree i) c) n = 0
      have hne : degree i ≠ n := fun h => hn (h ▸ Finset.mem_image_of_mem degree (Finset.mem_univ i))
      rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]
    rw [hzero x, hzero y]
  have hHq_zero : ∀ n : ℕ, n ∉ S → Subsingleton (HqP n) := by
    intro n hn
    have : Subsingleton (HCP n) := hHC_zero n hn
    refine ⟨fun x y => ?_⟩
    have h0 : ∀ v : HqP n, v = 0 := by
      intro v
      have ht : (1 : ℂ) ⊗ₜ[ℚ] v = 0 := (eDeg n).injective (Subsingleton.elim _ _)
      let b0 := Module.Basis.ofVectorSpace ℚ (HqP n)
      by_contra hv
      have hrep : b0.repr v ≠ 0 := fun h => hv (b0.repr.injective (h.trans (map_zero _).symm))
      have hex : ∃ k, b0.repr v k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hrep (Finsupp.ext hall)
      obtain ⟨k, hk⟩ := hex
      let f : HqP n →ₗ[ℚ] ℚ := b0.coord k
      have hfv : f v ≠ 0 := by simpa [f, Module.Basis.coord_apply] using hk
      let liftMap : (ℂ ⊗[ℚ] HqP n) →ₗ[ℚ] ℂ :=
        TensorProduct.lift
          { toFun := fun z => z • ((Algebra.linearMap ℚ ℂ).comp f)
            map_add' := fun z₁ z₂ => by ext w; simp [add_smul]
            map_smul' := fun r z => by ext w; simp [Algebra.smul_def, mul_assoc] }
      have hmap : liftMap ((1 : ℂ) ⊗ₜ[ℚ] v) = (f v : ℂ) := by simp [liftMap]
      rw [ht, map_zero] at hmap
      exact hfv (Rat.cast_eq_zero.mp hmap.symm)
    rw [h0 x, h0 y]
  have hFinDimH : FiniteDimensional ℂ H := Module.Finite.of_basis basis
  have hFinDimHCP : ∀ n : ℕ, FiniteDimensional ℂ (HCP n) := fun n =>
    Module.Finite.of_surjective (DirectSum.component ℂ ℕ HCP n)
      (fun v => ⟨DirectSum.of HCP n v, DirectSum.of_eq_same n v⟩)
  have hFinDimHqP : ∀ n : ℕ, FiniteDimensional ℚ (HqP n) := by
    intro n
    have : FiniteDimensional ℂ (HCP n) := hFinDimHCP n
    have : FiniteDimensional ℂ (ℂ ⊗[ℚ] HqP n) := (eDeg n).symm.finiteDimensional
    let b := Module.Basis.ofVectorSpace ℚ (HqP n)
    let bC := b.baseChange ℂ
    have : Finite (Module.Basis.ofVectorSpaceIndex ℚ (HqP n)) :=
      Module.Finite.finite_basis bC
    exact Module.Finite.of_basis b
  have hb0_exists : ∃ (k : ℕ) (b0 : Module.Basis (Fin (k + 1)) ℚ (HqP 0)), b0 0 = oneQ0 := by
    have : FiniteDimensional ℚ (HqP 0) := hFinDimHqP 0
    let L0 : Submodule ℚ (HqP 0) := Submodule.span ℚ {oneQ0}
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl L0
    let bW : Module.Basis (Fin (Module.finrank ℚ W)) ℚ W := Module.finBasis ℚ W
    let eL : ℚ ≃ₗ[ℚ] L0 :=
      LinearEquiv.ofBijective
        (LinearMap.codRestrict L0 (LinearMap.toSpanSingleton ℚ (HqP 0) oneQ0)
          (fun r => Submodule.smul_mem L0 r (Submodule.subset_span rfl)))
        ⟨fun r₁ r₂ h => smul_left_injective ℚ honeQ0_ne (congrArg Subtype.val h),
         fun ⟨x, hx⟩ => by
           obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
           exact ⟨r, Subtype.ext hr⟩⟩
    let bL : Module.Basis Unit ℚ L0 := (Module.Basis.singleton Unit ℚ).map eL
    let eProd : (L0 × W) ≃ₗ[ℚ] HqP 0 := Submodule.prodEquivOfIsCompl L0 W hW
    let bSum : Module.Basis (Unit ⊕ Fin (Module.finrank ℚ W)) ℚ (HqP 0) :=
      (bL.prod bW).map eProd
    let eFin0 : (Unit ⊕ Fin (Module.finrank ℚ W)) ≃ Fin (Module.finrank ℚ W + 1) :=
      { toFun := fun x => match x with
          | Sum.inl () => 0
          | Sum.inr i => i.succ
        invFun := fun i => Fin.cases (Sum.inl ()) (fun j => Sum.inr j) i
        left_inv := fun x => by cases x with | inl u => cases u; rfl | inr i => simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    refine ⟨Module.finrank ℚ W, bSum.reindex eFin0, ?_⟩
    rw [Module.Basis.reindex_apply]
    have h0 : eFin0.symm 0 = Sum.inl () := rfl
    rw [h0]
    simp only [bSum, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl]
    have hbL : (bL () : HqP 0) = oneQ0 := by
      simp only [bL, Module.Basis.map_apply, Module.Basis.singleton_apply]
      change ((1 : ℚ) • oneQ0) = oneQ0
      exact one_smul ℚ oneQ0
    change (bL () : HqP 0) + (0 : HqP 0) = oneQ0
    rw [hbL, add_zero]
  obtain ⟨k0, b0, hb0_zero⟩ := hb0_exists
  let dim : ℕ → ℕ := fun n => if n = 0 then k0 + 1 else Module.finrank ℚ (HqP n)
  let bPiece : ∀ n : ℕ, Module.Basis (Fin (dim n)) ℚ (HqP n) := fun n =>
    if h : n = 0 then
      h ▸ (b0.reindex (Fin.castOrderIso (by simp [dim])).toEquiv)
    else
      letI := hFinDimHqP n
      (Module.finBasis ℚ (HqP n)).reindex (Fin.castOrderIso (by simp [dim, h])).toEquiv
  have hbPiece0 : bPiece 0 ⟨0, by simp [dim]⟩ = oneQ0 := by
    simp [bPiece, dim, hb0_zero]
  let Q := Σ n : S, Fin (dim n.1)
  let qvecQ : Q → Hq := fun q => DirectSum.of HqP q.1.1 (bPiece q.1.1 q.2)
  have hqLiQ : LinearIndependent ℚ qvecQ := by
    rw [linearIndependent_iff']
    intro s g hg j hj
    have hcomp := congrArg (DirectSum.component ℚ ℕ HqP j.1.1) hg
    rw [map_sum, map_zero] at hcomp
    let f : Fin (dim j.1.1) → ℚ := fun k =>
      if (⟨j.1, k⟩ : Q) ∈ s then g ⟨j.1, k⟩ else 0
    have hsum : ∑ i ∈ s, (DirectSum.component ℚ ℕ HqP j.1.1) (g i • qvecQ i) =
        ∑ k : Fin (dim j.1.1), f k • bPiece j.1.1 k := by
      have hfilt : ∑ i ∈ s, (DirectSum.component ℚ ℕ HqP j.1.1) (g i • qvecQ i) =
          ∑ i ∈ s.filter (fun i : Q => i.1 = j.1),
            (DirectSum.component ℚ ℕ HqP j.1.1) (g i • qvecQ i) := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun i : Q => i.1 = j.1)]
        have hrest : ∑ i ∈ s.filter (fun i : Q => ¬ i.1 = j.1),
            (DirectSum.component ℚ ℕ HqP j.1.1) (g i • qvecQ i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne : i.1.1 ≠ j.1.1 := fun h => (Finset.mem_filter.mp hi).2 (Subtype.ext h)
          rw [map_smul]
          change g i • (DirectSum.of HqP i.1.1 (bPiece i.1.1 i.2)) j.1.1 = 0
          rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]
        rw [hrest, add_zero]
      rw [hfilt]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => (⟨j.1, k⟩ : Q) ∈ s)]
      have hrest2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ (⟨j.1, k⟩ : Q) ∈ s),
          f k • bPiece j.1.1 k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hnm : (⟨j.1, k⟩ : Q) ∉ s := (Finset.mem_filter.mp hk).2
        simp [f, hnm]
      rw [hrest2, add_zero]
      refine Finset.sum_bij (fun k _ => (⟨j.1, k⟩ : Q)) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩
      · intro k₁ _ k₂ _ heq; exact eq_of_heq (Sigma.mk.inj heq).2
      · intro i hi
        rcases i with ⟨n, k⟩
        have hns : (⟨n, k⟩ : Q) ∈ s := (Finset.mem_filter.mp hi).1
        have hnj : n = j.1 := (Finset.mem_filter.mp hi).2
        subst hnj
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hns⟩, rfl⟩
      · intro k hk
        have hmem : (⟨j.1, k⟩ : Q) ∈ s := (Finset.mem_filter.mp hk).2
        simp only [f, hmem, ↓reduceIte, map_smul]
        change g ⟨j.1, k⟩ • bPiece j.1.1 k =
          g ⟨j.1, k⟩ • (DirectSum.of HqP j.1.1 (bPiece j.1.1 k)) j.1.1
        rw [DirectSum.of_eq_same]
    rw [hsum] at hcomp
    have hcoeff := (linearIndependent_iff'.mp (bPiece j.1.1).linearIndependent)
      Finset.univ f hcomp j.2 (Finset.mem_univ _)
    simpa [f, hj] using hcoeff
  have hqSpanQ : ⊤ ≤ Submodule.span ℚ (Set.range qvecQ) := by
    intro x _
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | of n v =>
      by_cases hn : n ∈ S
      · rw [← (bPiece n).sum_repr v, map_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [DirectSum.of_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨n, hn⟩, k⟩, rfl⟩)
      · have : Subsingleton (HqP n) := hHq_zero n hn
        rw [Subsingleton.elim v 0, map_zero]
        exact Submodule.zero_mem _
  let qbasisQ : Module.Basis Q ℚ Hq := Module.Basis.mk hqLiQ hqSpanQ
  let eFin : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let qbasis : Module.Basis (Fin (Fintype.card Q)) ℚ Hq := qbasisQ.reindex eFin
  let qdeg : Fin (Fintype.card Q) → ℕ := fun q => (eFin.symm q).1.1
  have hqbasis_apply : ∀ q, qbasis q = qvecQ (eFin.symm q) := fun q => by
    simp only [qbasis, Module.Basis.reindex_apply, qbasisQ, Module.Basis.mk_apply]
  let qOne : Fin (Fintype.card Q) := eFin ⟨⟨0, h0S⟩, ⟨0, by simp [dim]⟩⟩
  have hqOne : qbasis qOne = 1 := by
    rw [hqbasis_apply]
    simp only [qOne, Equiv.symm_apply_apply, qvecQ, hbPiece0, honeQ]
  have hExpand : ∀ i : I, ∃ f : Fin (Fintype.card Q) → ℂ,
      (∀ q, f q ≠ 0 → qdeg q = degree i) ∧
      basis i = ∑ q : Fin (Fintype.card Q), f q • change (qbasis q) := by
    intro i
    obtain ⟨c, hc⟩ := _homogeneous i
    have hiS : degree i ∈ S := Finset.mem_image_of_mem degree (Finset.mem_univ i)
    let bDeg := bPiece (degree i)
    let eC : (ℂ ⊗[ℚ] HqP (degree i)) ≃ₗ[ℂ] HCP (degree i) := eDeg (degree i)
    let bC : Module.Basis (Fin (dim (degree i))) ℂ (HCP (degree i)) :=
      (bDeg.baseChange ℂ).map eC
    let fQ : Q → ℂ := fun q =>
      if h : q.1 = ⟨degree i, hiS⟩ then
        bC.repr c (Fin.cast (congrArg (fun n : S => dim n.1) h) q.2)
      else 0
    let f : Fin (Fintype.card Q) → ℂ := fun r => fQ (eFin.symm r)
    refine ⟨f, ?_, ?_⟩
    · intro q hfq
      by_contra hne
      apply hfq
      have hne' : (eFin.symm q).1 ≠ ⟨degree i, hiS⟩ := fun h => hne (congrArg Subtype.val h)
      simp only [f, fQ, hne', ↓reduceDIte]
    · rw [hc]
      have hcSum : c = ∑ k : Fin (dim (degree i)),
          bC.repr c k • rationalToComplexCohomology T (degree i) (bDeg k) := by
        conv_lhs => rw [← bC.sum_repr c]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        simp only [bC, Module.Basis.map_apply, Module.Basis.baseChange_apply, eC, heDeg_tmul,
          one_smul]
      rw [hcSum, map_sum]
      symm
      have hre : ∑ q : Fin (Fintype.card Q), f q • change (qbasis q) =
          ∑ q : Q, fQ q • change (qvecQ q) := by
        simpa only [f, hqbasis_apply] using
          (Equiv.sum_comp eFin.symm (fun q : Q => fQ q • change (qvecQ q)))
      rw [hre]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Q => q.1 = ⟨degree i, hiS⟩)]
      have hzero : ∑ q ∈ Finset.univ.filter (fun q : Q => ¬ q.1 = ⟨degree i, hiS⟩),
          fQ q • change (qvecQ q) = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne : q.1 ≠ ⟨degree i, hiS⟩ := (Finset.mem_filter.mp hq).2
        simp [fQ, hne]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun k _ => (⟨⟨degree i, hiS⟩, k⟩ : Q)) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · intro k₁ _ k₂ _ heq; exact eq_of_heq (Sigma.mk.inj heq).2
      · intro q hq
        rcases q with ⟨n, k⟩
        have hne : n = ⟨degree i, hiS⟩ := (Finset.mem_filter.mp hq).2
        subst hne
        exact ⟨k, Finset.mem_univ k, rfl⟩
      · intro k _
        simp only [fQ, ↓reduceDIte, qvecQ, change, DirectSum.of_smul, bDeg, Fin.cast_refl]
        rw [DirectSum.map_of]
        rfl
  choose C hCdeg hCsum using hExpand
  -- Linear independence of `fun q => change (qbasis q)` over `ℂ`
  have hqC_li : LinearIndependent ℂ (fun q : Fin (Fintype.card Q) => change (qbasis q)) := by
    rw [linearIndependent_iff']
    intro s g hg q0 hq0
    let j := eFin.symm q0
    have hcomp := congrArg (DirectSum.component ℂ ℕ HCP j.1.1) hg
    rw [map_sum, map_zero] at hcomp
    let bC : Module.Basis (Fin (dim j.1.1)) ℂ (HCP j.1.1) :=
      ((bPiece j.1.1).baseChange ℂ).map (eDeg j.1.1)
    let f : Fin (dim j.1.1) → ℂ := fun k =>
      if eFin ⟨j.1, k⟩ ∈ s then g (eFin ⟨j.1, k⟩) else 0
    have hsum : ∑ q ∈ s, (DirectSum.component ℂ ℕ HCP j.1.1) (g q • change (qbasis q)) =
        ∑ k : Fin (dim j.1.1), f k • bC k := by
      have hfilt : ∑ q ∈ s, (DirectSum.component ℂ ℕ HCP j.1.1) (g q • change (qbasis q)) =
          ∑ q ∈ s.filter (fun q => (eFin.symm q).1 = j.1),
            (DirectSum.component ℂ ℕ HCP j.1.1) (g q • change (qbasis q)) := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun q => (eFin.symm q).1 = j.1)]
        have hrest : ∑ q ∈ s.filter (fun q => ¬ (eFin.symm q).1 = j.1),
            (DirectSum.component ℂ ℕ HCP j.1.1) (g q • change (qbasis q)) = 0 := by
          refine Finset.sum_eq_zero fun q hq => ?_
          have hne : (eFin.symm q).1.1 ≠ j.1.1 :=
            fun h => (Finset.mem_filter.mp hq).2 (Subtype.ext h)
          rw [map_smul, hqbasis_apply]
          change g q • (DirectSum.map (rationalToComplexCohomology T)
            (DirectSum.of HqP (eFin.symm q).1.1 (bPiece _ _))) j.1.1 = 0
          rw [DirectSum.map_of, DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]
        rw [hrest, add_zero]
      rw [hfilt]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => eFin ⟨j.1, k⟩ ∈ s)]
      have hrest2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ eFin ⟨j.1, k⟩ ∈ s), f k • bC k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp [f, (Finset.mem_filter.mp hk).2]
      rw [hrest2, add_zero]
      refine Finset.sum_bij (fun k _ => eFin ⟨j.1, k⟩) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, by simp⟩
      · intro k₁ _ k₂ _ heq
        exact eq_of_heq (Sigma.mk.inj (eFin.injective heq)).2
      · intro q hq
        have hqs : q ∈ s := (Finset.mem_filter.mp hq).1
        have hqj : (eFin.symm q).1 = j.1 := (Finset.mem_filter.mp hq).2
        have heqQ_aux : ∀ (x : Q) (hx : x.1 = j.1),
            (⟨j.1, Fin.cast (congrArg (fun n : S => dim n.1) hx) x.2⟩ : Q) = x := by
          intro x hx
          rcases x with ⟨n, k⟩
          dsimp at hx
          cases hx
          rfl
        have heqQ := heqQ_aux (eFin.symm q) hqj
        refine ⟨(Fin.cast (congrArg (fun n : S => dim n.1) hqj) (eFin.symm q).2), ?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [heqQ, Equiv.apply_symm_apply]; exact hqs⟩
        · rw [heqQ, Equiv.apply_symm_apply]
      · intro k hk
        have hmem : eFin ⟨j.1, k⟩ ∈ s := (Finset.mem_filter.mp hk).2
        simp only [f, hmem, ↓reduceIte, map_smul, hqbasis_apply, Equiv.symm_apply_apply, qvecQ,
          bC, Module.Basis.map_apply, Module.Basis.baseChange_apply, heDeg_tmul, one_smul]
        change g (eFin ⟨j.1, k⟩) • rationalToComplexCohomology T j.1.1 (bPiece j.1.1 k) =
          g (eFin ⟨j.1, k⟩) • (DirectSum.map (rationalToComplexCohomology T)
            (DirectSum.of HqP j.1.1 (bPiece j.1.1 k))) j.1.1
        rw [DirectSum.map_of, DirectSum.of_eq_same]
    rw [hsum] at hcomp
    have hcoeff := (linearIndependent_iff'.mp bC.linearIndependent) Finset.univ f hcomp
      j.2 (Finset.mem_univ _)
    have hj_eq : eFin ⟨j.1, j.2⟩ = q0 := Equiv.apply_symm_apply eFin q0
    have hcoeff' : (if eFin ⟨j.1, j.2⟩ ∈ s then g (eFin ⟨j.1, j.2⟩) else 0) = 0 := hcoeff
    rw [hj_eq, ite_eq_left_iff.mpr (fun h => (h hq0).elim)] at hcoeff'
    exact hcoeff'
  let Cinv : Fin (Fintype.card Q) → I → ℂ := fun q i => basis.repr (change (qbasis q)) i
  have hCinv_sum : ∀ q, change (qbasis q) = ∑ i : I, Cinv q i • basis i := fun q =>
    (basis.sum_repr (change (qbasis q))).symm
  have hCinv_deg : ∀ q i, Cinv q i ≠ 0 → degree i = qdeg q := by
    intro q i hne
    by_contra hdegne
    apply hne
    have hproj : change (qbasis q) =
        ∑ j ∈ Finset.univ.filter (fun j : I => degree j = qdeg q), Cinv q j • basis j := by
      have hqeq : change (qbasis q) =
          DirectSum.of HCP (qdeg q) (rationalToComplexCohomology T (qdeg q)
            (bPiece (eFin.symm q).1.1 (eFin.symm q).2)) := by
        rw [hqbasis_apply]
        change DirectSum.map (rationalToComplexCohomology T) (DirectSum.of HqP (qdeg q) _) = _
        rw [DirectSum.map_of]
      have hcomp := congrArg (fun x : H => DirectSum.of HCP (qdeg q) (x (qdeg q))) (hCinv_sum q)
      dsimp only at hcomp
      have hlhs : DirectSum.of HCP (qdeg q) ((change (qbasis q)) (qdeg q)) = change (qbasis q) := by
        rw [hqeq, DirectSum.of_eq_same]
      rw [hlhs] at hcomp
      rw [hcomp]
      have hlin : DirectSum.of HCP (qdeg q) ((∑ j : I, Cinv q j • basis j) (qdeg q)) =
          ∑ j : I, Cinv q j • DirectSum.of HCP (qdeg q) ((basis j) (qdeg q)) := by
        have h1 : (∑ j : I, Cinv q j • basis j) (qdeg q) =
            ∑ j : I, Cinv q j • (basis j) (qdeg q) := by
          change (DirectSum.component ℂ ℕ HCP (qdeg q)) (∑ j : I, Cinv q j • basis j) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]; rfl
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [DirectSum.of_smul]
      rw [hlin, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : I => degree j = qdeg q)]
      have hrest : ∑ j ∈ Finset.univ.filter (fun j : I => ¬ degree j = qdeg q),
          Cinv q j • DirectSum.of HCP (qdeg q) ((basis j) (qdeg q)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne' : degree j ≠ qdeg q := (Finset.mem_filter.mp hj).2
        obtain ⟨c, hc⟩ := _homogeneous j
        rw [hc, DirectSum.of_eq_of_ne _ _ _ hne'.symm, map_zero, smul_zero]
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have heq' : degree j = qdeg q := (Finset.mem_filter.mp hj).2
      obtain ⟨c, hc⟩ := _homogeneous j
      rw [hc, ← heq', DirectSum.of_eq_same]
    have hrepr := congrArg (fun x : H => (Finsupp.applyAddHom i) (basis.repr x)) hproj
    change Cinv q i = (Finsupp.applyAddHom i) (basis.repr (∑ j ∈ Finset.univ.filter (fun j : I => degree j = qdeg q),
        Cinv q j • basis j)) at hrepr
    rw [map_sum, map_sum] at hrepr
    rw [hrepr]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hdegne (h ▸ (Finset.mem_filter.mp hj).2)
    rw [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hji.symm, smul_zero]
  have hCCinv : ∀ i j, ∑ q : Fin (Fintype.card Q), C i q * Cinv q j = if i = j then 1 else 0 := by
    intro i j
    have h1 : basis i = ∑ j' : I, (∑ q : Fin (Fintype.card Q), C i q * Cinv q j') • basis j' := by
      rw [hCsum i]
      simp_rw [hCinv_sum, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [← Finset.sum_smul]
    have h2 := congrArg (fun x : H => (Finsupp.applyAddHom j) (basis.repr x)) h1
    rw [Finsupp.applyAddHom_apply, Module.Basis.repr_self, Finsupp.single_apply, map_sum,
      map_sum] at h2
    have hrhs : ∑ j' : I,
        (Finsupp.applyAddHom j) (basis.repr ((∑ q : Fin (Fintype.card Q), C i q * Cinv q j') • basis j')) =
        ∑ q : Fin (Fintype.card Q), C i q * Cinv q j := by
      rw [Finset.sum_eq_single j]
      · simp [Module.Basis.repr_self]
      · intro j' _ hj'
        rw [Finsupp.applyAddHom_apply, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hj'.symm, smul_zero]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hrhs] at h2
    exact h2.symm
  have hCinvC : ∀ q r, ∑ i : I, Cinv q i * C i r = if q = r then 1 else 0 := by
    intro q r
    have h1 : ∑ r' : Fin (Fintype.card Q),
        ((∑ i : I, Cinv q i * C i r') - (if q = r' then 1 else 0)) • change (qbasis r') = 0 := by
      have h2 : change (qbasis q) =
          ∑ r' : Fin (Fintype.card Q), (∑ i : I, Cinv q i * C i r') • change (qbasis r') := by
        rw [hCinv_sum q]
        simp_rw [hCsum, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ => ?_
        rw [← Finset.sum_smul]
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← h2]
      have h3 : ∑ r' : Fin (Fintype.card Q),
          (if q = r' then (1 : ℂ) else 0) • change (qbasis r') = change (qbasis q) := by
        rw [Finset.sum_eq_single q]
        · simp
        · intro r' _ hr'; simp [hr'.symm]
        · intro h; exact (h (Finset.mem_univ q)).elim
      rw [h3, sub_self]
    have hcoeff := (linearIndependent_iff'.mp hqC_li) Finset.univ
      (fun r' => (∑ i : I, Cinv q i * C i r') - (if q = r' then 1 else 0)) h1 r (Finset.mem_univ r)
    exact sub_eq_zero.mp hcoeff
  have hC_one : ∀ q, C oneIndex q = if q = qOne then 1 else 0 := by
    intro q
    have h1 : ∑ r : Fin (Fintype.card Q),
        (C oneIndex r - if r = qOne then 1 else 0) • change (qbasis r) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hCsum oneIndex, _one]
      have h2 : ∑ r : Fin (Fintype.card Q),
          (if r = qOne then (1 : ℂ) else 0) • change (qbasis r) = (1 : H) := by
        rw [Finset.sum_eq_single qOne]
        · simp [hqOne, hchange_one]
        · intro r _ hr; simp [hr]
        · intro h; exact (h (Finset.mem_univ qOne)).elim
      rw [h2, sub_self]
    have hcoeff := (linearIndependent_iff'.mp hqC_li) Finset.univ
      (fun r => C oneIndex r - if r = qOne then 1 else 0) h1 q (Finset.mem_univ q)
    exact sub_eq_zero.mp hcoeff
  have hCinv_one : ∀ i, Cinv qOne i = if i = oneIndex then 1 else 0 := by
    intro i
    change basis.repr (change (qbasis qOne)) i = _
    rw [hqOne, hchange_one, ← _one, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = oneIndex
    · subst h; simp
    · simp [h, Ne.symm h]
  exact ⟨Fintype.card Q, qbasis, qOne, qdeg, C, Cinv, hqOne,
    fun q => ⟨bPiece (eFin.symm q).1.1 (eFin.symm q).2, hqbasis_apply q⟩,
    hCdeg, hCinv_deg, hCsum, hCinv_sum, hCCinv, hCinvC, hC_one, hCinv_one⟩

private theorem cdf_dual_basis_change_eq
    {I Q : Type*} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
    (C : I → Q → ℂ) (Cinv : Q → I → ℂ)
    (hCCinv : ∀ i j, ∑ q : Q, C i q * Cinv q j = if i = j then 1 else 0)
    (hCinvC : ∀ q r, ∑ i : I, Cinv q i * C i r = if q = r then 1 else 0)
    (PQ : Q → Q → ℂ) (DQ : Q → Q → ℂ) (DI : I → I → ℂ)
    (hPQ : ∀ qb qa, ∑ qc : Q, PQ qb qc * DQ qc qa = if qb = qa then 1 else 0)
    (hPI : ∀ b a, ∑ c : I, (∑ qb : Q, ∑ qc : Q, C b qb * C c qc * PQ qb qc) * DI c a =
      if b = a then 1 else 0) :
    (∀ s qa, ∑ c : I, ∑ a : I, C c s * DI c a * C a qa = DQ s qa) ∧
    (∀ c a, DI c a = ∑ s : Q, ∑ qa : Q, Cinv s c * DQ s qa * Cinv qa a) := by
  let MC : Matrix I Q ℂ := Matrix.of C
  let MCinv : Matrix Q I ℂ := Matrix.of Cinv
  let MP : Matrix Q Q ℂ := Matrix.of PQ
  let MDQ : Matrix Q Q ℂ := Matrix.of DQ
  let MDI : Matrix I I ℂ := Matrix.of DI
  have h1 : MC * MCinv = 1 := by
    ext i j; simpa [MC, MCinv, Matrix.mul_apply, Matrix.one_apply] using hCCinv i j
  have h2 : MCinv * MC = 1 := by
    ext q r; simpa [MC, MCinv, Matrix.mul_apply, Matrix.one_apply] using hCinvC q r
  have h3 : MP * MDQ = 1 := by
    ext qb qa; simpa [MP, MDQ, Matrix.mul_apply, Matrix.one_apply] using hPQ qb qa
  have h3' : MDQ * MP = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl Q)).mp h3
  have h4 : (MC * MP * MC.transpose) * MDI = 1 := by
    ext b a
    have hmul : ∀ c, (MC * MP * MC.transpose) b c = ∑ qb : Q, ∑ qc : Q, C b qb * C c qc * PQ qb qc := by
      intro c
      simp only [MC, MP, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun qb _ => Finset.sum_congr rfl fun qc _ => by ring
    change ∑ c : I, (MC * MP * MC.transpose) b c * MDI c a = (1 : Matrix I I ℂ) b a
    simp_rw [hmul]
    simpa [MDI, Matrix.one_apply] using hPI b a
  have hmainM : MC.transpose * MDI * MC = MDQ := by
    calc MC.transpose * MDI * MC
        = (MDQ * MP) * (MC.transpose * MDI * MC) := by rw [h3', Matrix.one_mul]
      _ = MDQ * (MCinv * MC) * MP * MC.transpose * MDI * MC := by
          rw [h2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = MDQ * MCinv * ((MC * MP * MC.transpose) * MDI) * MC := by
          simp only [Matrix.mul_assoc]
      _ = MDQ * (MCinv * MC) := by rw [h4, Matrix.mul_one, Matrix.mul_assoc]
      _ = MDQ := by rw [h2, Matrix.mul_one]
  have hinvM : MDI = MCinv.transpose * MDQ * MCinv := by
    have ht : MCinv.transpose * MC.transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc MDI = 1 * MDI * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (MCinv.transpose * MC.transpose) * MDI * (MC * MCinv) := by rw [ht, h1]
      _ = MCinv.transpose * (MC.transpose * MDI * MC) * MCinv := by
          simp only [Matrix.mul_assoc]
      _ = MCinv.transpose * MDQ * MCinv := by rw [hmainM]
  refine ⟨fun s qa => ?_, fun c a => ?_⟩
  · have h := congrFun (congrFun hmainM s) qa
    simp only [MC, MDI, MDQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    exact h
  · have h := congrFun (congrFun hinvM c) a
    simp only [MCinv, MDI, MDQ, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    exact h

private theorem cdf_oddInv_swap_adj {α : Type*} [LinearOrder α] (odd : α → Bool)
    (l₁ l₂ : List α) (a b : α) :
    (-1 : ℂ) ^ descendantOddInv odd (l₁ ++ b :: a :: l₂) =
      (if odd a = true ∧ odd b = true ∧ a ≠ b then (-1 : ℂ) else 1) *
        (-1 : ℂ) ^ descendantOddInv odd (l₁ ++ a :: b :: l₂) := by
  have haux : ∀ (l : List α) (x y : α) (r : List α),
      descendantOddInv odd (l ++ x :: y :: r) =
        (l.tails.dropLast.map fun t =>
          match t with
          | [] => 0
          | i :: rest =>
            if odd i then (rest ++ x :: y :: r).countP (fun j => odd j && decide (j < i)) else 0).sum +
        (if odd x then (if odd y && decide (y < x) then 1 else 0) +
            r.countP (fun j => odd j && decide (j < x)) else 0) +
        (if odd y then r.countP (fun j => odd j && decide (j < y)) else 0) +
        descendantOddInv odd r := by
    intro l
    induction l with
    | nil =>
      intro x y r
      simp [descendantOddInv_def, List.tails, List.countP_cons, add_assoc, add_comm]
    | cons z zs ih =>
      intro x y r
      have h1 : descendantOddInv odd ((z :: zs) ++ x :: y :: r) =
          (if odd z then (zs ++ x :: y :: r).countP (fun j => odd j && decide (j < z)) else 0) +
            descendantOddInv odd (zs ++ x :: y :: r) := by
        simp [descendantOddInv_def, List.tails]
      have h2 : ((z :: zs).tails.dropLast.map fun t =>
          match t with
          | [] => 0
          | i :: rest =>
            if odd i then (rest ++ x :: y :: r).countP (fun j => odd j && decide (j < i)) else 0).sum =
          (if odd z then (zs ++ x :: y :: r).countP (fun j => odd j && decide (j < z)) else 0) +
          (zs.tails.dropLast.map fun t =>
            match t with
            | [] => 0
            | i :: rest =>
              if odd i then (rest ++ x :: y :: r).countP (fun j => odd j && decide (j < i)) else 0).sum := by
        cases zs with
        | nil => simp [List.tails, List.dropLast]
        | cons w ws =>
          simp only [List.tails, List.dropLast, List.map_cons, List.sum_cons]
      rw [h1, ih, h2]
      omega
  have hprefix :
      (l₁.tails.dropLast.map fun t =>
        match t with
        | [] => 0
        | i :: rest =>
          if odd i then (rest ++ b :: a :: l₂).countP (fun j => odd j && decide (j < i)) else 0).sum =
      (l₁.tails.dropLast.map fun t =>
        match t with
        | [] => 0
        | i :: rest =>
          if odd i then (rest ++ a :: b :: l₂).countP (fun j => odd j && decide (j < i)) else 0).sum := by
    congr 1
    refine List.map_congr_left fun t _ => ?_
    cases t with
    | nil => rfl
    | cons i rest =>
      by_cases hi : odd i = true
      · simp only [hi, ↓reduceIte]
        have hp : List.Perm (rest ++ b :: a :: l₂) (rest ++ a :: b :: l₂) :=
          List.Perm.append_left rest (List.Perm.swap a b l₂)
        exact hp.countP_eq _
      · simp [hi]
  rw [haux l₁ b a l₂, haux l₁ a b l₂, hprefix]
  by_cases ha : odd a = true <;> by_cases hb : odd b = true
  · by_cases hab : a = b
    · subst hab; simp [ha]
    · simp only [ha, hb, hab, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Bool.true_and]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hnot : ¬ b < a := not_lt.mpr (le_of_lt hlt)
        simp only [hlt, hnot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hEq :
            (l₁.tails.dropLast.map fun t =>
              match t with
              | [] => 0
              | i :: rest =>
                if odd i then (rest ++ a :: b :: l₂).countP (fun j => odd j && decide (j < i)) else 0).sum +
              (1 + l₂.countP (fun j => odd j && decide (j < b))) +
              l₂.countP (fun j => odd j && decide (j < a)) + descendantOddInv odd l₂ =
            ((l₁.tails.dropLast.map fun t =>
              match t with
              | [] => 0
              | i :: rest =>
                if odd i then (rest ++ a :: b :: l₂).countP (fun j => odd j && decide (j < i)) else 0).sum +
              l₂.countP (fun j => odd j && decide (j < a)) +
              l₂.countP (fun j => odd j && decide (j < b)) + descendantOddInv odd l₂) + 1 := by omega
        rw [hEq, pow_succ, mul_comm]
      · have hnot : ¬ a < b := not_lt.mpr (le_of_lt hgt)
        simp only [hgt, hnot, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hEq :
            (l₁.tails.dropLast.map fun t =>
              match t with
              | [] => 0
              | i :: rest =>
                if odd i then (rest ++ a :: b :: l₂).countP (fun j => odd j && decide (j < i)) else 0).sum +
              (1 + l₂.countP (fun j => odd j && decide (j < a))) +
              l₂.countP (fun j => odd j && decide (j < b)) + descendantOddInv odd l₂ =
            ((l₁.tails.dropLast.map fun t =>
              match t with
              | [] => 0
              | i :: rest =>
                if odd i then (rest ++ a :: b :: l₂).countP (fun j => odd j && decide (j < i)) else 0).sum +
              l₂.countP (fun j => odd j && decide (j < b)) +
              l₂.countP (fun j => odd j && decide (j < a)) + descendantOddInv odd l₂) + 1 := by omega
        rw [hEq, pow_succ]
        ring
  · simp [ha, hb, add_comm]
  · simp [ha, hb, add_comm]
  · simp [ha, hb, add_comm]

open scoped Classical in
private theorem cdf_mem_powerFiber {Q : Type*} [Fintype Q] [LinearOrder Q]
    (p : ℕ →₀ ℕ) (mQ : (ℕ ×ₗ Q) →₀ ℕ) :
    mQ ∈ cdfPowerFiber Q p ↔ mQ.mapDomain (fun j : ℕ ×ₗ Q => (ofLex j).1) = p := by
  let fstQ : ℕ ×ₗ Q → ℕ := fun j => (ofLex j).1
  have hmap_toFinsupp : ∀ l : List (ℕ ×ₗ Q),
      (Multiset.toFinsupp (l : Multiset (ℕ ×ₗ Q))).mapDomain fstQ =
        Multiset.toFinsupp ((l.map fstQ : List ℕ) : Multiset ℕ) := by
    intro l
    induction l with
    | nil =>
      change (0 : (ℕ ×ₗ Q) →₀ ℕ).mapDomain fstQ = 0
      exact Finsupp.mapDomain_zero
    | cons x xs ih =>
      have h1 : ((x :: xs : List (ℕ ×ₗ Q)) : Multiset (ℕ ×ₗ Q)) = {x} + (xs : Multiset (ℕ ×ₗ Q)) := rfl
      have h2 : (((x :: xs).map fstQ : List ℕ) : Multiset ℕ) =
          {fstQ x} + ((xs.map fstQ : List ℕ) : Multiset ℕ) := rfl
      rw [h1, h2, map_add, map_add, Multiset.toFinsupp_singleton, Multiset.toFinsupp_singleton,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
  have hsort_toFinsupp : ∀ (q : ℕ →₀ ℕ),
      Multiset.toFinsupp ((q.toMultiset.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = q := by
    intro q
    rw [Multiset.sort_eq]
    ext n
    simp
  let ks : List ℕ := p.toMultiset.sort (· ≤ ·)
  constructor
  · intro hm
    simp only [cdfPowerFiber, Finset.mem_image, Finset.mem_univ, true_and] at hm
    obtain ⟨f, rfl⟩ := hm
    change (Multiset.toFinsupp ((List.ofFn fun r : Fin ks.length =>
        (toLex (ks.get r, f r) : ℕ ×ₗ Q)) : Multiset (ℕ ×ₗ Q))).mapDomain fstQ = p
    rw [hmap_toFinsupp]
    have hmap : (List.ofFn fun r : Fin ks.length => (toLex (ks.get r, f r) : ℕ ×ₗ Q)).map fstQ = ks := by
      rw [List.map_ofFn]
      exact List.ofFn_get ks
    rw [hmap]
    exact hsort_toFinsupp p
  · intro hmp
    simp only [cdfPowerFiber, Finset.mem_image, Finset.mem_univ, true_and]
    let u0 : List (ℕ ×ₗ Q) := mQ.toMultiset.sort (· ≤ ·)
    have hu0_pw : u0.Pairwise (· ≤ ·) := Multiset.pairwise_sort mQ.toMultiset (· ≤ ·)
    have hmap_pw : (u0.map fstQ).Pairwise (· ≤ ·) :=
      hu0_pw.map fstQ (fun a b hab => by
        rcases (Prod.Lex.le_iff (x := a) (y := b)).mp hab with hlt | ⟨heq, _⟩
        · exact le_of_lt hlt
        · exact le_of_eq heq)
    have hks_pw : ks.Pairwise (· ≤ ·) := Multiset.pairwise_sort p.toMultiset (· ≤ ·)
    have hperm : List.Perm (u0.map fstQ) ks := by
      rw [← Multiset.coe_eq_coe]
      have h1 : ((u0.map fstQ : List ℕ) : Multiset ℕ) = mQ.toMultiset.map fstQ := by
        change (u0 : Multiset (ℕ ×ₗ Q)).map fstQ = _
        rw [Multiset.sort_eq]
      have h2 : mQ.toMultiset.map fstQ = (mQ.mapDomain fstQ).toMultiset := by
        have := hmap_toFinsupp u0
        have hu0_eq : Multiset.toFinsupp (u0 : Multiset (ℕ ×ₗ Q)) = mQ := by
          rw [Multiset.sort_eq]; ext x; simp
        rw [hu0_eq] at this
        have h3 := congrArg Finsupp.toMultiset this
        simpa [h1] using h3.symm
      rw [h1, h2, hmp, Multiset.sort_eq]
    have hmap_eq : u0.map fstQ = ks :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hmap_pw hks_pw
    have hlen : ks.length = u0.length := by
      rw [← hmap_eq, List.length_map]
    refine ⟨fun r => (ofLex (u0.get (r.cast hlen))).2, ?_⟩
    have hl_eq : (List.ofFn fun r : Fin ks.length =>
        (toLex (ks.get r, (ofLex (u0.get (r.cast hlen))).2) : ℕ ×ₗ Q)) = u0 := by
      refine List.ext_get (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
      have hi_ks : i < ks.length := by omega
      rw [List.get_ofFn]
      have hfst : ks.get ⟨i, hi_ks⟩ = (ofLex (u0.get ⟨i, hi2⟩)).1 := by
        have hget : (u0.map fstQ)[i]'(by rw [List.length_map]; exact hi2) = ks[i]'hi_ks := by
          simp only [hmap_eq]
        simpa [List.get_eq_getElem, fstQ] using hget.symm
      exact Equiv.injective ofLex (Prod.ext hfst rfl)
    rw [hl_eq, Multiset.sort_eq]
    ext x
    simp

open scoped Classical in
private theorem cdf_complexOrdinaryNovikovPotential_eq_sum_rational
    (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c)
    {M : ℕ} (qbasis : Module.Basis (Fin M) ℚ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ))
    (qdeg : Fin M → ℕ) (hqHom : ∀ q, ∃ c, qbasis q = DirectSum.of _ (qdeg q) c)
    (C : I → Fin M → ℂ) (hCdeg : ∀ i q, C i q ≠ 0 → qdeg q = degree i)
    (hCsum : ∀ i, basis i = ∑ q : Fin M,
      C i q • DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) (qbasis q))
    (m : (ℕ ×ₗ I) →₀ ℕ) :
    let oddI (a : I) := decide (degree a % 2 = 1)
    let oddQ (q : Fin M) := decide (qdeg q % 2 = 1)
    let F_I := complexOrdinaryNovikovPotential Y (fun j : ℕ ×ₗ I => basis j.2)
      Prod.fst (fun j => oddI j.2) N A hA (fun j => degree j.2) (fun j => _homogeneous j.2)
    let F_Q := ordinaryNovikovDescendantPotential Y N A hA
      (fun j : ℕ ×ₗ Fin M => qbasis j.2) Prod.fst (fun j => oddQ j.2)
      (fun j r h => by
        obtain ⟨c, hc⟩ := hqHom j.2
        have hr : r = qdeg j.2 := by
          by_contra hne; apply h; rw [hc]; exact DirectSum.of_eq_of_ne _ _ _ hne
        rw [hr])
    F_I m = ∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fun j : ℕ ×ₗ I => (ofLex j).1),
      cdfTransCoeff C oddI oddQ m mQ • F_Q mQ := by
  intro oddI oddQ F_I F_Q
  let fstI : ℕ ×ₗ I → ℕ := fun j => (ofLex j).1
  let sndI : ℕ ×ₗ I → I := fun j => (ofLex j).2
  let fstQ : ℕ ×ₗ Fin M → ℕ := fun j => (ofLex j).1
  let sndQ : ℕ ×ₗ Fin M → Fin M := fun j => (ofLex j).2
  let oddI' : ℕ ×ₗ I → Bool := fun j => oddI (sndI j)
  let oddQ' : ℕ ×ₗ Fin M → Bool := fun j => oddQ (sndQ j)
  let Mmat : (ℕ ×ₗ I) → (ℕ ×ₗ Fin M) → ℂ :=
    fun j₁ j₂ => if fstI j₁ = fstQ j₂ then C (sndI j₁) (sndQ j₂) else 0
  have hMmat_odd : ∀ j₁ j₂, Mmat j₁ j₂ ≠ 0 → oddQ' j₂ = oddI' j₁ := by
    intro j₁ j₂ hne
    dsimp only [Mmat] at hne
    split_ifs at hne with h1
    · dsimp only [oddQ', oddI', oddQ, oddI]
      rw [hCdeg (sndI j₁) (sndQ j₂) hne]
    · exact (hne rfl).elim
  have hlistProdM_len : ∀ (l : List (ℕ ×ₗ I)) (u : List (ℕ ×ₗ Fin M)),
      descendantListProdM Mmat l u ≠ 0 → l.length = u.length := by
    intro l
    induction l with
    | nil => intro u h; cases u with | nil => rfl | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
    | cons a as ih =>
      intro u h; cases u with
      | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
      | cons b bs =>
        simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
        simp [ih bs (right_ne_zero_of_mul h)]
  have hlistProdM_fst : ∀ (l : List (ℕ ×ₗ I)) (u : List (ℕ ×ₗ Fin M)),
      descendantListProdM Mmat l u ≠ 0 → l.map fstI = u.map fstQ := by
    intro l
    induction l with
    | nil => intro u h; cases u with | nil => rfl | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
    | cons a as ih =>
      intro u h; cases u with
      | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
      | cons b bs =>
        simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
        have hab : Mmat a b ≠ 0 := left_ne_zero_of_mul h
        have h1 : fstI a = fstQ b := by
          by_contra hne; exact hab (by simp [Mmat, hne])
        simp only [List.map_cons, h1, ih bs (right_ne_zero_of_mul h)]
  have hlistProdM_countP : ∀ (l : List (ℕ ×ₗ I)) (u : List (ℕ ×ₗ Fin M)),
      descendantListProdM Mmat l u ≠ 0 → l.countP oddI' = u.countP oddQ' := by
    intro l
    induction l with
    | nil => intro u h; cases u with | nil => rfl | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
    | cons a as ih =>
      intro u h; cases u with
      | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
      | cons b bs =>
        simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
        rw [List.countP_cons, List.countP_cons, hMmat_odd a b (left_ne_zero_of_mul h),
          ih bs (right_ne_zero_of_mul h)]
  have hlistProdM_append : ∀ (l₁ l₂ : List (ℕ ×ₗ I)) (u₁ u₂ : List (ℕ ×ₗ Fin M)),
      l₁.length = u₁.length →
      descendantListProdM Mmat (l₁ ++ l₂) (u₁ ++ u₂) =
        descendantListProdM Mmat l₁ u₁ * descendantListProdM Mmat l₂ u₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ u₁ u₂ h; cases u₁ with | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] | cons _ _ => simp at h
    | cons a as ih =>
      intro l₂ u₁ u₂ h; cases u₁ with
      | nil => simp at h
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        simp only [List.cons_append, descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil, ih l₂ bs u₂ h, mul_assoc]
  have hlistProdM_ofFn : ∀ (w : List (ℕ ×ₗ I)) (f : Fin w.length → Fin M),
      (∏ r : Fin w.length, C (sndI (w.get r)) (f r)) =
        descendantListProdM Mmat w (List.ofFn fun r : Fin w.length => (toLex (fstI (w.get r), f r) : ℕ ×ₗ Fin M)) := by
    intro w
    induction w with
    | nil =>
      intro f
      change (∏ r : Fin 0, C (sndI (([] : List (ℕ ×ₗ I)).get r)) (f r)) = descendantListProdM Mmat [] []
      simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
    | cons a as ih =>
      intro f
      have hof : (List.ofFn fun r : Fin (a :: as).length =>
            (toLex (fstI ((a :: as).get r), f r) : ℕ ×ₗ Fin M)) =
          toLex (fstI a, f 0) :: List.ofFn fun r : Fin as.length =>
            (toLex (fstI (as.get r), f r.succ) : ℕ ×ₗ Fin M) := by
        exact List.ofFn_succ
      rw [hof]
      have hprod_succ : (∏ r : Fin (a :: as).length, C (sndI ((a :: as).get r)) (f r)) =
          C (sndI a) (f 0) * ∏ r : Fin as.length, C (sndI (as.get r)) (f r.succ) := by
        exact Fin.prod_univ_succ (fun r : Fin (as.length + 1) => C (sndI ((a :: as).get r)) (f r))
      rw [hprod_succ]
      simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil, Mmat, fstQ, sndQ, ofLex_toLex, ↓reduceIte]
      congr 1
      exact ih (fun r => f r.succ)
  -- Helper: adjacent swap on `T(u) = ∑ l ∈ perm(m), (-1)^oddInv l * listProdM Mmat l u`
  let T (u : List (ℕ ×ₗ Fin M)) : ℂ :=
    ∑ l ∈ m.toMultiset.toList.permutations.toFinset,
      (-1 : ℂ) ^ descendantOddInv oddI' l * descendantListProdM Mmat l u
  have hT_swap : (∀ j, oddI' j = true → m j ≤ 1) →
      ∀ (u₁ u₂ : List (ℕ ×ₗ Fin M)) (x y : ℕ ×ₗ Fin M),
        T (u₁ ++ y :: x :: u₂) =
          (if oddQ' x = true ∧ oddQ' y = true then (-1 : ℂ) else 1) *
            T (u₁ ++ x :: y :: u₂) := by
    intro hvalidI u₁ u₂ x y
    let k := u₁.length
    let swapAt (l : List (ℕ ×ₗ I)) : List (ℕ ×ₗ I) :=
      if h : k + 1 < l.length then
        l.take k ++ l.get ⟨k + 1, h⟩ :: l.get ⟨k, by omega⟩ :: l.drop (k + 2)
      else l
    have hsplit : ∀ (l : List (ℕ ×ₗ I)) (h : k + 1 < l.length),
        l = l.take k ++ l.get ⟨k, by omega⟩ :: l.get ⟨k + 1, h⟩ :: l.drop (k + 2) := by
      intro l h
      have h1 : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
      have h2 : l.drop k = l.get ⟨k, by omega⟩ :: l.drop (k + 1) := by
        simp [List.get_eq_getElem]
      have h3 : l.drop (k + 1) = l.get ⟨k + 1, h⟩ :: l.drop (k + 2) := by
        simp [List.get_eq_getElem]
      calc l = l.take k ++ l.drop k := h1
        _ = l.take k ++ l.get ⟨k, by omega⟩ :: l.get ⟨k + 1, h⟩ :: l.drop (k + 2) := by rw [h2, h3]
    have hswap_perm : ∀ l, List.Perm (swapAt l) l := by
      intro l
      dsimp only [swapAt]
      split_ifs with h
      · conv_rhs => rw [hsplit l h]
        exact List.Perm.append_left _ (List.Perm.swap _ _ _)
      · exact List.Perm.refl l
    have hswap_inv : ∀ l, swapAt (swapAt l) = l := by
      intro l
      by_cases h : k + 1 < l.length
      · have hs1 : swapAt l = l.take k ++ l.get ⟨k + 1, h⟩ :: l.get ⟨k, by omega⟩ :: l.drop (k + 2) := by
          dsimp only [swapAt]; exact dite_eq_left h
        have hlen_s : (swapAt l).length = l.length := (hswap_perm l).length_eq
        have h' : k + 1 < (swapAt l).length := by omega
        have hs2 : swapAt (swapAt l) =
            (swapAt l).take k ++ (swapAt l).get ⟨k + 1, h'⟩ ::
              (swapAt l).get ⟨k, by omega⟩ :: (swapAt l).drop (k + 2) := by
          dsimp only [swapAt]; exact dite_eq_left h'
        rw [hs2]
        have htk : (l.take k).length = k := List.length_take_of_le (by omega)
        have ht : (swapAt l).take k = l.take k := by
          rw [hs1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hg0 : (swapAt l).get ⟨k, by omega⟩ = l.get ⟨k + 1, h⟩ := by
          have : (swapAt l)[k]'(by omega) = l[k + 1]'h := by
            have hge : (l.take k).length ≤ k := by omega
            simp only [hs1, List.getElem_append_right hge, htk]
            simp [List.get_eq_getElem]
          simpa [List.get_eq_getElem] using this
        have hg1 : (swapAt l).get ⟨k + 1, h'⟩ = l.get ⟨k, by omega⟩ := by
          have : (swapAt l)[k + 1]'h' = l[k]'(by omega) := by
            have hge : (l.take k).length ≤ k + 1 := by omega
            simp only [hs1, List.getElem_append_right hge, htk]
            simp [List.get_eq_getElem]
          simpa [List.get_eq_getElem] using this
        have hd : (swapAt l).drop (k + 2) = l.drop (k + 2) := by
          rw [hs1, List.drop_append, List.drop_eq_nil_of_le (by omega : (l.take k).length ≤ k + 2), htk]
          simp
        rw [ht, hg0, hg1, hd]
        exact (hsplit l h).symm
      · have hs1 : swapAt l = l := by
          dsimp only [swapAt]; exact dite_eq_right h
        rw [hs1, hs1]
    dsimp only [T]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun l _ => swapAt l) ?_ ?_ ?_ ?_
    · intro l hl
      rw [List.mem_toFinset, List.mem_permutations] at hl ⊢
      exact (hswap_perm l).trans hl
    · intro l₁ _ l₂ _ heq
      have := congrArg swapAt heq
      rwa [hswap_inv, hswap_inv] at this
    · intro l hl
      refine ⟨swapAt l, ?_, hswap_inv l⟩
      rw [List.mem_toFinset, List.mem_permutations] at hl ⊢
      exact (hswap_perm l).trans hl
    · intro l hl
      by_cases hlen : k + 1 < l.length
      · let a := l.get ⟨k, by omega⟩
        let b := l.get ⟨k + 1, hlen⟩
        have hl_eq : l = l.take k ++ a :: b :: l.drop (k + 2) := hsplit l hlen
        have hs_eq : swapAt l = l.take k ++ b :: a :: l.drop (k + 2) := by
          simp [swapAt, hlen, a, b]
        have htk : (l.take k).length = u₁.length := List.length_take_of_le (by omega)
        have hprod_eq : descendantListProdM Mmat (swapAt l) (u₁ ++ x :: y :: u₂) =
            descendantListProdM Mmat l (u₁ ++ y :: x :: u₂) := by
          conv_lhs => rw [hs_eq]
          conv_rhs => rw [hl_eq]
          rw [hlistProdM_append _ _ _ _ htk, hlistProdM_append _ _ _ _ htk]
          simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
          ring
        by_cases h0 : descendantListProdM Mmat l (u₁ ++ y :: x :: u₂) = 0
        · rw [hprod_eq, h0, mul_zero, mul_zero, mul_zero]
        · have h0' : descendantListProdM Mmat (l.take k) u₁ *
              (Mmat a y * (Mmat b x * descendantListProdM Mmat (l.drop (k + 2)) u₂)) ≠ 0 := by
            rwa [hl_eq, hlistProdM_append _ _ _ _ htk, descendantListProdM_cons_cons, descendantListProdM_cons_cons] at h0
          have hMay : Mmat a y ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul h0')
          have hMbx : Mmat b x ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul h0'))
          have ha_odd : oddI' a = oddQ' y := (hMmat_odd a y hMay).symm
          have hb_odd : oddI' b = oddQ' x := (hMmat_odd b x hMbx).symm
          have hne_of_odd : oddI' a = true → oddI' b = true → a ≠ b := by
            intro hao _ hab
            have hcnt_ge : 2 ≤ l.count a := by
              conv_rhs => rw [hl_eq]
              rw [List.count_append, List.count_cons, List.count_cons, ← hab]
              simp
              omega
            have hperm_m : List.Perm l m.toMultiset.toList :=
              List.mem_permutations.mp (List.mem_toFinset.mp hl)
            have hcnt_m : l.count a = m a := by
              rw [hperm_m.count_eq]
              have hc : List.count a m.toMultiset.toList = Multiset.count a (m.toMultiset.toList : Multiset (ℕ ×ₗ I)) := by
                convert (Multiset.coe_count a m.toMultiset.toList).symm
              rw [hc, Multiset.coe_toList, Finsupp.count_toMultiset]
            have hle1 := hvalidI a hao
            omega
          conv_rhs => rw [hs_eq]
          rw [cdf_oddInv_swap_adj oddI' (l.take k) (l.drop (k + 2)) a b, ← hl_eq,
            ← hs_eq, hprod_eq]
          by_cases hx : oddQ' x = true <;> by_cases hy : oddQ' y = true
          · have ha' : oddI' a = true := ha_odd.trans hy
            have hb' : oddI' b = true := hb_odd.trans hx
            have hab : a ≠ b := hne_of_odd ha' hb'
            simp [hx, hy, ha', hb', hab]
          · simp [hx, hy, ha_odd, hb_odd]
          · simp [hx, hy, ha_odd, hb_odd]
          · simp [hx, hy, ha_odd, hb_odd]
      · have hzero1 : descendantListProdM Mmat l (u₁ ++ y :: x :: u₂) = 0 := by
          by_contra hne
          have hlen_eq := hlistProdM_len l (u₁ ++ y :: x :: u₂) hne
          simp at hlen_eq
          omega
        have hzero2 : descendantListProdM Mmat (swapAt l) (u₁ ++ x :: y :: u₂) = 0 := by
          by_contra hne
          have hlen_eq := hlistProdM_len (swapAt l) (u₁ ++ x :: y :: u₂) hne
          rw [(hswap_perm l).length_eq] at hlen_eq
          simp at hlen_eq
          omega
        rw [hzero1, hzero2, mul_zero, mul_zero, mul_zero]
  -- From `hT_swap`, derive `T(u) = (-1)^oddInv u * T(u0)` for valid `mQ`, and `T(u) = 0` for invalid `mQ`
  have hT_perm : (∀ j, oddI' j = true → m j ≤ 1) →
      ∀ (mQ : (ℕ ×ₗ Fin M) →₀ ℕ) (u : List (ℕ ×ₗ Fin M)),
        List.Perm u mQ.toMultiset.toList →
        T u = if ∀ j, oddQ' j = true → mQ j ≤ 1 then
            (-1 : ℂ) ^ descendantOddInv oddQ' u * T (mQ.toMultiset.sort (· ≤ ·))
          else 0 := by
    intro hvalidI mQ u hu
    -- First, induction on `List.Perm` using adjacent swaps: for any `u`, if `u` has no duplicate odd,
    -- `(-1)^oddInv u * T u` is invariant under adjacent swaps (and if `u` has a duplicate odd, `T u = 0`)
    have hinv : ∀ (v₁ v₂ : List (ℕ ×ₗ Fin M)), List.Perm v₁ v₂ →
        ∀ (p : List (ℕ ×ₗ Fin M)), (∀ j, oddQ' j = true → (p ++ v₁).count j ≤ 1) →
        (-1 : ℂ) ^ descendantOddInv oddQ' (p ++ v₁) * T (p ++ v₁) =
          (-1 : ℂ) ^ descendantOddInv oddQ' (p ++ v₂) * T (p ++ v₂) := by
      intro v₁ v₂ hp
      induction hp with
      | nil => intro p _; rfl
      | cons z p' ih =>
        intro pref hv
        simpa [List.append_assoc] using ih (pref ++ [z]) (by simpa [List.append_assoc] using hv)
      | swap x y l =>
        intro pref hv
        have h := hT_swap hvalidI pref l x y
        have hsign := cdf_oddInv_swap_adj oddQ' pref l x y
        rw [h, hsign]
        by_cases hx : oddQ' x = true <;> by_cases hy : oddQ' y = true
        · have hne : x ≠ y := by
            intro heq; subst heq
            have hc := hv x hx
            rw [List.count_append, List.count_cons, List.count_cons] at hc
            simp at hc
            omega
          simp [hx, hy, hne]
        · simp [hx, hy]
        · simp [hx, hy]
        · simp [hx, hy]
      | trans p₁ p₂ ih₁ ih₂ =>
        intro pref hv
        exact (ih₁ pref hv).trans (ih₂ pref fun j hj => by
          rw [← (List.Perm.append_left pref p₁).count_eq]; exact hv j hj)
    have hzero_perm : ∀ (v₁ v₂ : List (ℕ ×ₗ Fin M)), List.Perm v₁ v₂ →
        ∀ (p : List (ℕ ×ₗ Fin M)), T (p ++ v₁) = 0 ↔ T (p ++ v₂) = 0 := by
      intro v₁ v₂ hp
      induction hp with
      | nil => intro _; exact Iff.rfl
      | cons z p' ih =>
        intro pref
        simpa [List.append_assoc] using ih (pref ++ [z])
      | swap x y l =>
        intro pref
        rw [hT_swap hvalidI pref l x y]
        split_ifs <;> simp
      | trans p₁ p₂ ih₁ ih₂ =>
        intro pref
        exact (ih₁ pref).trans (ih₂ pref)
    have hu0_perm : List.Perm u (mQ.toMultiset.sort (· ≤ ·)) := by
      refine hu.trans ?_
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList, Multiset.sort_eq]
    have hcnt_u : ∀ j, u.count j = mQ j := fun j => by
      rw [hu.count_eq]
      have hc : List.count j mQ.toMultiset.toList = Multiset.count j (mQ.toMultiset.toList : Multiset (ℕ ×ₗ Fin M)) := by
        convert (Multiset.coe_count j mQ.toMultiset.toList).symm
      rw [hc, Multiset.coe_toList, Finsupp.count_toMultiset]
    split_ifs with hvalidQ
    · have h1 := hinv u (mQ.toMultiset.sort (· ≤ ·)) hu0_perm [] (fun j hj => by
        simpa [hcnt_u j] using hvalidQ j hj)
      simp only [List.nil_append] at h1
      have hodd_u0 : descendantOddInv oddQ' (mQ.toMultiset.sort (· ≤ ·)) = 0 := by
        have hpw : (mQ.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
          Multiset.pairwise_sort mQ.toMultiset (· ≤ ·)
        have haux : ∀ l : List (ℕ ×ₗ Fin M), l.Pairwise (· ≤ ·) → descendantOddInv oddQ' l = 0 := by
          intro l hpwl
          induction l with
          | nil => simp [descendantOddInv_nil]
          | cons a as ih =>
            rw [List.pairwise_cons] at hpwl
            have hcp0 : as.countP (fun j => oddQ' j && decide (j < a)) = 0 := by
              rw [List.countP_eq_zero]
              intro j hj
              have hle : a ≤ j := hpwl.1 j hj
              simp [not_lt.mpr hle]
            have hstep : descendantOddInv oddQ' (a :: as) =
                (if oddQ' a then as.countP (fun j => oddQ' j && decide (j < a)) else 0) +
                  descendantOddInv oddQ' as := by
              simp [descendantOddInv_def, List.tails]
            rw [hstep, hcp0, ih hpwl.2]
            simp
        exact haux _ hpw
      rw [hodd_u0, pow_zero, one_mul] at h1
      have hsq : (-1 : ℂ) ^ descendantOddInv oddQ' u * (-1 : ℂ) ^ descendantOddInv oddQ' u = 1 := by
        rw [← mul_pow]; norm_num
      calc T u = ((-1 : ℂ) ^ descendantOddInv oddQ' u * (-1 : ℂ) ^ descendantOddInv oddQ' u) * T u := by
            rw [hsq, one_mul]
        _ = (-1 : ℂ) ^ descendantOddInv oddQ' u * ((-1 : ℂ) ^ descendantOddInv oddQ' u * T u) := by ring
        _ = (-1 : ℂ) ^ descendantOddInv oddQ' u * T (mQ.toMultiset.sort (· ≤ ·)) := by rw [h1]
    · push Not at hvalidQ
      obtain ⟨j, hjodd, hjgt⟩ := hvalidQ
      rw [show T u = T ([] ++ u) from rfl, hzero_perm u (mQ.toMultiset.sort (· ≤ ·)) hu0_perm []]
      simp only [List.nil_append]
      -- In a sorted list with count j ≥ 2, two copies of j appear adjacently
      have hsplit_dup : ∀ (l : List (ℕ ×ₗ Fin M)), l.Pairwise (· ≤ ·) → 2 ≤ l.count j →
          ∃ u₁ u₂, l = u₁ ++ j :: j :: u₂ := by
        intro l hpwl hcnt
        induction l with
        | nil => simp at hcnt
        | cons a as ih =>
          rw [List.pairwise_cons] at hpwl
          by_cases ha : a = j
          · rcases ha with rfl
            rw [List.count_cons_self] at hcnt
            cases as with
            | nil => simp at hcnt
            | cons b bs =>
              have hjb : a ≤ b := hpwl.1 b (by simp)
              have hjmem : a ∈ b :: bs := List.count_pos_iff.mp (by omega)
              rcases List.mem_cons.mp hjmem with rfl | hjbs
              · exact ⟨[], bs, rfl⟩
              · have hbj : b ≤ a := (List.pairwise_cons.mp hpwl.2).1 a hjbs
                have heq : b = a := le_antisymm hbj hjb
                subst heq
                exact ⟨[], bs, rfl⟩
          · rw [List.count_cons_of_ne ha] at hcnt
            obtain ⟨u₁, u₂, heq⟩ := ih hpwl.2 hcnt
            exact ⟨a :: u₁, u₂, by simp [heq]⟩
      have hcnt_u0 : (mQ.toMultiset.sort (· ≤ ·)).count j = mQ j := by
        rw [← hu0_perm.count_eq, hcnt_u j]
      obtain ⟨u₁, u₂, hu0_eq⟩ := hsplit_dup _ (Multiset.pairwise_sort mQ.toMultiset (· ≤ ·)) (by omega)
      have hneg := hT_swap hvalidI u₁ u₂ j j
      simp only [hjodd, and_self, ↓reduceIte] at hneg
      rw [← hu0_eq] at hneg
      linear_combination (1 / 2 : ℂ) * hneg
  -- Now compare coefficients at every `d : Δ`
  apply Subtype.ext
  apply TauCeti.NovikovSeries.ext
  intro d
  have hsum_coeff : (∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
      cdfTransCoeff C oddI oddQ m mQ • F_Q mQ).val.coeff d =
      ∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
        cdfTransCoeff C oddI oddQ m mQ * (F_Q mQ).val.coeff d := by
    have hval : (∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
        cdfTransCoeff C oddI oddQ m mQ • F_Q mQ).val =
        ∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
          cdfTransCoeff C oddI oddQ m mQ • (F_Q mQ).val := by
      change (novikovRing ℂ Y.over N A hA).val (∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
        cdfTransCoeff C oddI oddQ m mQ • F_Q mQ) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun mQ _ => ?_
      rfl
    rw [hval, TauCeti.NovikovSeries.coeff_sum]
    refine Finset.sum_congr rfl fun mQ _ => ?_
    exact TauCeti.NovikovSeries.coeff_smul _ _ _
  rw [hsum_coeff]
  have hFI_d : (F_I m).val.coeff d =
      descendantBulkCoefficient oddI' m fun word =>
        if d = 0 ∧ word.length < 3 then 0 else
          (-1 : ℂ) ^ (word.map fstI).sum *
            complexDescendantCorrelator Y word.length (fun i => fstI (word.get i)) d
              (fun i => basis (sndI (word.get i))) :=
    complexOrdinaryNovikovPotential_coeff Y (fun j : ℕ ×ₗ I => basis j.2)
      Prod.fst (fun j => oddI j.2) N A hA (fun j => degree j.2) (fun j => _homogeneous j.2) m d
  have hFQ_d : ∀ mQ, (F_Q mQ).val.coeff d =
      (descendantBulkCoefficient oddQ' mQ (fun word =>
        if d = 0 ∧ word.length < 3 then (0 : ℚ) else
          (-1 : ℚ) ^ (word.map fstQ).sum *
            (descendantCorrelators Y word.length (fun i => fstQ (word.get i))).2 d
              (fun i => qbasis (sndQ (word.get i)))) : ℚ) := fun mQ => by
    have hcompatQ : ∀ (j : ℕ ×ₗ Fin M) (r : ℕ), qbasis j.2 r ≠ 0 → oddQ j.2 = decide (r % 2 = 1) := by
      intro j r h
      obtain ⟨c, hc⟩ := hqHom j.2
      have hr : r = qdeg j.2 := by
        by_contra hne; apply h; rw [hc]; exact DirectSum.of_eq_of_ne _ _ _ hne
      rw [hr]
    have h1 := ordinaryNovikovDescendantPotential_coeff Y N A hA
      (fun j : ℕ ×ₗ Fin M => qbasis j.2) Prod.fst (fun j => oddQ j.2) hcompatQ mQ d
    have h2 := ordinaryRationalDescendantPotentialCoefficient_eq Y
      (fun j : ℕ ×ₗ Fin M => qbasis j.2) Prod.fst (fun j => oddQ j.2) hcompatQ d mQ
    exact h1.trans (congrArg ((↑) : ℚ → ℂ) h2)
  rw [hFI_d]
  simp_rw [hFQ_d]
  -- Multilinear expansion of `complexDescendantCorrelator`
  have hml_expand : ∀ (n : ℕ) (k : Fin n → ℕ) (g : Fin n → I),
      complexDescendantCorrelator Y n k d (fun r => basis (g r)) =
        ∑ f : Fin n → Fin M, (∏ r : Fin n, C (g r) (f r)) *
          ((descendantCorrelators Y n k).2 d (fun r => qbasis (f r)) : ℚ) := by
    intro n k g
    let G := complexDescendantCorrelator Y n k d
    have h1 : (fun r => basis (g r)) =
        (fun r => ∑ q ∈ (Finset.univ : Finset (Fin M)),
          C (g r) q • DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (qbasis q)) := funext fun r => hCsum (g r)
    rw [show complexDescendantCorrelator Y n k d (fun r => basis (g r)) =
        G (fun r => ∑ q ∈ (Finset.univ : Finset (Fin M)),
          C (g r) q • DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
            (qbasis q)) from congrArg G h1]
    rw [G.map_sum_finset]
    rw [show Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin M))) = Finset.univ by
      ext f; simp]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [G.map_smul_univ]
    dsimp only [G]
    rw [show (fun r => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
        (qbasis (f r))) =
        DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) ∘
          (fun r => qbasis (f r)) from rfl]
    rw [complexDescendantCorrelator_rational, smul_eq_mul]
    simp only [RingHom.id_apply]
  -- Check invalid `m` first
  by_cases hvalidI : ∀ j, oddI' j = true → m j ≤ 1
  · -- Both sides when `m` is valid
    let evQ : List (ℕ ×ₗ Fin M) → ℂ := fun u =>
      if d = 0 ∧ u.length < 3 then 0 else
        (-1 : ℂ) ^ (u.map fstQ).sum *
          ((descendantCorrelators Y u.length (fun r => fstQ (u.get r))).2 d
            (fun r => qbasis (sndQ (u.get r))) : ℚ)
    let evQ_rat : List (ℕ ×ₗ Fin M) → ℚ := fun u =>
      if d = 0 ∧ u.length < 3 then 0 else
        (-1 : ℚ) ^ (u.map fstQ).sum *
          (descendantCorrelators Y u.length (fun r => fstQ (u.get r))).2 d
            (fun r => qbasis (sndQ (u.get r)))
    have hevQ_cast : ∀ u, (evQ_rat u : ℂ) = evQ u := fun u => by
      dsimp only [evQ_rat, evQ]
      split_ifs <;> simp
    have hword_expand : ∀ w ∈ m.toMultiset.toList.permutations.toFinset,
        (if d = 0 ∧ w.length < 3 then (0 : ℂ) else
          (-1 : ℂ) ^ (w.map fstI).sum *
            complexDescendantCorrelator Y w.length (fun i => fstI (w.get i)) d
              (fun i => basis (sndI (w.get i)))) =
        ∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
          ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset,
            descendantListProdM Mmat w u * evQ u := by
      intro w hw
      have hw_perm : List.Perm w m.toMultiset.toList :=
        List.mem_permutations.mp (List.mem_toFinset.mp hw)
      have h1 : (if d = 0 ∧ w.length < 3 then (0 : ℂ) else
          (-1 : ℂ) ^ (w.map fstI).sum *
            complexDescendantCorrelator Y w.length (fun i => fstI (w.get i)) d
              (fun i => basis (sndI (w.get i)))) =
          ∑ f : Fin w.length → Fin M,
            descendantListProdM Mmat w (List.ofFn fun r : Fin w.length => (toLex (fstI (w.get r), f r) : ℕ ×ₗ Fin M)) *
              evQ (List.ofFn fun r : Fin w.length => (toLex (fstI (w.get r), f r) : ℕ ×ₗ Fin M)) := by
        split_ifs with hd3
        · symm
          refine Finset.sum_eq_zero fun f _ => ?_
          simp [evQ, hd3]
        · rw [hml_expand, Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hlistProdM_ofFn]
          let u : List (ℕ ×ₗ Fin M) :=
            List.ofFn fun r : Fin w.length => (toLex (fstI (w.get r), f r) : ℕ ×ₗ Fin M)
          have hlen_u : u.length = w.length := List.length_ofFn
          have hfst_u : u.map fstQ = w.map fstI := by
            dsimp only [u]
            rw [List.map_ofFn]
            refine List.ext_get (by simp) fun i hi1 hi2 => by simp [fstQ]
          have hcor_congr : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (k₁ : Fin n₁ → ℕ) (k₂ : Fin n₂ → ℕ)
              (v₁ : Fin n₁ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
              (v₂ : Fin n₂ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ),
              (∀ r : Fin n₁, k₁ r = k₂ (r.cast hn)) → (∀ r : Fin n₁, v₁ r = v₂ (r.cast hn)) →
              (descendantCorrelators Y n₁ k₁).2 d v₁ = (descendantCorrelators Y n₂ k₂).2 d v₂ := by
            rintro n₁ _ rfl k₁ k₂ v₁ v₂ hk hv
            have hk' : k₁ = k₂ := funext hk
            have hv' : v₁ = v₂ := funext hv
            subst hk'; subst hv'; rfl
          have hev_u : evQ u = (-1 : ℂ) ^ (w.map fstI).sum *
              ((descendantCorrelators Y w.length (fun r => fstI (w.get r))).2 d
                (fun r => qbasis (f r)) : ℚ) := by
            have hcor_eq :
                (descendantCorrelators Y u.length (fun r => fstQ (u.get r))).2 d
                  (fun r => qbasis (sndQ (u.get r))) =
                (descendantCorrelators Y w.length (fun r => fstI (w.get r))).2 d
                  (fun r => qbasis (f r)) := by
              refine hcor_congr hlen_u _ _ _ _ (fun r => ?_) (fun r => ?_)
              · have hu_r : u.get r = toLex (fstI (w.get (r.cast hlen_u)), f (r.cast hlen_u)) := by
                  simp [u, List.get_eq_getElem]; rfl
                rw [hu_r]; rfl
              · have hu_r : u.get r = toLex (fstI (w.get (r.cast hlen_u)), f (r.cast hlen_u)) := by
                  simp [u, List.get_eq_getElem]; rfl
                rw [hu_r]; rfl
            dsimp only [evQ]
            rw [ite_eq_right_iff.mpr (fun h => (hd3 ⟨h.1, by omega⟩).elim), hfst_u, hcor_eq]
          rw [hev_u]; ring
      rw [h1]
      -- Now match `∑ f` with `∑ mQ ∈ cdfPowerFiber, ∑ u ∈ perm(mQ)`
      symm
      rw [Finset.sum_sigma' (cdfPowerFiber (Fin M) (m.mapDomain fstI))
        (fun mQ => mQ.toMultiset.toList.permutations.toFinset)
        (fun _ u => descendantListProdM Mmat w u * evQ u)]
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun x => x.2.map fstQ = w.map fstI)]
      have hrest : ∑ x ∈ (Finset.sigma (cdfPowerFiber (Fin M) (m.mapDomain fstI))
            fun mQ => mQ.toMultiset.toList.permutations.toFinset).filter
            (fun x => ¬ x.2.map fstQ = w.map fstI),
          descendantListProdM Mmat w x.2 * evQ x.2 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x.2.map fstQ ≠ w.map fstI := (Finset.mem_filter.mp hx).2
        have hzero : descendantListProdM Mmat w x.2 = 0 := by
          by_contra hz
          exact hne (hlistProdM_fst w x.2 hz).symm
        rw [hzero, zero_mul]
      rw [hrest, add_zero]
      symm
      refine Finset.sum_bij
        (fun f _ =>
          let u : List (ℕ ×ₗ Fin M) :=
            List.ofFn fun r : Fin w.length => (toLex (fstI (w.get r), f r) : ℕ ×ₗ Fin M)
          ⟨Multiset.toFinsupp (u : Multiset (ℕ ×ₗ Fin M)), u⟩) ?_ ?_ ?_ ?_
      · intro f _
        let u : List (ℕ ×ₗ Fin M) :=
          List.ofFn fun r : Fin w.length => (toLex (fstI (w.get r), f r) : ℕ ×ₗ Fin M)
        have hfst_u : u.map fstQ = w.map fstI := by
          dsimp only [u]; rw [List.map_ofFn]
          refine List.ext_get (by simp) fun i hi1 hi2 => by simp [fstQ]
        have hmp : (Multiset.toFinsupp (u : Multiset (ℕ ×ₗ Fin M))).mapDomain fstQ =
            m.mapDomain fstI := by
          have hmap_toF : ∀ l : List (ℕ ×ₗ Fin M),
              (Multiset.toFinsupp (l : Multiset (ℕ ×ₗ Fin M))).mapDomain fstQ =
                Multiset.toFinsupp ((l.map fstQ : List ℕ) : Multiset ℕ) := by
            intro l; induction l with
            | nil => exact Finsupp.mapDomain_zero
            | cons x xs ih =>
              have h1 : ((x :: xs : List (ℕ ×ₗ Fin M)) : Multiset (ℕ ×ₗ Fin M)) =
                  {x} + (xs : Multiset (ℕ ×ₗ Fin M)) := rfl
              have h2 : (((x :: xs).map fstQ : List ℕ) : Multiset ℕ) =
                  {fstQ x} + ((xs.map fstQ : List ℕ) : Multiset ℕ) := rfl
              rw [h1, h2, map_add, map_add, Multiset.toFinsupp_singleton,
                Multiset.toFinsupp_singleton, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
          have hmap_toI : ∀ l : List (ℕ ×ₗ I),
              (Multiset.toFinsupp (l : Multiset (ℕ ×ₗ I))).mapDomain fstI =
                Multiset.toFinsupp ((l.map fstI : List ℕ) : Multiset ℕ) := by
            intro l; induction l with
            | nil => exact Finsupp.mapDomain_zero
            | cons x xs ih =>
              have h1 : ((x :: xs : List (ℕ ×ₗ I)) : Multiset (ℕ ×ₗ I)) =
                  {x} + (xs : Multiset (ℕ ×ₗ I)) := rfl
              have h2 : (((x :: xs).map fstI : List ℕ) : Multiset ℕ) =
                  {fstI x} + ((xs.map fstI : List ℕ) : Multiset ℕ) := rfl
              rw [h1, h2, map_add, map_add, Multiset.toFinsupp_singleton,
                Multiset.toFinsupp_singleton, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
          rw [hmap_toF, hfst_u, ← hmap_toI w]
          congr 1
          rw [show (w : Multiset (ℕ ×ₗ I)) = m.toMultiset from by
            rw [← Multiset.coe_toList m.toMultiset]; exact Multiset.coe_eq_coe.mpr hw_perm]
          ext x; simp
        refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(cdf_mem_powerFiber _ _).mpr hmp, ?_⟩, hfst_u⟩
        rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, Multiset.coe_toList,
          Multiset.toFinsupp_toMultiset]
      · intro f₁ _ f₂ _ heq
        have hu_eq : (List.ofFn fun r : Fin w.length => (toLex (fstI (w.get r), f₁ r) : ℕ ×ₗ Fin M)) =
            (List.ofFn fun r : Fin w.length => (toLex (fstI (w.get r), f₂ r) : ℕ ×ₗ Fin M)) :=
          eq_of_heq (Sigma.mk.inj heq).2
        funext r
        have hget := congrArg (fun l : List (ℕ ×ₗ Fin M) => l[r.val]?) hu_eq
        simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.some.injEq] at hget
        exact congrArg sndQ hget
      · intro x hx
        rcases x with ⟨mQ, u⟩
        have hsig := Finset.mem_sigma.mp (Finset.mem_filter.mp hx).1
        have hfst : u.map fstQ = w.map fstI := (Finset.mem_filter.mp hx).2
        have hlen : u.length = w.length := by
          have := congrArg List.length hfst; simpa using this
        refine ⟨fun r => sndQ (u.get (r.cast hlen.symm)), Finset.mem_univ _, ?_⟩
        have hu_eq : (List.ofFn fun r : Fin w.length =>
            (toLex (fstI (w.get r), sndQ (u.get (r.cast hlen.symm))) : ℕ ×ₗ Fin M)) = u := by
          refine List.ext_get (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
          rw [List.get_ofFn]
          have h1 : (u.map fstQ)[i]'(by rw [List.length_map]; exact hi2) =
              (w.map fstI)[i]'(by rw [List.length_map]; omega) := by
            simp only [hfst]
          have hfst_i : fstI (w.get ⟨i, by omega⟩) = fstQ (u.get ⟨i, hi2⟩) := by
            simpa [List.get_eq_getElem] using h1.symm
          exact Equiv.injective ofLex (Prod.ext hfst_i rfl)
        have hmQ_eq : Multiset.toFinsupp (u : Multiset (ℕ ×ₗ Fin M)) = mQ := by
          have hp : List.Perm u mQ.toMultiset.toList :=
            List.mem_permutations.mp (List.mem_toFinset.mp hsig.2)
          rw [show (u : Multiset (ℕ ×ₗ Fin M)) = mQ.toMultiset from by
            rw [← Multiset.coe_toList mQ.toMultiset]; exact Multiset.coe_eq_coe.mpr hp]
          ext y; simp
        exact Sigma.ext (by dsimp only; rw [hu_eq, hmQ_eq]) (heq_of_eq hu_eq)
      · intro f _; rfl
    -- Now assemble `descendantBulkCoefficient`
    have hnot_forb : ¬ ∃ i ∈ m.support, oddI' i = true ∧ 1 < m i := by
      rintro ⟨i, _, hodd, hgt⟩
      exact absurd (hvalidI i hodd) (by omega)
    unfold descendantBulkCoefficient
    simp only [hnot_forb, ↓reduceIte]
    have hrew : ∑ w ∈ m.toMultiset.toList.permutations.toFinset,
        (-1 : ℚ) ^ (m.toMultiset.toList.countP oddI' * (m.toMultiset.toList.countP oddI' - 1) / 2 +
          descendantOddInv oddI' w) •
          (if d = 0 ∧ w.length < 3 then (0 : ℂ) else
            (-1 : ℂ) ^ (w.map fstI).sum *
              complexDescendantCorrelator Y w.length (fun i => fstI (w.get i)) d
                (fun i => basis (sndI (w.get i)))) =
        ∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
          (-1 : ℂ) ^ (m.toMultiset.toList.countP oddI' * (m.toMultiset.toList.countP oddI' - 1) / 2) *
            ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset, T u * evQ u := by
      have hstep1 : ∑ w ∈ m.toMultiset.toList.permutations.toFinset,
          (-1 : ℚ) ^ (m.toMultiset.toList.countP oddI' * (m.toMultiset.toList.countP oddI' - 1) / 2 +
            descendantOddInv oddI' w) •
            (if d = 0 ∧ w.length < 3 then (0 : ℂ) else
              (-1 : ℂ) ^ (w.map fstI).sum *
                complexDescendantCorrelator Y w.length (fun i => fstI (w.get i)) d
                  (fun i => basis (sndI (w.get i)))) =
          ∑ w ∈ m.toMultiset.toList.permutations.toFinset,
            ∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
              (-1 : ℂ) ^ (m.toMultiset.toList.countP oddI' * (m.toMultiset.toList.countP oddI' - 1) / 2) *
                ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset,
                  ((-1 : ℂ) ^ descendantOddInv oddI' w * descendantListProdM Mmat w u) * evQ u := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [hword_expand w hw, Rat.smul_def, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, pow_add,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun mQ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hstep1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun mQ _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul]
    trans ((m.toMultiset.toList.length.factorial : ℚ)⁻¹ •
      ∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fstI),
        (-1 : ℂ) ^ (m.toMultiset.toList.countP oddI' * (m.toMultiset.toList.countP oddI' - 1) / 2) *
          ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset, T u * evQ u)
    · congr 1
      have hbridge : ∀ (o : ℕ ×ₗ I → Bool) (w : List (ℕ ×ₗ I)),
          (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if o i then rest.countP (fun j => o j && decide (j < i)) else 0).sum =
          descendantOddInv o w := by
        intro o w
        induction w with
        | nil => simp [List.tails, descendantOddInv_nil]
        | cons a as ih =>
          rw [descendantOddInv_cons]
          simp [List.tails, ih]
      have hrew' := hrew
      simp only [← hbridge] at hrew'
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) hrew'
      congr 1
      congr 1
      generalize hgen : x = w
      clear hgen
      induction w with
      | nil => simp [List.tails]
      | cons a as ih =>
        simp [List.tails]
        linear_combination ih
    rw [Rat.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mQ hmQ => ?_
    have hmQ_prof : mQ.mapDomain fstQ = m.mapDomain fstI := (cdf_mem_powerFiber _ _).mp hmQ
    by_cases hvalidQ : ∀ j, oddQ' j = true → mQ j ≤ 1
    · have hnot_forbQ : ¬ ∃ i ∈ mQ.support, oddQ' i = true ∧ 1 < mQ i := by
        rintro ⟨i, _, hodd, hgt⟩
        exact absurd (hvalidQ i hodd) (by omega)
      simp only [hnot_forbQ, ↓reduceIte]
      have htrans_eq : cdfTransCoeff C oddI oddQ m mQ = T (mQ.toMultiset.sort (· ≤ ·)) := by
        simp only [cdfTransCoeff, T, oddI', oddQ', Mmat, fstI, sndI, fstQ, sndQ] at hvalidI hvalidQ hmQ_prof ⊢
        rw [ite_eq_left_iff.mpr (fun hn => (hn ⟨hvalidI, hvalidQ, hmQ_prof.symm⟩).elim)]
      rw [htrans_eq]
      by_cases hT0 : T (mQ.toMultiset.sort (· ≤ ·)) = 0
      · have hsum0 : ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset, T u * evQ u = 0 := by
          refine Finset.sum_eq_zero fun u hu => ?_
          rw [hT_perm hvalidI mQ u (List.mem_permutations.mp (List.mem_toFinset.mp hu)),
            ite_eq_left_iff.mpr (fun hn => (hn hvalidQ).elim), hT0, mul_zero, zero_mul]
        rw [hsum0, hT0, mul_zero, mul_zero, zero_mul]
      · -- Since `T u0 ≠ 0`, `mQ` has the same length and `oddCount` as `m`
        have hex : ∃ l ∈ m.toMultiset.toList.permutations.toFinset,
            (-1 : ℂ) ^ descendantOddInv oddI' l * descendantListProdM Mmat l (mQ.toMultiset.sort (· ≤ ·)) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hT0 (Finset.sum_eq_zero hall)
        obtain ⟨l, hl, hlne⟩ := hex
        have hprodNe := right_ne_zero_of_mul hlne
        have hlPerm : List.Perm l m.toMultiset.toList :=
          List.mem_permutations.mp (List.mem_toFinset.mp hl)
        have huPerm : List.Perm (mQ.toMultiset.sort (· ≤ ·)) mQ.toMultiset.toList := by
          rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_toList]
        have hlen_eq : m.toMultiset.toList.length = mQ.toMultiset.toList.length := by
          rw [← hlPerm.length_eq, ← huPerm.length_eq]
          exact hlistProdM_len l _ hprodNe
        have hodd_eq : m.toMultiset.toList.countP oddI' = mQ.toMultiset.toList.countP oddQ' := by
          rw [← hlPerm.countP_eq, ← huPerm.countP_eq]
          exact hlistProdM_countP l _ hprodNe
        rw [hlen_eq, hodd_eq]
        have hsum_eq : ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset, T u * evQ u =
            T (mQ.toMultiset.sort (· ≤ ·)) *
              ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset,
                (-1 : ℂ) ^ descendantOddInv oddQ' u * evQ u := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [hT_perm hvalidI mQ u (List.mem_permutations.mp (List.mem_toFinset.mp hu)),
            ite_eq_left_iff.mpr (fun hn => (hn hvalidQ).elim)]
          ring
        rw [hsum_eq]
        simp only [Rat.smul_def, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sum,
          Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hevQ_cast u, pow_add]
        refine Eq.trans (by ring : _ = T (mQ.toMultiset.sort (· ≤ ·)) *
          ((mQ.toMultiset.toList.length.factorial : ℂ)⁻¹ *
            ((-1 : ℂ) ^ (mQ.toMultiset.toList.countP oddQ' * (mQ.toMultiset.toList.countP oddQ' - 1) / 2) *
              (-1 : ℂ) ^ descendantOddInv oddQ' u * evQ u))) ?_
        refine congrArg (fun k => T (mQ.toMultiset.sort (· ≤ ·)) *
          ((mQ.toMultiset.toList.length.factorial : ℂ)⁻¹ *
            ((-1 : ℂ) ^ (mQ.toMultiset.toList.countP oddQ' * (mQ.toMultiset.toList.countP oddQ' - 1) / 2) *
              (-1 : ℂ) ^ k * evQ u))) ?_
        generalize hgen : u = w
        clear hgen
        induction w with
        | nil => simp [List.tails, descendantOddInv_nil]
        | cons a as ih =>
          rw [descendantOddInv_cons]
          simp [List.tails, ih]
    · have htrans0 : cdfTransCoeff C oddI oddQ m mQ = 0 := by
        simp only [cdfTransCoeff]
        exact ite_eq_right_iff.mpr (fun h => (hvalidQ h.2.1).elim)
      have hsum0 : ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset, T u * evQ u = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        rw [hT_perm hvalidI mQ u (List.mem_permutations.mp (List.mem_toFinset.mp hu)),
          ite_eq_right_iff.mpr (fun h => (hvalidQ h).elim), zero_mul]
      rw [htrans0, hsum0, mul_zero, mul_zero, zero_mul]
  · -- Invalid `m`: both sides are 0
    have hforb : ∃ i ∈ m.support, oddI' i = true ∧ 1 < m i := by
      push Not at hvalidI
      obtain ⟨j, hjodd, hjgt⟩ := hvalidI
      exact ⟨j, Finsupp.mem_support_iff.mpr (by omega), hjodd, hjgt⟩
    have hlhs0 : descendantBulkCoefficient oddI' m (fun word =>
        if d = 0 ∧ word.length < 3 then (0 : ℂ) else
          (-1 : ℂ) ^ (word.map fstI).sum *
            complexDescendantCorrelator Y word.length (fun i => fstI (word.get i)) d
              (fun i => basis (sndI (word.get i)))) = 0 := by
      unfold descendantBulkCoefficient
      exact ite_eq_left_iff.mpr (fun hn => (hn hforb).elim)
    rw [hlhs0]
    symm
    refine Finset.sum_eq_zero fun mQ _ => ?_
    have ht0 : cdfTransCoeff C oddI oddQ m mQ = 0 := by
      simp only [cdfTransCoeff]
      exact ite_eq_right_iff.mpr (fun h => (hvalidI h.1).elim)
    rw [ht0, zero_mul]

private lemma cdf_sort_prod_eq {α : Type*} [LinearOrder α] {B : Type*} [Ring B]
    (x : α → B) (m : α →₀ ℕ) :
    ((m.toMultiset.sort (· ≤ ·)).map x).prod =
      ((m.support.sort (· ≤ ·)).map fun j => x j ^ m j).prod := by
  let flat : List α := (m.support.sort (· ≤ ·)).flatMap fun j => List.replicate (m j) j
  have hflat_perm : List.Perm flat (m.toMultiset.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    refine Multiset.ext.mpr fun a => ?_
    rw [Multiset.coe_count, Finsupp.count_toMultiset]
    dsimp only [flat]
    rw [List.count_flatMap]
    have hsum_eq : ((m.support.sort (· ≤ ·)).map fun j => (List.replicate (m j) j).count a).sum =
        ∑ j ∈ m.support, (List.replicate (m j) j).count a := by
      have h1 := Finset.sum_map_toList (s := m.support) (f := fun j => (List.replicate (m j) j).count a)
      have hperm_sup : List.Perm (m.support.sort (· ≤ ·)) m.support.toList := by
        rw [← Multiset.coe_eq_coe, Finset.sort_eq, Finset.coe_toList]
      rw [(hperm_sup.map _).sum_eq]
      exact h1
    simp only [Function.comp_def]
    rw [hsum_eq]
    by_cases ha : a ∈ m.support
    · rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja; simp [List.count_replicate, hja]
      · intro h; exact (h ha).elim
    · have hma : m a = 0 := Finsupp.notMem_support_iff.mp ha
      rw [hma]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      simp [List.count_replicate, hja]
  have hflat_pw : flat.Pairwise (· ≤ ·) := by
    have hsup_pw : (m.support.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      (Finset.sortedLT_sort m.support).pairwise.imp le_of_lt
    dsimp only [flat]
    rw [List.pairwise_flatMap]
    refine ⟨fun j _ => List.pairwise_replicate.mpr (Or.inr (le_refl j)), ?_⟩
    refine hsup_pw.imp fun {j₁ j₂} hle => ?_
    intro a ha b hb
    rw [List.mem_replicate] at ha hb
    rw [ha.2, hb.2]
    exact hle
  have hflat_eq : flat = m.toMultiset.sort (· ≤ ·) :=
    hflat_perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      hflat_pw (Multiset.pairwise_sort m.toMultiset (· ≤ ·))
  rw [← hflat_eq]
  dsimp only [flat]
  have hprod_flatMap : ∀ (L : List α) (f : α → List B),
      (L.flatMap f).prod = (L.map fun a => (f a).prod).prod := fun L f => by
    induction L with
    | nil => simp
    | cons a as ih => simp [ih]
  rw [List.map_flatMap, hprod_flatMap]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [List.map_replicate, List.prod_replicate]

open scoped Classical in
private theorem cdf_superDual_diff_one_side.{uB}
    {α : Type} [Fintype α] [LinearOrder α] {B : Type uB} [Ring B]
    (σ : B →+* B) (deg : α → ℕ) (p_par : ZMod 2) (k₀ : ℕ)
    (g : ((ℕ ×ₗ α) →₀ ℕ) → B) (x : (ℕ ×ₗ α) → B) (d : α → B)
    (hg_even : ∀ m, σ (g m) = g m)
    (hg_inv : ∀ m, (¬ ∀ j : ℕ ×ₗ α, (deg (ofLex j).2 : ZMod 2) = 1 → m j ≤ 1) → g m = 0)
    (hx_σ : ∀ j, σ (x j) = (-1 : B) ^ (p_par.val * (deg (ofLex j).2 : ZMod 2).val) * x j)
    (hd_cent : ∀ a b, d a * b = b * d a)
    (hd_par : ∀ a, d a ≠ 0 → (deg a : ZMod 2) = p_par)
    (p : ℕ →₀ ℕ) :
    letI : Ring (CdfSuperDual B) := cdfSuperDualRing σ
    let x' : (ℕ ×ₗ α) → CdfSuperDual B := fun j =>
      ⟨x j, if (ofLex j).1 = k₀ then d (ofLex j).2 else 0⟩
    let valid (m : (ℕ ×ₗ α) →₀ ℕ) : Prop :=
      ∀ j : ℕ ×ₗ α, (deg (ofLex j).2 : ZMod 2) = 1 → m j ≤ 1
    let D (j : ℕ ×ₗ α) (f : ((ℕ ×ₗ α) →₀ ℕ) → B) (m : (ℕ ×ₗ α) →₀ ℕ) : B :=
      let next := m + Finsupp.single j 1
      if valid next then
        let exponent := (deg (ofLex j).2 : ZMod 2).val *
          m.sum (fun l e => if l < j then (deg (ofLex l).2 : ZMod 2).val * e else 0)
        (-1 : B) ^ exponent * (m j + 1 : ℕ) * f next
      else 0
    (∑ m ∈ cdfPowerFiber α (p + Finsupp.single k₀ 1),
        (⟨g m, 0⟩ : CdfSuperDual B) *
          ((m.support.sort (· ≤ ·)).map fun j => x' j ^ m j).prod).snd =
      ∑ a : α, d a * ∑ m' ∈ cdfPowerFiber α p,
        D (toLex (k₀, a)) g m' * ((m'.support.sort (· ≤ ·)).map fun j => x j ^ m' j).prod := by
  have hzmod2_eq_zero : ∀ x : ZMod 2, x ≠ 1 → x = 0 := fun x hx => by
    fin_cases x
    · rfl
    · exact (hx rfl).elim
  let _ : Ring (CdfSuperDual B) := cdfSuperDualRing σ
  intro x' valid D
  -- Helper: `(∑ s, F s).snd = ∑ s, (F s).snd`
  have hsnd_sum : ∀ {γ : Type} (s : Finset γ) (F : γ → CdfSuperDual B),
      (∑ c ∈ s, F c).snd = ∑ c ∈ s, (F c).snd := by
    intro γ s F
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact congrArg ((F a).snd + ·) ih
  -- Helper: power of `⟨a, c⟩` in `CdfSuperDual B` when `c` is central and (`e ≤ 1 ∨ σ a = a`)
  have hpow_sd : ∀ (a c : B) (e : ℕ), (∀ b, c * b = b * c) → (e ≤ 1 ∨ σ a = a) →
      (⟨a, c⟩ : CdfSuperDual B) ^ e = ⟨a ^ e, (e : B) * c * a ^ (e - 1)⟩ := by
    intro a c e hc hcond
    induction e with
    | zero =>
      rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul, zero_mul]
      rfl
    | succ e ih =>
      cases e with
      | zero =>
        rw [pow_one, pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      | succ e' =>
        have hσa : σ a = a := by
          rcases hcond with hle | hσ
          · omega
          · exact hσ
        have hih := ih (Or.inr hσa)
        rw [pow_succ, hih]
        refine congrArg₂ CdfSuperDual.mk (by change a ^ (e' + 1) * a = a ^ (e' + 2); exact (pow_succ a (e' + 1)).symm) ?_
        change σ (a ^ (e' + 1)) * c + ((e' + 1 : ℕ) : B) * c * a ^ e' * a =
          ((e' + 2 : ℕ) : B) * c * a ^ (e' + 1)
        rw [map_pow, hσa, ← hc (a ^ (e' + 1)), mul_assoc, mul_assoc, ← pow_succ]
        push_cast
        simp only [add_mul, mul_assoc, two_mul, one_mul]
        rw [add_comm (c * a ^ (e' + 1)), add_assoc]
  -- Helper: `.fst` and `.snd` of a sorted list product in `CdfSuperDual B`
  have hlist_fst : ∀ (L : List (ℕ ×ₗ α)) (u v : ℕ ×ₗ α → B),
      ((L.map fun l => (⟨u l, v l⟩ : CdfSuperDual B)).prod).fst = (L.map u).prod := by
    intro L u v
    induction L with
    | nil => rfl
    | cons a as ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
      exact congrArg (u a * ·) ih
  have hlist_snd : ∀ (L : List (ℕ ×ₗ α)) (u v : ℕ ×ₗ α → B),
      L.Pairwise (· < ·) →
      ((L.map fun l => (⟨u l, v l⟩ : CdfSuperDual B)).prod).snd =
        ∑ l ∈ L.toFinset,
          σ (((L.filter (· < l)).map u).prod) * v l * ((L.filter (l < ·)).map u).prod := by
    intro L u v hpw
    induction L with
    | nil => simp; rfl
    | cons a as ih =>
      rw [List.pairwise_cons] at hpw
      rw [List.map_cons, List.prod_cons]
      have ha_not : a ∉ as.toFinset := fun h =>
        lt_irrefl a (hpw.1 a (List.mem_toFinset.mp h))
      change σ (u a) * ((as.map fun l => (⟨u l, v l⟩ : CdfSuperDual B)).prod).snd +
          v a * ((as.map fun l => (⟨u l, v l⟩ : CdfSuperDual B)).prod).fst = _
      rw [ih hpw.2, hlist_fst, List.toFinset_cons, Finset.sum_insert ha_not]
      have hfa_lt : (a :: as).filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hyas
        · simp
        · simp [not_lt.mpr (le_of_lt (hpw.1 y hyas))]
      have hfa_gt : (a :: as).filter (a < ·) = as := by
        simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [List.filter_eq_self]
        intro y hy; simp [hpw.1 y hy]
      rw [hfa_lt, hfa_gt, List.map_nil, List.prod_nil, map_one, one_mul, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hal : a < l := hpw.1 l (List.mem_toFinset.mp hl)
      have hfl_lt : (a :: as).filter (· < l) = a :: as.filter (· < l) := by
        simp [hal]
      have hfl_gt : (a :: as).filter (l < ·) = as.filter (l < ·) := by
        simp [not_lt.mpr (le_of_lt hal)]
      rw [hfl_lt, hfl_gt, List.map_cons, List.prod_cons, map_mul, ← mul_assoc, ← mul_assoc]
  -- Helper: `σ` on a product of powers `x y ^ m y`
  have hσ_prod : ∀ (L : List (ℕ ×ₗ α)) (m : (ℕ ×ₗ α) →₀ ℕ),
      σ ((L.map fun y => x y ^ m y).prod) =
        (-1 : B) ^ (p_par.val * (L.map fun y => (deg (ofLex y).2 : ZMod 2).val * m y).sum) *
          (L.map fun y => x y ^ m y).prod := by
    intro L m
    induction L with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, map_pow, hx_σ a]
      have hneg_comm : ∀ (n : ℕ) (b : B), (-1 : B) ^ n * b = b * (-1 : B) ^ n := fun n b => by
        simpa using (Int.cast_commute ((-1 : ℤ) ^ n) b).eq
      have hpow_neg : ((-1 : B) ^ (p_par.val * (deg (ofLex a).2 : ZMod 2).val) * x a) ^ m a =
          (-1 : B) ^ (p_par.val * (deg (ofLex a).2 : ZMod 2).val * m a) * x a ^ m a := by
        rw [Commute.mul_pow (hneg_comm _ _), ← pow_mul]
      rw [hpow_neg, List.map_cons, List.sum_cons, mul_add, pow_add,
        mul_assoc ((-1 : B) ^ _), mul_assoc ((-1 : B) ^ _)]
      have hexp : p_par.val * (deg (ofLex a).2 : ZMod 2).val * m a =
          p_par.val * ((deg (ofLex a).2 : ZMod 2).val * m a) := mul_assoc _ _ _
      rw [hexp]
      congr 1
      rw [← mul_assoc (x a ^ m a), ← hneg_comm, mul_assoc]
  -- Helper: removing one copy of `l ∈ m.support` from the sorted support product
  have hprod_sub_single : ∀ (m : (ℕ ×ₗ α) →₀ ℕ) (l : ℕ ×ₗ α), l ∈ m.support →
      let L := m.support.sort (· ≤ ·)
      let m' := m - Finsupp.single l 1
      ((L.filter (· < l)).map fun y => x y ^ m y).prod * x l ^ (m l - 1) *
          ((L.filter (l < ·)).map fun y => x y ^ m y).prod =
        ((m'.support.sort (· ≤ ·)).map fun y => x y ^ m' y).prod := by
    intro m l hl L m'
    have hL_pw : L.Pairwise (· < ·) := (Finset.sortedLT_sort m.support).pairwise
    have hL_mem : l ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hl
    have hm'_ne : ∀ y, y ≠ l → m' y = m y := fun y hy => by
      simp [m', Finsupp.tsub_apply, Finsupp.single_eq_of_ne hy]
    have hm'_l : m' l = m l - 1 := by simp [m']
    have hlt_eq : ((L.filter (· < l)).map fun y => x y ^ m y) =
        ((L.filter (· < l)).map fun y => x y ^ m' y) :=
      List.map_congr_left fun y hy => by
        rw [hm'_ne y (ne_of_lt (of_decide_eq_true (List.mem_filter.mp hy).2))]
    have hgt_eq : ((L.filter (l < ·)).map fun y => x y ^ m y) =
        ((L.filter (l < ·)).map fun y => x y ^ m' y) :=
      List.map_congr_left fun y hy => by
        rw [hm'_ne y (ne_of_gt (of_decide_eq_true (List.mem_filter.mp hy).2))]
    rw [hlt_eq, hgt_eq, ← hm'_l]
    by_cases hml1 : m l = 1
    · have hm'l0 : m' l = 0 := by omega
      rw [hm'l0, pow_zero, mul_one, ← List.prod_append, ← List.map_append]
      congr 2
      have hperm : List.Perm (L.filter (· < l) ++ L.filter (l < ·)) (m'.support.sort (· ≤ ·)) := by
        have hnd1 : (L.filter (· < l) ++ L.filter (l < ·)).Nodup := by
          rw [List.nodup_append]
          refine ⟨(Finset.sort_nodup m.support (· ≤ ·)).filter _,
            (Finset.sort_nodup m.support (· ≤ ·)).filter _, fun a ha b hb hab => ?_⟩
          subst hab
          have h1 : a < l := of_decide_eq_true (List.mem_filter.mp ha).2
          have h2 : l < a := of_decide_eq_true (List.mem_filter.mp hb).2
          exact lt_asymm h1 h2
        exact (List.perm_ext_iff_of_nodup hnd1 (Finset.sort_nodup m'.support (· ≤ ·))).mpr fun y => by
          simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, Finset.mem_sort,
            Finsupp.mem_support_iff, L]
          constructor
          · rintro (⟨hym, hlt⟩ | ⟨hym, hgt⟩)
            · rwa [hm'_ne y (ne_of_lt hlt)]
            · rwa [hm'_ne y (ne_of_gt hgt)]
          · intro hym'
            have hyl : y ≠ l := fun h => hym' (h ▸ hm'l0)
            have hym : m y ≠ 0 := by rwa [← hm'_ne y hyl]
            rcases lt_or_gt_of_ne hyl with hlt | hgt
            · exact Or.inl ⟨hym, hlt⟩
            · exact Or.inr ⟨hym, hgt⟩
      have hpw : (L.filter (· < l) ++ L.filter (l < ·)).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append]
        refine ⟨((Finset.sortedLT_sort m.support).pairwise.imp le_of_lt).filter _,
          ((Finset.sortedLT_sort m.support).pairwise.imp le_of_lt).filter _, fun a ha b hb => ?_⟩
        exact le_of_lt ((of_decide_eq_true (List.mem_filter.mp ha).2).trans
          (of_decide_eq_true (List.mem_filter.mp hb).2))
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
        hpw ((Finset.sortedLT_sort m'.support).pairwise.imp le_of_lt)
    · have hml_ge : 2 ≤ m l := by
        have := Finsupp.mem_support_iff.mp hl; omega
      have hsup_eq : m'.support = m.support := by
        ext y
        by_cases hyl : y = l
        · subst hyl; simp [Finsupp.mem_support_iff, hm'_l]; omega
        · simp [Finsupp.mem_support_iff, hm'_ne y hyl]
      rw [hsup_eq]
      have hL_eq : L.filter (· < l) ++ [l] ++ L.filter (l < ·) = L := by
        have hnd : (L.filter (· < l) ++ [l] ++ L.filter (l < ·)).Nodup := by
          rw [List.nodup_append, List.nodup_append]
          refine ⟨⟨(Finset.sort_nodup m.support (· ≤ ·)).filter _, List.nodup_singleton l,
            fun a ha b hb hab => ?_⟩, (Finset.sort_nodup m.support (· ≤ ·)).filter _,
            fun a ha b hb hab => ?_⟩
          · rw [List.mem_singleton.mp hb] at hab; subst hab
            exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp ha).2)
          · subst hab
            rcases List.mem_append.mp ha with ha1 | ha2
            · exact lt_asymm (of_decide_eq_true (List.mem_filter.mp ha1).2)
                (of_decide_eq_true (List.mem_filter.mp hb).2)
            · rw [List.mem_singleton.mp ha2] at hb
              exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hb).2)
        have hperm : List.Perm (L.filter (· < l) ++ [l] ++ L.filter (l < ·)) L :=
          (List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup m.support (· ≤ ·))).mpr fun y => by
            simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq]
            constructor
            · rintro ((⟨hy, _⟩ | rfl) | ⟨hy, _⟩) <;> assumption
            · intro hy
              rcases lt_trichotomy y l with hlt | rfl | hgt
              · exact Or.inl (Or.inl ⟨hy, hlt⟩)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr ⟨hy, hgt⟩
        have hpw : (L.filter (· < l) ++ [l] ++ L.filter (l < ·)).Pairwise (· ≤ ·) := by
          rw [List.pairwise_append, List.pairwise_append]
          refine ⟨⟨((Finset.sortedLT_sort m.support).pairwise.imp le_of_lt).filter _, List.pairwise_singleton _ _,
            fun a ha b hb => by
              rw [List.mem_singleton.mp hb]
              exact le_of_lt (of_decide_eq_true (List.mem_filter.mp ha).2)⟩,
            ((Finset.sortedLT_sort m.support).pairwise.imp le_of_lt).filter _,
            fun a ha b hb => by
              rcases List.mem_append.mp ha with ha1 | ha2
              · exact le_of_lt ((of_decide_eq_true (List.mem_filter.mp ha1).2).trans
                  (of_decide_eq_true (List.mem_filter.mp hb).2))
              · rw [List.mem_singleton.mp ha2]
                exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hb).2)⟩
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          hpw ((Finset.sortedLT_sort m.support).pairwise.imp le_of_lt)
      dsimp only [L] at hL_eq
      conv_rhs => rw [← hL_eq]
      simp [List.map_append, List.prod_append, mul_assoc]
      rfl
  -- Now compute the `.snd` of the fiber sum!
  rw [hsnd_sum]
  have hterm_snd : ∀ m ∈ cdfPowerFiber α (p + Finsupp.single k₀ 1),
      ((⟨g m, 0⟩ : CdfSuperDual B) *
          ((m.support.sort (· ≤ ·)).map fun j => x' j ^ m j).prod).snd =
        if valid m then
          ∑ l ∈ m.support.filter (fun j : ℕ ×ₗ α => (ofLex j).1 = k₀),
            d (ofLex l).2 *
              ((-1 : B) ^ ((deg (ofLex l).2 : ZMod 2).val *
                  (m - Finsupp.single l 1).sum
                    (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0)) *
                (m l : B) * g m) *
              (((m - Finsupp.single l 1).support.sort (· ≤ ·)).map fun y =>
                x y ^ ((m - Finsupp.single l (1 : ℕ)) y)).prod
        else 0 := by
    intro m _
    change σ (g m) * (((m.support.sort (· ≤ ·)).map fun j => x' j ^ m j).prod).snd +
        0 * (((m.support.sort (· ≤ ·)).map fun j => x' j ^ m j).prod).fst = _
    rw [zero_mul, add_zero, hg_even m]
    by_cases hv : valid m
    · rw [ite_eq_left_iff.mpr (fun hn => (hn hv).elim)]
      have hmap_eq : ((m.support.sort (· ≤ ·)).map fun j => x' j ^ m j) =
          (m.support.sort (· ≤ ·)).map fun j =>
            (⟨x j ^ m j, (m j : B) * (if (ofLex j).1 = k₀ then d (ofLex j).2 else 0) *
              x j ^ (m j - 1)⟩ : CdfSuperDual B) := by
        refine List.map_congr_left fun j _ => ?_
        apply hpow_sd
        · intro b; split_ifs; exact hd_cent _ _; simp
        · by_cases hodd : (deg (ofLex j).2 : ZMod 2) = 1
          · exact Or.inl (hv j hodd)
          · right
            have h0 : (deg (ofLex j).2 : ZMod 2) = 0 := hzmod2_eq_zero _ hodd
            rw [hx_σ j, h0]; simp
      rw [hmap_eq, hlist_snd _ _ _ (Finset.sortedLT_sort m.support).pairwise]
      have htoF : (m.support.sort (· ≤ ·)).toFinset = m.support := by
        ext y; simp
      rw [htoF, Finset.mul_sum,
        ← Finset.sum_filter_add_sum_filter_not m.support (fun j : ℕ ×ₗ α => (ofLex j).1 = k₀)]
      have hrest0 : ∑ l ∈ m.support.filter (fun j : ℕ ×ₗ α => ¬ (ofLex j).1 = k₀),
          g m * (σ ((((m.support.sort (· ≤ ·)).filter (· < l)).map fun j => x j ^ m j).prod) *
            ((m l : B) * (if (ofLex l).1 = k₀ then d (ofLex l).2 else 0) * x l ^ (m l - 1)) *
            ((((m.support.sort (· ≤ ·)).filter (l < ·)).map fun j => x j ^ m j).prod)) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hne : (ofLex l).1 ≠ k₀ := (Finset.mem_filter.mp hl).2
        simp [hne]
      rw [hrest0, add_zero]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlsup : l ∈ m.support := (Finset.mem_filter.mp hl).1
      have hlk : (ofLex l).1 = k₀ := (Finset.mem_filter.mp hl).2
      simp only [hlk, ↓reduceIte]
      by_cases hdl0 : d (ofLex l).2 = 0
      · simp [hdl0]
      · have hpar_eq : (deg (ofLex l).2 : ZMod 2) = p_par := hd_par _ hdl0
        rw [hσ_prod]
        have hsum_filt : (((m.support.sort (· ≤ ·)).filter (· < l)).map fun y =>
            (deg (ofLex y).2 : ZMod 2).val * m y).sum =
            (m - Finsupp.single l 1).sum
              (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0) := by
          have hperm : List.Perm ((m.support.sort (· ≤ ·)).filter (· < l))
              (m.support.filter (· < l)).toList := by
            refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup m.support (· ≤ ·)).filter _)
              (Finset.nodup_toList _)).mpr fun y => by simp
          rw [(hperm.map _).sum_eq]
          have h1 : ((m.support.filter (· < l)).toList.map fun y =>
              (deg (ofLex y).2 : ZMod 2).val * m y).sum =
              ∑ y ∈ m.support.filter (· < l), (deg (ofLex y).2 : ZMod 2).val * m y :=
            Finset.sum_map_toList (s := m.support.filter (· < l))
              (f := fun y => (deg (ofLex y).2 : ZMod 2).val * m y)
          rw [h1, Finsupp.sum]
          symm
          refine Eq.trans (Finset.sum_subset (s₁ := (m - Finsupp.single l 1).support) (s₂ := m.support) ?_ ?_) ?_
          · intro y hy
            simp only [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hy ⊢
            omega
          · intro y _ hy
            simp only [Finsupp.mem_support_iff] at hy
            push Not at hy
            simp [hy]
          · rw [← Finset.sum_filter]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyl : y ≠ l := ne_of_lt (Finset.mem_filter.mp hy).2
            simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hyl]
        rw [hsum_filt, ← hpar_eq]
        have hneg_comm : ∀ (n : ℕ) (b : B), (-1 : B) ^ n * b = b * (-1 : B) ^ n := fun n b => by
          simpa using (Int.cast_commute ((-1 : ℤ) ^ n) b).eq
        have hnat_comm : ∀ (n : ℕ) (b : B), (n : B) * b = b * (n : B) := fun n b =>
          Nat.cast_commute n b
        have hprod_sub := hprod_sub_single m l hlsup
        dsimp only at hprod_sub
        calc g m * (((-1 : B) ^ ((deg (ofLex l).2 : ZMod 2).val *
                (m - Finsupp.single l 1).sum
                  (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0)) *
              (((m.support.sort (· ≤ ·)).filter (· < l)).map fun j => x j ^ m j).prod) *
              ((m l : B) * d (ofLex l).2 * x l ^ (m l - 1)) *
              (((m.support.sort (· ≤ ·)).filter (l < ·)).map fun j => x j ^ m j).prod)
            = d (ofLex l).2 *
              ((-1 : B) ^ ((deg (ofLex l).2 : ZMod 2).val *
                (m - Finsupp.single l 1).sum
                  (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0)) *
                (m l : B) * g m) *
              ((((m.support.sort (· ≤ ·)).filter (· < l)).map fun j => x j ^ m j).prod *
                x l ^ (m l - 1) *
                (((m.support.sort (· ≤ ·)).filter (l < ·)).map fun j => x j ^ m j).prod) := by
              have hA := hneg_comm ((deg (ofLex l).2 : ZMod 2).val *
                (m - Finsupp.single l 1).sum
                  (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0)) (g m)
              have hB := hnat_comm (m l) (g m)
              have hC1 := hnat_comm (m l)
                (((m.support.sort (· ≤ ·)).filter (· < l)).map fun j => x j ^ m j).prod
              have hD1 := hd_cent (ofLex l).2
                (((m.support.sort (· ≤ ·)).filter (· < l)).map fun j => x j ^ m j).prod
              have hD2 := hd_cent (ofLex l).2 (g m)
              have hD3 := hd_cent (ofLex l).2 ((-1 : B) ^ ((deg (ofLex l).2 : ZMod 2).val *
                (m - Finsupp.single l 1).sum
                  (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0)))
              have hD4 := hd_cent (ofLex l).2 (m l : B)
              -- Move `d`, `(-1)^_`, `(m l : B)` to the left step by step
              set S1 := (-1 : B) ^ ((deg (ofLex l).2 : ZMod 2).val *
                (m - Finsupp.single l 1).sum
                  (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0))
              set P1 := (((m.support.sort (· ≤ ·)).filter (· < l)).map fun j => x j ^ m j).prod
              set P2 := x l ^ (m l - 1)
              set P3 := (((m.support.sort (· ≤ ·)).filter (l < ·)).map fun j => x j ^ m j).prod
              calc g m * ((S1 * P1) * ((m l : B) * d (ofLex l).2 * P2) * P3)
                  = (g m * S1) * (P1 * (m l : B)) * d (ofLex l).2 * P2 * P3 := by
                    simp only [mul_assoc]
                _ = (S1 * g m) * ((m l : B) * P1) * d (ofLex l).2 * P2 * P3 := by
                    rw [← hA, ← hC1]
                _ = S1 * (g m * (m l : B)) * (P1 * d (ofLex l).2) * P2 * P3 := by
                    simp only [mul_assoc]
                _ = S1 * ((m l : B) * g m) * (d (ofLex l).2 * P1) * P2 * P3 := by
                    rw [← hB, ← hD1]
                _ = (S1 * (m l : B)) * (g m * d (ofLex l).2) * (P1 * P2 * P3) := by
                    simp only [mul_assoc]
                _ = (S1 * (m l : B)) * (d (ofLex l).2 * g m) * (P1 * P2 * P3) := by
                    rw [← hD2]
                _ = S1 * ((m l : B) * d (ofLex l).2) * g m * (P1 * P2 * P3) := by
                    simp only [mul_assoc]
                _ = S1 * (d (ofLex l).2 * (m l : B)) * g m * (P1 * P2 * P3) := by
                    rw [← hD4]
                _ = (S1 * d (ofLex l).2) * (m l : B) * g m * (P1 * P2 * P3) := by
                    simp only [mul_assoc]
                _ = (d (ofLex l).2 * S1) * (m l : B) * g m * (P1 * P2 * P3) := by
                    rw [← hD3]
                _ = d (ofLex l).2 * (S1 * (m l : B) * g m) * (P1 * P2 * P3) := by
                    simp only [mul_assoc]
          _ = _ := by rw [hprod_sub]
    · rw [ite_eq_right_iff.mpr (fun h => (hv h).elim), hg_inv m hv, zero_mul]
  rw [Finset.sum_congr rfl hterm_snd]
  -- Reindex `(m, l)` with `m ∈ fiber(p + single k₀ 1)`, `l = (k₀, a)`, `l ∈ m.support`
  -- against `(a, m')` with `a : α`, `m' ∈ fiber(p)`, `m = m' + single (k₀, a) 1`!
  have hreidx :
      ∑ m ∈ cdfPowerFiber α (p + Finsupp.single k₀ 1),
        (if valid m then
          ∑ l ∈ m.support.filter (fun j : ℕ ×ₗ α => (ofLex j).1 = k₀),
            d (ofLex l).2 *
              ((-1 : B) ^ ((deg (ofLex l).2 : ZMod 2).val *
                  (m - Finsupp.single l 1).sum
                    (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0)) *
                (m l : B) * g m) *
              (((m - Finsupp.single l 1).support.sort (· ≤ ·)).map fun y =>
                x y ^ ((m - Finsupp.single l (1 : ℕ)) y)).prod
        else 0) =
      ∑ a : α, d a * ∑ m' ∈ cdfPowerFiber α p,
        D (toLex (k₀, a)) g m' * ((m'.support.sort (· ≤ ·)).map fun j => x j ^ m' j).prod := by
    have hlhs_f :
        ∑ m ∈ cdfPowerFiber α (p + Finsupp.single k₀ 1),
          (if valid m then
            ∑ l ∈ m.support.filter (fun j : ℕ ×ₗ α => (ofLex j).1 = k₀),
              d (ofLex l).2 *
                ((-1 : B) ^ ((deg (ofLex l).2 : ZMod 2).val *
                    (m - Finsupp.single l 1).sum
                      (fun y e => if y < l then (deg (ofLex y).2 : ZMod 2).val * e else 0)) *
                  (m l : B) * g m) *
                (((m - Finsupp.single l 1).support.sort (· ≤ ·)).map fun y =>
                  x y ^ ((m - Finsupp.single l (1 : ℕ)) y)).prod
          else 0) =
        ∑ x_pair ∈ ((cdfPowerFiber α (p + Finsupp.single k₀ 1)).filter valid).sigma
            (fun m => m.support.filter (fun j : ℕ ×ₗ α => (ofLex j).1 = k₀)),
          d (ofLex x_pair.2).2 *
            ((-1 : B) ^ ((deg (ofLex x_pair.2).2 : ZMod 2).val *
                (x_pair.1 - Finsupp.single x_pair.2 1).sum
                  (fun y e => if y < x_pair.2 then (deg (ofLex y).2 : ZMod 2).val * e else 0)) *
              (x_pair.1 x_pair.2 : B) * g x_pair.1) *
            (((x_pair.1 - Finsupp.single x_pair.2 1).support.sort (· ≤ ·)).map fun y =>
              x y ^ ((x_pair.1 - Finsupp.single x_pair.2 (1 : ℕ)) y)).prod := by
      rw [Finset.sum_sigma, Finset.sum_filter]
    have hrhs_f :
        ∑ a : α, d a * ∑ m' ∈ cdfPowerFiber α p,
          D (toLex (k₀, a)) g m' * ((m'.support.sort (· ≤ ·)).map fun j => x j ^ m' j).prod =
        ∑ y_pair ∈ (Finset.univ : Finset α).sigma
            (fun a => (cdfPowerFiber α p).filter (fun m' => valid (m' + Finsupp.single (toLex (k₀, a)) 1))),
          d y_pair.1 *
            ((-1 : B) ^ ((deg y_pair.1 : ZMod 2).val *
                y_pair.2.sum (fun y e =>
                  if y < toLex (k₀, y_pair.1) then (deg (ofLex y).2 : ZMod 2).val * e else 0)) *
              (y_pair.2 (toLex (k₀, y_pair.1)) + 1 : ℕ) *
              g (y_pair.2 + Finsupp.single (toLex (k₀, y_pair.1)) 1)) *
            ((y_pair.2.support.sort (· ≤ ·)).map fun j => x j ^ y_pair.2 j).prod := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m' _ => ?_
      dsimp only [D]
      split_ifs with hv
      · rw [← mul_assoc]; rfl
      · simp
    rw [hlhs_f, hrhs_f]
    refine Finset.sum_bij
      (fun xp _ => ⟨(ofLex xp.2).2, xp.1 - Finsupp.single xp.2 1⟩) ?_ ?_ ?_ ?_
    · intro xp hxp
      rcases xp with ⟨m, l⟩
      have hsig := Finset.mem_sigma.mp hxp
      have hm_f := Finset.mem_filter.mp hsig.1
      have hl_f := Finset.mem_filter.mp hsig.2
      have hle : Finsupp.single l 1 ≤ m := by
        intro y
        rw [Finsupp.single_apply]
        split_ifs with h
        · subst h; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl_f.1)
        · exact Nat.zero_le _
      have hadd : (m - Finsupp.single l 1) + Finsupp.single l 1 = m :=
        tsub_add_cancel_of_le hle
      have hl_eq : toLex (k₀, (ofLex l).2) = l :=
        Equiv.injective ofLex (Prod.ext hl_f.2.symm rfl)
      have hprof : (m - Finsupp.single l 1).mapDomain (fun j : ℕ ×ₗ α => (ofLex j).1) = p := by
        have h1 := congrArg (Finsupp.mapDomain fun j : ℕ ×ₗ α => (ofLex j).1) hadd
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hl_f.2,
          (cdf_mem_powerFiber _ _).mp hm_f.1] at h1
        exact add_right_cancel h1
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨(cdf_mem_powerFiber _ _).mpr hprof, ?_⟩⟩
      rw [hl_eq, hadd]
      exact hm_f.2
    · intro xp₁ hxp₁ xp₂ hxp₂ heq
      rcases xp₁ with ⟨m₁, l₁⟩; rcases xp₂ with ⟨m₂, l₂⟩
      have h1_f := Finset.mem_filter.mp (Finset.mem_sigma.mp hxp₁).2
      have h2_f := Finset.mem_filter.mp (Finset.mem_sigma.mp hxp₂).2
      have ha_eq : (ofLex l₁).2 = (ofLex l₂).2 := congrArg Sigma.fst heq
      have hl_eq : l₁ = l₂ := Equiv.injective ofLex (Prod.ext (h1_f.2.trans h2_f.2.symm) ha_eq)
      have hm'_eq : m₁ - Finsupp.single l₁ 1 = m₂ - Finsupp.single l₂ 1 :=
        eq_of_heq (Sigma.mk.inj heq).2
      have hle1 : Finsupp.single l₁ 1 ≤ m₁ := fun y => by
        rw [Finsupp.single_apply]; split_ifs with h
        · subst h; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h1_f.1)
        · exact Nat.zero_le _
      have hle2 : Finsupp.single l₂ 1 ≤ m₂ := fun y => by
        rw [Finsupp.single_apply]; split_ifs with h
        · subst h; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h2_f.1)
        · exact Nat.zero_le _
      have hm_eq : m₁ = m₂ := by
        rw [← tsub_add_cancel_of_le hle1, ← tsub_add_cancel_of_le hle2, hm'_eq, hl_eq]
      exact Sigma.ext hm_eq (heq_of_eq hl_eq)
    · intro yp hyp
      rcases yp with ⟨a, m'⟩
      have hsig := Finset.mem_sigma.mp hyp
      have hm'_f := Finset.mem_filter.mp hsig.2
      let l : ℕ ×ₗ α := toLex (k₀, a)
      refine ⟨⟨m' + Finsupp.single l 1, l⟩, ?_, ?_⟩
      · have hprof : (m' + Finsupp.single l 1).mapDomain (fun j : ℕ ×ₗ α => (ofLex j).1) =
            p + Finsupp.single k₀ 1 := by
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, (cdf_mem_powerFiber _ _).mp hm'_f.1]
          rfl
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨(cdf_mem_powerFiber _ _).mpr hprof, hm'_f.2⟩,
          Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      · refine Sigma.ext rfl (heq_of_eq ?_)
        ext y; simp
    · intro xp hxp
      rcases xp with ⟨m, l⟩
      have hl_f := Finset.mem_filter.mp (Finset.mem_sigma.mp hxp).2
      have hle : Finsupp.single l 1 ≤ m := fun y => by
        rw [Finsupp.single_apply]; split_ifs with h
        · subst h; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hl_f.1)
        · exact Nat.zero_le _
      have hadd : (m - Finsupp.single l 1) + Finsupp.single l 1 = m :=
        tsub_add_cancel_of_le hle
      have hl_eq : toLex (k₀, (ofLex l).2) = l :=
        Equiv.injective ofLex (Prod.ext hl_f.2.symm rfl)
      have hml_eq : (m - Finsupp.single l (1 : ℕ)) l + 1 = m l := by
        have hm_ne : m l ≠ 0 := Finsupp.mem_support_iff.mp hl_f.1
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      simp only [hl_eq, hadd, hml_eq]
  exact hreidx

open scoped Classical in
private theorem cdf_fiber_eval_and_derivs_eq.{uA}
    {I Q : Type} [Fintype I] [LinearOrder I] [Fintype Q] [LinearOrder Q]
    {A : Type uA} [Ring A] [Algebra ℂ A] [SupercommutativeRing A]
    (degI : I → ℕ) (degQ : Q → ℕ)
    (C : I → Q → ℂ) (hCdeg : ∀ i q, C i q ≠ 0 → degQ q = degI i)
    (hoddSq : ∀ w (x : A), x ∈ SupercommutativeRing.grading (A := A) (w, 1) → x * x = 0)
    (hscal : ∀ c : ℂ, algebraMap ℂ A c ∈ SupercommutativeRing.grading (A := A) (0, 0))
    (fI : ((ℕ ×ₗ I) →₀ ℕ) → A) (fQ : ((ℕ ×ₗ Q) →₀ ℕ) → A)
    (hfI_eq : ∀ m, fI m = ∑ mQ ∈ cdfPowerFiber Q (m.mapDomain fun j : ℕ ×ₗ I => (ofLex j).1),
      algebraMap ℂ A (cdfTransCoeff C (fun a => decide (degI a % 2 = 1))
        (fun q => decide (degQ q % 2 = 1)) m mQ) * fQ mQ)
    (hfQ_even : ∀ mQ, ∃ w, fQ mQ ∈ SupercommutativeRing.grading (A := A) (w, 0))
    (hfQ_invalid : ∀ mQ, (¬ ∀ j : ℕ ×ₗ Q, (degQ (ofLex j).2 : ZMod 2) = 1 → mQ j ≤ 1) → fQ mQ = 0)
    (t : ℤ → I → A)
    (ht_hom : ∀ n i, ∃ w, t n i ∈ SupercommutativeRing.grading (A := A) (w, -(degI i : ZMod 2))) :
    let u : ℤ → Q → A := fun n q => ∑ i : I, algebraMap ℂ A (C i q) * t n i
    let validI (m : (ℕ ×ₗ I) →₀ ℕ) : Prop :=
      ∀ j : ℕ ×ₗ I, (degI (ofLex j).2 : ZMod 2) = 1 → m j ≤ 1
    let validQ (m : (ℕ ×ₗ Q) →₀ ℕ) : Prop :=
      ∀ j : ℕ ×ₗ Q, (degQ (ofLex j).2 : ZMod 2) = 1 → m j ≤ 1
    let DI (j : ℕ ×ₗ I) (f : ((ℕ ×ₗ I) →₀ ℕ) → A) (m : (ℕ ×ₗ I) →₀ ℕ) : A :=
      let next := m + Finsupp.single j 1
      if validI next then
        let exponent := (degI (ofLex j).2 : ZMod 2).val *
          m.sum (fun l e => if l < j then (degI (ofLex l).2 : ZMod 2).val * e else 0)
        (-1 : A) ^ exponent * (m j + 1 : ℕ) * f next
      else 0
    let DQ (j : ℕ ×ₗ Q) (f : ((ℕ ×ₗ Q) →₀ ℕ) → A) (m : (ℕ ×ₗ Q) →₀ ℕ) : A :=
      let next := m + Finsupp.single j 1
      if validQ next then
        let exponent := (degQ (ofLex j).2 : ZMod 2).val *
          m.sum (fun l e => if l < j then (degQ (ofLex l).2 : ZMod 2).val * e else 0)
        (-1 : A) ^ exponent * (m j + 1 : ℕ) * f next
      else 0
    let termI (f : ((ℕ ×ₗ I) →₀ ℕ) → A) (m : (ℕ ×ₗ I) →₀ ℕ) : A :=
      f m * ((m.support.sort (· ≤ ·)).map fun j => t (ofLex j).1 (ofLex j).2 ^ m j).prod
    let termQ (f : ((ℕ ×ₗ Q) →₀ ℕ) → A) (m : (ℕ ×ₗ Q) →₀ ℕ) : A :=
      f m * ((m.support.sort (· ≤ ·)).map fun j => u (ofLex j).1 (ofLex j).2 ^ m j).prod
    (∀ p : ℕ →₀ ℕ, ∑ m ∈ cdfPowerFiber I p, termI fI m = ∑ mQ ∈ cdfPowerFiber Q p, termQ fQ mQ) ∧
    (∀ (k₀ : ℕ) (i₀ : I) (p : ℕ →₀ ℕ),
      ∑ m ∈ cdfPowerFiber I p, termI (DI (toLex (k₀, i₀)) fI) m =
        ∑ q : Q, algebraMap ℂ A (C i₀ q) *
          ∑ mQ ∈ cdfPowerFiber Q p, termQ (DQ (toLex (k₀, q)) fQ) mQ) ∧
    (∀ (l₀ k₀ : ℕ) (i₁ i₀ : I) (p : ℕ →₀ ℕ),
      ∑ m ∈ cdfPowerFiber I p, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) m =
        ∑ q₁ : Q, ∑ q₀ : Q, algebraMap ℂ A (C i₁ q₁ * C i₀ q₀) *
          ∑ mQ ∈ cdfPowerFiber Q p, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) mQ) := by
  intro u validI validQ DI DQ termI termQ
  let grading := SupercommutativeRing.grading (A := A)
  let _ : GradedRing grading := SupercommutativeRing.graded (A := A)
  let fstI : ℕ ×ₗ I → ℕ := fun j => (ofLex j).1
  let sndI : ℕ ×ₗ I → I := fun j => (ofLex j).2
  let fstQ : ℕ ×ₗ Q → ℕ := fun j => (ofLex j).1
  let sndQ : ℕ ×ₗ Q → Q := fun j => (ofLex j).2
  let oddI : I → Bool := fun a => decide (degI a % 2 = 1)
  let oddQ : Q → Bool := fun q => decide (degQ q % 2 = 1)
  let oddI' : ℕ ×ₗ I → Bool := fun j => oddI (sndI j)
  let oddQ' : ℕ ×ₗ Q → Bool := fun j => oddQ (sndQ j)
  let Mmat : (ℕ ×ₗ I) → (ℕ ×ₗ Q) → ℂ :=
    fun j₁ j₂ => if fstI j₁ = fstQ j₂ then C (sndI j₁) (sndQ j₂) else 0
  have hzmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hzmod2_eq_zero : ∀ x : ZMod 2, x ≠ 1 → x = 0 := fun x hx =>
    (hzmod2_cases x).resolve_right hx
  have hzmod_iff : ∀ n : ℕ, ((n : ZMod 2) = 1) ↔ (decide (n % 2 = 1) = true) := by
    intro n
    rw [decide_eq_true_iff]
    constructor
    · intro h
      have hne : (n : ZMod 2) ≠ 0 := by rw [h]; decide
      have hndvd : ¬ 2 ∣ n := fun hd => hne ((ZMod.natCast_eq_zero_iff n 2).mpr hd)
      omega
    · intro h
      have hndvd : ¬ 2 ∣ n := by omega
      have hne : (n : ZMod 2) ≠ 0 := fun hz => hndvd ((ZMod.natCast_eq_zero_iff n 2).mp hz)
      exact (hzmod2_cases (n : ZMod 2)).resolve_left hne
  -- Parity automorphism `parityAut p : A →+* A` acting by `(-1)^(p * w.2)` on `grading w`
  let parityAdd (p : ZMod 2) : A →+ A :=
    (DirectSum.toAddMonoid fun w : ℤ × ZMod 2 =>
      if p = 1 ∧ w.2 = 1 then -(grading w).subtype else (grading w).subtype).comp
      (DirectSum.decomposeAddEquiv grading).toAddMonoidHom
  have hparityAdd_hom : ∀ (p : ZMod 2) (w : ℤ × ZMod 2) (x : A), x ∈ grading w →
      parityAdd p x = if p = 1 ∧ w.2 = 1 then -x else x := by
    intro p w x hx
    dsimp only [parityAdd]
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply,
      DirectSum.decompose_of_mem grading hx, DirectSum.toAddMonoid_of]
    split_ifs <;> rfl
  let parityAut (p : ZMod 2) : A →+* A :=
    { toAddMonoidHom := parityAdd p
      map_one' := by
        change parityAdd p 1 = 1
        rw [hparityAdd_hom p (0, 0) 1 (SetLike.one_mem_graded grading)]
        simp
      map_mul' := fun x y => by
        change parityAdd p (x * y) = parityAdd p x * parityAdd p y
        have hx := (DirectSum.decomposeAddEquiv grading).symm_apply_apply x
        have hy := (DirectSum.decomposeAddEquiv grading).symm_apply_apply y
        rw [← hx, ← hy]
        generalize DirectSum.decomposeAddEquiv grading x = dx
        generalize DirectSum.decomposeAddEquiv grading y = dy
        induction dx using DirectSum.induction_on with
        | zero => simp
        | add a b iha ihb =>
          simp only [map_add, add_mul]
          rw [iha, ihb]
        | of wx ax =>
          induction dy using DirectSum.induction_on with
          | zero => simp
          | add c d ihc ihd =>
            simp only [map_add, mul_add]
            rw [ihc, ihd]
          | of wy ay =>
            have hax : (DirectSum.decomposeAddEquiv grading).symm (DirectSum.of _ wx ax) = (ax : A) := by
              rw [← DirectSum.decompose_of_mem grading ax.2]
              exact (DirectSum.decomposeAddEquiv grading).symm_apply_apply (ax : A)
            have hay : (DirectSum.decomposeAddEquiv grading).symm (DirectSum.of _ wy ay) = (ay : A) := by
              rw [← DirectSum.decompose_of_mem grading ay.2]
              exact (DirectSum.decomposeAddEquiv grading).symm_apply_apply (ay : A)
            rw [hax, hay]
            have hmul : (ax : A) * (ay : A) ∈ grading (wx + wy) :=
              SetLike.mul_mem_graded ax.2 ay.2
            rw [hparityAdd_hom p (wx + wy) _ hmul, hparityAdd_hom p wx _ ax.2,
              hparityAdd_hom p wy _ ay.2]
            have h2 : (wx + wy).2 = wx.2 + wy.2 := rfl
            rw [h2]
            rcases hzmod2_cases p with rfl | rfl <;>
              rcases hzmod2_cases wx.2 with hwx | hwx <;>
              rcases hzmod2_cases wy.2 with hwy | hwy <;>
              simp [hwx, hwy] }
  have hparityAut_hom : ∀ (p : ZMod 2) (w : ℤ × ZMod 2) (x : A), x ∈ grading w →
      parityAut p x = if p = 1 ∧ w.2 = 1 then -x else x := hparityAdd_hom
  have hparityAut_even : ∀ (p : ZMod 2) (w : ℤ) (x : A), x ∈ grading (w, 0) →
      parityAut p x = x := by
    intro p w x hx
    rw [hparityAut_hom p (w, 0) x hx]
    simp
  have hparityAut_pow : ∀ (p q : ZMod 2) (w : ℤ) (x : A), x ∈ grading (w, -q) →
      parityAut p x = (-1 : A) ^ (p.val * q.val) * x := by
    intro p q w x hx
    rw [hparityAut_hom p (w, -q) x hx]
    rcases hzmod2_cases p with rfl | rfl <;> rcases hzmod2_cases q with rfl | rfl <;>
      simp [ZMod.val_zero, ZMod.val_one]
  -- Centrality of `algebraMap ℂ A c` in `A`
  have hscal_comm : ∀ (c : ℂ) (x : A), algebraMap ℂ A c * x = x * algebraMap ℂ A c :=
    fun c x => Algebra.commutes c x
  -- General fiber identity for ANY ring `B` in universe `uA` with hom `ι : A →+* B` and supercommuting `x`
  have hgen_fiber : ∀ {B : Type uA} [Ring B] (ι : A →+* B)
      (x : (ℕ ×ₗ I) → B)
      (hcomm : ∀ j₁ j₂, x j₁ * x j₂ =
        if oddI' j₁ = true ∧ oddI' j₂ = true then -(x j₂ * x j₁) else x j₂ * x j₁)
      (hsq : ∀ j, oddI' j = true → x j * x j = 0)
      (hcent : ∀ (c : ℂ) (b : B), ι (algebraMap ℂ A c) * b = b * ι (algebraMap ℂ A c))
      (p : ℕ →₀ ℕ),
      let y : (ℕ ×ₗ Q) → B := fun j =>
        ∑ i : I, ι (algebraMap ℂ A (C i (sndQ j))) * x (toLex (fstQ j, i))
      ∑ m ∈ cdfPowerFiber I p,
        ι (fI m) * ((m.support.sort (· ≤ ·)).map fun j => x j ^ m j).prod =
      ∑ mQ ∈ cdfPowerFiber Q p,
        ι (fQ mQ) * ((mQ.support.sort (· ≤ ·)).map fun j => y j ^ mQ j).prod := by
    intro B _ ι x hcomm hsq hcent p y
    -- Step 1: sorting a product `(l.map x).prod`
    have hlist_prod_swap : ∀ (l₁ l₂ : List (ℕ ×ₗ I)) (a b : ℕ ×ₗ I),
        ((l₁ ++ b :: a :: l₂).map x).prod =
          (if oddI' a = true ∧ oddI' b = true ∧ a ≠ b then (-1 : B) else 1) *
            ((l₁ ++ a :: b :: l₂).map x).prod := by
      intro l₁ l₂ a b
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      by_cases h : oddI' a = true ∧ oddI' b = true
      · by_cases hab : a = b
        · subst hab
          simp [h.1]
        · simp only [h.1, h.2, hab, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          have hc := hcomm b a
          simp only [h.2, h.1, and_self, ↓reduceIte] at hc
          rw [← mul_assoc (x b), hc]
          simp only [neg_mul, mul_neg, one_mul, mul_assoc]
      · have h' : ¬ (oddI' b = true ∧ oddI' a = true) := fun ⟨hb, ha⟩ => h ⟨ha, hb⟩
        have h'' : ¬ (oddI' a = true ∧ oddI' b = true ∧ a ≠ b) := fun ⟨ha, hb, _⟩ => h ⟨ha, hb⟩
        have hc := hcomm b a
        simp only [h', ↓reduceIte] at hc
        simp only [h'', ↓reduceIte, one_mul]
        rw [← mul_assoc (x b), hc, mul_assoc]
    have hneg1_cast : ∀ n : ℕ, ((-1 : B) ^ n) = ι (algebraMap ℂ A ((-1 : ℂ) ^ n)) := by
      intro n; simp [map_pow, map_neg, map_one]
    have hoddInv_swap_B : ∀ (l₁ l₂ : List (ℕ ×ₗ I)) (a b : ℕ ×ₗ I),
        (-1 : B) ^ descendantOddInv oddI' (l₁ ++ b :: a :: l₂) =
          (if oddI' a = true ∧ oddI' b = true ∧ a ≠ b then (-1 : B) else 1) *
            (-1 : B) ^ descendantOddInv oddI' (l₁ ++ a :: b :: l₂) := by
      intro l₁ l₂ a b
      have hC := congrArg (fun z : ℂ => ι (algebraMap ℂ A z)) (cdf_oddInv_swap_adj oddI' l₁ l₂ a b)
      rw [map_mul, map_mul] at hC
      rw [hneg1_cast, hneg1_cast, hC]
      split_ifs <;> simp
    have hperm_prod : ∀ (v₁ v₂ : List (ℕ ×ₗ I)), List.Perm v₁ v₂ →
        ∀ (pref : List (ℕ ×ₗ I)),
          (-1 : B) ^ descendantOddInv oddI' (pref ++ v₁) * ((pref ++ v₁).map x).prod =
          (-1 : B) ^ descendantOddInv oddI' (pref ++ v₂) * ((pref ++ v₂).map x).prod := by
      intro v₁ v₂ hp
      induction hp with
      | nil => intro _; rfl
      | cons z p' ih =>
        intro pref
        simpa [List.append_assoc] using ih (pref ++ [z])
      | swap a b l =>
        intro pref
        rw [hoddInv_swap_B pref l a b, hlist_prod_swap pref l a b]
        split_ifs with h
        · simp
        · simp
      | trans p₁ p₂ ih₁ ih₂ =>
        intro pref
        exact (ih₁ pref).trans (ih₂ pref)
    have hlist_sort_prod : ∀ (l : List (ℕ ×ₗ I)),
        let m := Multiset.toFinsupp (l : Multiset (ℕ ×ₗ I))
        (l.map x).prod =
          if ∀ j, oddI' j = true → m j ≤ 1 then
            (-1 : B) ^ descendantOddInv oddI' l * ((m.support.sort (· ≤ ·)).map fun j => x j ^ m j).prod
          else 0 := by
      intro l m
      have hp : List.Perm l (m.toMultiset.sort (· ≤ ·)) := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
        simp [m]
      have h1 := hperm_prod l (m.toMultiset.sort (· ≤ ·)) hp []
      simp only [List.nil_append] at h1
      have hodd0 : descendantOddInv oddI' (m.toMultiset.sort (· ≤ ·)) = 0 := by
        have haux : ∀ s : List (ℕ ×ₗ I), s.Pairwise (· ≤ ·) → descendantOddInv oddI' s = 0 := by
          intro s hs
          induction s with
          | nil => simp [descendantOddInv_nil]
          | cons a as ih =>
            rw [List.pairwise_cons] at hs
            have hcp0 : as.countP (fun j => oddI' j && decide (j < a)) = 0 := by
              rw [List.countP_eq_zero]
              intro j hj; simp [not_lt.mpr (hs.1 j hj)]
            have hstep : descendantOddInv oddI' (a :: as) =
                (if oddI' a then as.countP (fun j => oddI' j && decide (j < a)) else 0) +
                  descendantOddInv oddI' as := by simp [descendantOddInv_def, List.tails]
            rw [hstep, hcp0, ih hs.2]; simp
        exact haux _ (Multiset.pairwise_sort m.toMultiset (· ≤ ·))
      rw [hodd0, pow_zero, one_mul] at h1
      have hsq1 : (-1 : B) ^ descendantOddInv oddI' l * (-1 : B) ^ descendantOddInv oddI' l = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have h2 : (l.map x).prod =
          (-1 : B) ^ descendantOddInv oddI' l * ((m.toMultiset.sort (· ≤ ·)).map x).prod := by
        calc (l.map x).prod
            = ((-1 : B) ^ descendantOddInv oddI' l * (-1 : B) ^ descendantOddInv oddI' l) * (l.map x).prod := by
              rw [hsq1, one_mul]
          _ = (-1 : B) ^ descendantOddInv oddI' l * ((-1 : B) ^ descendantOddInv oddI' l * (l.map x).prod) := by
              rw [mul_assoc]
          _ = (-1 : B) ^ descendantOddInv oddI' l * ((m.toMultiset.sort (· ≤ ·)).map x).prod := by
              rw [h1]
      rw [h2, cdf_sort_prod_eq x m]
      split_ifs with hvalid
      · rfl
      · push Not at hvalid
        obtain ⟨j, hjodd, hjgt⟩ := hvalid
        have hzero_pow : x j ^ m j = 0 := by
          have hge2 : 2 ≤ m j := by omega
          rw [show m j = 2 + (m j - 2) by omega, pow_add, pow_two, hsq j hjodd, zero_mul]
        have hjmem : j ∈ m.support.sort (· ≤ ·) := by
          rw [Finset.mem_sort, Finsupp.mem_support_iff]; omega
        have hprod0 : ((m.support.sort (· ≤ ·)).map fun k => x k ^ m k).prod = 0 := by
          have h0mem : (0 : B) ∈ (m.support.sort (· ≤ ·)).map fun k => x k ^ m k := by
            rw [List.mem_map]; exact ⟨j, hjmem, hzero_pow⟩
          have haux0 : ∀ s : List B, (0 : B) ∈ s → s.prod = 0 := by
            intro s hs
            induction s with
            | nil => simp at hs
            | cons a as ih =>
              rcases List.mem_cons.mp hs with rfl | has
              · simp
              · simp [ih has]
          exact haux0 _ h0mem
        rw [hprod0, mul_zero]
    -- Step 2: expand `(u.map y).prod` over all words `l` with the same powers
    have hexpand_y : ∀ (u : List (ℕ ×ₗ Q)),
        (u.map y).prod =
          ∑ f : Fin u.length → I,
            ι (algebraMap ℂ A (descendantListProdM Mmat
              (List.ofFn fun r : Fin u.length => (toLex (fstQ (u.get r), f r) : ℕ ×ₗ I)) u)) *
            ((List.ofFn fun r : Fin u.length => (toLex (fstQ (u.get r), f r) : ℕ ×ₗ I)).map x).prod := by
      intro u
      induction u with
      | nil =>
        simp only [List.map_nil, List.prod_nil, List.length_nil]
        rw [Finset.sum_eq_single (fun r : Fin 0 => Fin.elim0 r)]
        · have hnil : (List.ofFn fun r : Fin 0 =>
              (toLex (fstQ (([] : List (ℕ ×ₗ Q)).get r), (Fin.elim0 r : I)) : ℕ ×ₗ I)) = [] := rfl
          rw [hnil]
          simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
        · intro f _ hf; exfalso; apply hf; funext r; exact Fin.elim0 r
        · intro h; exact (h (Finset.mem_univ _)).elim
      | cons q qs ih =>
        rw [List.map_cons, List.prod_cons, ih]
        dsimp only [y]
        rw [Finset.sum_mul]
        have hstep : ∑ i : I,
            ι (algebraMap ℂ A (C i (sndQ q))) * x (toLex (fstQ q, i)) *
              ∑ f : Fin qs.length → I,
                ι (algebraMap ℂ A (descendantListProdM Mmat
                  (List.ofFn fun r : Fin qs.length => (toLex (fstQ (qs.get r), f r) : ℕ ×ₗ I)) qs)) *
                ((List.ofFn fun r : Fin qs.length => (toLex (fstQ (qs.get r), f r) : ℕ ×ₗ I)).map x).prod =
            ∑ p : I × (Fin qs.length → I),
              ι (algebraMap ℂ A (C p.1 (sndQ q) * descendantListProdM Mmat
                (List.ofFn fun r : Fin qs.length => (toLex (fstQ (qs.get r), p.2 r) : ℕ ×ₗ I)) qs)) *
              (x (toLex (fstQ q, p.1)) *
                ((List.ofFn fun r : Fin qs.length => (toLex (fstQ (qs.get r), p.2 r) : ℕ ×ₗ I)).map x).prod) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [map_mul, map_mul, mul_assoc, mul_assoc]
          congr 1
          rw [← mul_assoc (x _), ← hcent, mul_assoc]
        rw [hstep]
        refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ heq
          refine Prod.ext ?_ ?_
          · simpa using congrFun heq 0
          · funext r; simpa using congrFun heq r.succ
        · intro f _
          refine ⟨(f 0, fun r => f r.succ), Finset.mem_univ _, ?_⟩
          funext r; refine Fin.cases ?_ ?_ r <;> simp
        · intro p _
          have hof : (List.ofFn fun r : Fin (q :: qs).length =>
                (toLex (fstQ ((q :: qs).get r), (Fin.cons p.1 p.2 : Fin (qs.length + 1) → I) r) : ℕ ×ₗ I)) =
              toLex (fstQ q, p.1) :: List.ofFn fun r : Fin qs.length =>
                (toLex (fstQ (qs.get r), p.2 r) : ℕ ×ₗ I) := by
            exact List.ofFn_succ
          rw [hof]
          simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil, Mmat, fstI, sndI, ofLex_toLex, ↓reduceIte, List.map_cons,
            List.prod_cons]
    -- Step 3: for every valid `mQ ∈ cdfPowerFiber Q p`, express `prod_y mQ` via `cdfTransCoeff`
    have hprod_y_eq : ∀ mQ ∈ cdfPowerFiber Q p, (∀ j, oddQ' j = true → mQ j ≤ 1) →
        ((mQ.support.sort (· ≤ ·)).map fun j => y j ^ mQ j).prod =
          ∑ m ∈ cdfPowerFiber I p,
            ι (algebraMap ℂ A (cdfTransCoeff C oddI oddQ m mQ)) *
              ((m.support.sort (· ≤ ·)).map fun j => x j ^ m j).prod := by
      intro mQ hmQ hvalidQ
      have hmQ_prof : mQ.mapDomain fstQ = p := (cdf_mem_powerFiber p mQ).mp hmQ
      let u0 : List (ℕ ×ₗ Q) := mQ.toMultiset.sort (· ≤ ·)
      rw [← cdf_sort_prod_eq y mQ, hexpand_y u0]
      have hlistProdM_fst_u0 : ∀ (l : List (ℕ ×ₗ I)),
          descendantListProdM Mmat l u0 ≠ 0 → l.map fstI = u0.map fstQ := by
        have haux : ∀ (l : List (ℕ ×ₗ I)) (u : List (ℕ ×ₗ Q)),
            descendantListProdM Mmat l u ≠ 0 → l.map fstI = u.map fstQ := by
          intro l; induction l with
          | nil => intro u h; cases u with | nil => rfl | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
          | cons a as ih =>
            intro u h; cases u with
            | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
            | cons b bs =>
              simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
              have h1 : fstI a = fstQ b := by
                by_contra hne; exact left_ne_zero_of_mul h (by simp [Mmat, hne])
              simp only [List.map_cons, h1, ih bs (right_ne_zero_of_mul h)]
        exact fun l => haux l u0
      have hmap_toI : ∀ l : List (ℕ ×ₗ I),
          (Multiset.toFinsupp (l : Multiset (ℕ ×ₗ I))).mapDomain fstI =
            Multiset.toFinsupp ((l.map fstI : List ℕ) : Multiset ℕ) := by
        intro l; induction l with
        | nil => exact Finsupp.mapDomain_zero
        | cons a as ih =>
          have h1 : ((a :: as : List (ℕ ×ₗ I)) : Multiset (ℕ ×ₗ I)) =
              {a} + (as : Multiset (ℕ ×ₗ I)) := rfl
          have h2 : (((a :: as).map fstI : List ℕ) : Multiset ℕ) =
              {fstI a} + ((as.map fstI : List ℕ) : Multiset ℕ) := rfl
          rw [h1, h2, map_add, map_add, Multiset.toFinsupp_singleton,
            Multiset.toFinsupp_singleton, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
      have hmap_toQ : ∀ u : List (ℕ ×ₗ Q),
          (Multiset.toFinsupp (u : Multiset (ℕ ×ₗ Q))).mapDomain fstQ =
            Multiset.toFinsupp ((u.map fstQ : List ℕ) : Multiset ℕ) := by
        intro u; induction u with
        | nil => exact Finsupp.mapDomain_zero
        | cons a as ih =>
          have h1 : ((a :: as : List (ℕ ×ₗ Q)) : Multiset (ℕ ×ₗ Q)) =
              {a} + (as : Multiset (ℕ ×ₗ Q)) := rfl
          have h2 : (((a :: as).map fstQ : List ℕ) : Multiset ℕ) =
              {fstQ a} + ((as.map fstQ : List ℕ) : Multiset ℕ) := rfl
          rw [h1, h2, map_add, map_add, Multiset.toFinsupp_singleton,
            Multiset.toFinsupp_singleton, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]
      have hu0_prof : Multiset.toFinsupp ((u0.map fstQ : List ℕ) : Multiset ℕ) = p := by
        rw [← hmap_toQ u0]
        have hu0_eq : Multiset.toFinsupp (u0 : Multiset (ℕ ×ₗ Q)) = mQ := by
          dsimp only [u0]; rw [Multiset.sort_eq]; ext z; simp
        rw [hu0_eq, hmQ_prof]
      -- Match `∑ f` with `∑ m ∈ cdfPowerFiber I p, ∑ l ∈ perm(m)`
      have hbij : ∑ f : Fin u0.length → I,
            ι (algebraMap ℂ A (descendantListProdM Mmat
              (List.ofFn fun r : Fin u0.length => (toLex (fstQ (u0.get r), f r) : ℕ ×ₗ I)) u0)) *
            ((List.ofFn fun r : Fin u0.length => (toLex (fstQ (u0.get r), f r) : ℕ ×ₗ I)).map x).prod =
          ∑ m ∈ cdfPowerFiber I p,
            ∑ l ∈ m.toMultiset.toList.permutations.toFinset,
              ι (algebraMap ℂ A (descendantListProdM Mmat l u0)) * (l.map x).prod := by
        rw [Finset.sum_sigma' (cdfPowerFiber I p)
          (fun m => m.toMultiset.toList.permutations.toFinset)
          (fun _ l => ι (algebraMap ℂ A (descendantListProdM Mmat l u0)) * (l.map x).prod)]
        symm
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun z => z.2.map fstI = u0.map fstQ)]
        have hrest : ∑ z ∈ (Finset.sigma (cdfPowerFiber I p)
              fun m => m.toMultiset.toList.permutations.toFinset).filter
              (fun z => ¬ z.2.map fstI = u0.map fstQ),
            ι (algebraMap ℂ A (descendantListProdM Mmat z.2 u0)) * (z.2.map x).prod = 0 := by
          refine Finset.sum_eq_zero fun z hz => ?_
          have hne : z.2.map fstI ≠ u0.map fstQ := (Finset.mem_filter.mp hz).2
          have h0 : descendantListProdM Mmat z.2 u0 = 0 := by
            by_contra h; exact hne (hlistProdM_fst_u0 z.2 h)
          rw [h0, map_zero, map_zero, zero_mul]
        rw [hrest, add_zero]
        symm
        refine Finset.sum_bij
          (fun f _ =>
            let l : List (ℕ ×ₗ I) :=
              List.ofFn fun r : Fin u0.length => (toLex (fstQ (u0.get r), f r) : ℕ ×ₗ I)
            ⟨Multiset.toFinsupp (l : Multiset (ℕ ×ₗ I)), l⟩) ?_ ?_ ?_ ?_
        · intro f _
          let l : List (ℕ ×ₗ I) :=
            List.ofFn fun r : Fin u0.length => (toLex (fstQ (u0.get r), f r) : ℕ ×ₗ I)
          have hfst_l : l.map fstI = u0.map fstQ := by
            dsimp only [l]; rw [List.map_ofFn]
            refine List.ext_get (by simp) fun i hi1 hi2 => by simp [fstI]
          have hmp : (Multiset.toFinsupp (l : Multiset (ℕ ×ₗ I))).mapDomain fstI = p := by
            rw [hmap_toI, hfst_l, hu0_prof]
          refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨(cdf_mem_powerFiber _ _).mpr hmp, ?_⟩, hfst_l⟩
          rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, Multiset.coe_toList,
            Multiset.toFinsupp_toMultiset]
        · intro f₁ _ f₂ _ heq
          have hl_eq : (List.ofFn fun r : Fin u0.length => (toLex (fstQ (u0.get r), f₁ r) : ℕ ×ₗ I)) =
              (List.ofFn fun r : Fin u0.length => (toLex (fstQ (u0.get r), f₂ r) : ℕ ×ₗ I)) :=
            eq_of_heq (Sigma.mk.inj heq).2
          funext r
          have hget := congrArg (fun l : List (ℕ ×ₗ I) => l[r.val]?) hl_eq
          simp only [List.getElem?_ofFn, r.isLt, ↓reduceDIte, Option.some.injEq] at hget
          exact congrArg sndI hget
        · intro z hz
          rcases z with ⟨m, l⟩
          have hsig := Finset.mem_sigma.mp (Finset.mem_filter.mp hz).1
          have hfst : l.map fstI = u0.map fstQ := (Finset.mem_filter.mp hz).2
          have hlen : l.length = u0.length := by
            have := congrArg List.length hfst; simpa using this
          refine ⟨fun r => sndI (l.get (r.cast hlen.symm)), Finset.mem_univ _, ?_⟩
          have hl_eq : (List.ofFn fun r : Fin u0.length =>
              (toLex (fstQ (u0.get r), sndI (l.get (r.cast hlen.symm))) : ℕ ×ₗ I)) = l := by
            refine List.ext_get (by rw [List.length_ofFn, hlen]) fun i hi1 hi2 => ?_
            rw [List.get_ofFn]
            have h1 : (l.map fstI)[i]'(by rw [List.length_map]; exact hi2) =
                (u0.map fstQ)[i]'(by rw [List.length_map]; omega) := by
              simp only [hfst]
            have hfst_i : fstQ (u0.get ⟨i, by omega⟩) = fstI (l.get ⟨i, hi2⟩) := by
              simpa [List.get_eq_getElem] using h1.symm
            exact Equiv.injective ofLex (Prod.ext hfst_i rfl)
          have hm_eq : Multiset.toFinsupp (l : Multiset (ℕ ×ₗ I)) = m := by
            have hp : List.Perm l m.toMultiset.toList :=
              List.mem_permutations.mp (List.mem_toFinset.mp hsig.2)
            rw [show (l : Multiset (ℕ ×ₗ I)) = m.toMultiset from by
              rw [← Multiset.coe_toList m.toMultiset]; exact Multiset.coe_eq_coe.mpr hp]
            ext z'; simp
          exact Sigma.ext (by dsimp only; rw [hl_eq, hm_eq]) (heq_of_eq hl_eq)
        · intro f _; rfl
      rw [hbij]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_prof : m.mapDomain fstI = p := (cdf_mem_powerFiber p m).mp hm
      by_cases hvalidI : ∀ j, oddI' j = true → m j ≤ 1
      · have htc : cdfTransCoeff C oddI oddQ m mQ =
            ∑ l ∈ m.toMultiset.toList.permutations.toFinset,
              (-1 : ℂ) ^ descendantOddInv oddI' l * descendantListProdM Mmat l u0 := by
          simp only [cdfTransCoeff]
          exact ite_eq_left_iff.mpr (fun hn => (hn ⟨hvalidI, hvalidQ, hm_prof.trans hmQ_prof.symm⟩).elim)
        rw [htc, map_sum, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl_m : Multiset.toFinsupp (l : Multiset (ℕ ×ₗ I)) = m := by
          have hp : List.Perm l m.toMultiset.toList :=
            List.mem_permutations.mp (List.mem_toFinset.mp hl)
          rw [show (l : Multiset (ℕ ×ₗ I)) = m.toMultiset from by
            rw [← Multiset.coe_toList m.toMultiset]; exact Multiset.coe_eq_coe.mpr hp]
          ext z'; simp
        have hlp := hlist_sort_prod l
        dsimp only at hlp
        rw [hl_m, ite_eq_left_iff.mpr (fun hn => (hn hvalidI).elim)] at hlp
        rw [hlp, map_mul, map_mul, hneg1_cast, ← mul_assoc]
        congr 1
        rw [← map_mul, ← map_mul, mul_comm, map_mul, map_mul]
      · have htc0 : cdfTransCoeff C oddI oddQ m mQ = 0 := by
          simp only [cdfTransCoeff]
          exact ite_eq_right_iff.mpr (fun h => (hvalidI h.1).elim)
        rw [htc0, map_zero, map_zero, zero_mul]
        refine Finset.sum_eq_zero fun l hl => ?_
        have hl_m : Multiset.toFinsupp (l : Multiset (ℕ ×ₗ I)) = m := by
          have hp : List.Perm l m.toMultiset.toList :=
            List.mem_permutations.mp (List.mem_toFinset.mp hl)
          rw [show (l : Multiset (ℕ ×ₗ I)) = m.toMultiset from by
            rw [← Multiset.coe_toList m.toMultiset]; exact Multiset.coe_eq_coe.mpr hp]
          ext z'; simp
        have hlp := hlist_sort_prod l
        dsimp only at hlp
        rw [hl_m, ite_eq_right_iff.mpr (fun h => (hvalidI h).elim)] at hlp
        rw [hlp, mul_zero]
    -- Step 4: assemble the fiber identity
    calc ∑ m ∈ cdfPowerFiber I p,
            ι (fI m) * ((m.support.sort (· ≤ ·)).map fun j => x j ^ m j).prod
        = ∑ m ∈ cdfPowerFiber I p,
            (∑ mQ ∈ cdfPowerFiber Q p,
              ι (algebraMap ℂ A (cdfTransCoeff C oddI oddQ m mQ)) * ι (fQ mQ)) *
            ((m.support.sort (· ≤ ·)).map fun j => x j ^ m j).prod := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [hfI_eq m, (cdf_mem_powerFiber p m).mp hm, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun mQ _ => map_mul ι _ _
      _ = ∑ mQ ∈ cdfPowerFiber Q p,
            ι (fQ mQ) * ∑ m ∈ cdfPowerFiber I p,
              ι (algebraMap ℂ A (cdfTransCoeff C oddI oddQ m mQ)) *
                ((m.support.sort (· ≤ ·)).map fun j => x j ^ m j).prod := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun mQ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [hcent _ (ι (fQ mQ)), mul_assoc]
      _ = ∑ mQ ∈ cdfPowerFiber Q p,
            ι (fQ mQ) * ((mQ.support.sort (· ≤ ·)).map fun j => y j ^ mQ j).prod := by
          refine Finset.sum_congr rfl fun mQ hmQ => ?_
          by_cases hvalidQ : ∀ j, oddQ' j = true → mQ j ≤ 1
          · rw [hprod_y_eq mQ hmQ hvalidQ]
          · have hinvQ : ¬ validQ mQ := by
              intro hv; apply hvalidQ; intro j hj
              exact hv j ((hzmod_iff (degQ (sndQ j))).mpr hj)
            rw [hfQ_invalid mQ hinvQ, map_zero, zero_mul, zero_mul]
  -- Check `t` satisfies supercommutativity and square-zero in `A`
  have ht_comm : ∀ (n₁ n₂ : ℤ) (i₁ i₂ : I),
      t n₁ i₁ * t n₂ i₂ =
        if oddI i₁ = true ∧ oddI i₂ = true then -(t n₂ i₂ * t n₁ i₁) else t n₂ i₂ * t n₁ i₁ := by
    intro n₁ n₂ i₁ i₂
    obtain ⟨w₁, hw₁⟩ := ht_hom n₁ i₁
    obtain ⟨w₂, hw₂⟩ := ht_hom n₂ i₂
    have hsc := SupercommutativeRing.supercomm hw₁ hw₂
    have h1 : (-(degI i₁ : ZMod 2) = 1) ↔ oddI i₁ = true := by
      have : -(degI i₁ : ZMod 2) = (degI i₁ : ZMod 2) := by
        rcases hzmod2_cases (degI i₁ : ZMod 2) with h | h <;> rw [h] <;> decide
      rw [this]; exact hzmod_iff (degI i₁)
    have h2 : (-(degI i₂ : ZMod 2) = 1) ↔ oddI i₂ = true := by
      have : -(degI i₂ : ZMod 2) = (degI i₂ : ZMod 2) := by
        rcases hzmod2_cases (degI i₂ : ZMod 2) with h | h <;> rw [h] <;> decide
      rw [this]; exact hzmod_iff (degI i₂)
    simpa only [h1, h2] using hsc
  have ht_sq : ∀ (n : ℤ) (i : I), oddI i = true → t n i * t n i = 0 := by
    intro n i hi
    obtain ⟨w, hw⟩ := ht_hom n i
    have h1 : -(degI i : ZMod 2) = 1 := by
      have h2 : (degI i : ZMod 2) = 1 := (hzmod_iff (degI i)).mpr hi
      rw [h2]; decide
    rw [h1] at hw
    exact hoddSq w (t n i) hw
  have hu_hom : ∀ (n : ℤ) (q : Q),
      ∀ p_par : ZMod 2, parityAut p_par (u n q) =
        (-1 : A) ^ (p_par.val * (degQ q : ZMod 2).val) * u n q := by
    intro n q p_par
    dsimp only [u]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hC0 : C i q = 0
    · simp [hC0]
    · obtain ⟨w, hw⟩ := ht_hom n i
      rw [map_mul, hparityAut_even p_par 0 _ (hscal _), hparityAut_pow p_par (degI i) w _ hw,
        ← hCdeg i q hC0, ← mul_assoc, ← mul_assoc]
      congr 1
      have hneg_comm : ∀ (m : ℕ) (b : A), (-1 : A) ^ m * b = b * (-1 : A) ^ m := fun m b => by
        simpa using (Int.cast_commute ((-1 : ℤ) ^ m) b).eq
      exact (hneg_comm _ _).symm
  -- 0th derivative fiber identity
  have h0 : ∀ p : ℕ →₀ ℕ,
      ∑ m ∈ cdfPowerFiber I p, termI fI m = ∑ mQ ∈ cdfPowerFiber Q p, termQ fQ mQ := fun p => by
    simpa only [termI, termQ, u, fstI, sndI, fstQ, sndQ, RingHom.id_apply, ofLex_toLex] using
      hgen_fiber (RingHom.id A) (fun j => t (fstI j) (sndI j))
        (fun j₁ j₂ => ht_comm _ _ _ _) (fun j hj => ht_sq _ _ hj) hscal_comm p
  -- Helper: `fI m` is fixed by `parityAut p_par` and vanishes on invalid `m`
  have hfI_even_aut : ∀ (p_par : ZMod 2) (m : (ℕ ×ₗ I) →₀ ℕ), parityAut p_par (fI m) = fI m := by
    intro p_par m
    rw [hfI_eq m, map_sum]
    refine Finset.sum_congr rfl fun mQ _ => ?_
    obtain ⟨w, hw⟩ := hfQ_even mQ
    rw [map_mul, hparityAut_even p_par 0 _ (hscal _), hparityAut_even p_par w _ hw]
  have hfQ_even_aut : ∀ (p_par : ZMod 2) (mQ : (ℕ ×ₗ Q) →₀ ℕ), parityAut p_par (fQ mQ) = fQ mQ := by
    intro p_par mQ
    obtain ⟨w, hw⟩ := hfQ_even mQ
    exact hparityAut_even p_par w _ hw
  have hfI_inv : ∀ m, ¬ validI m → fI m = 0 := by
    intro m hm
    rw [hfI_eq m]
    refine Finset.sum_eq_zero fun mQ _ => ?_
    have hnot : ¬ ∀ j, oddI' j = true → m j ≤ 1 := by
      intro hv; apply hm; intro j hj
      exact hv j ((hzmod_iff (degI (sndI j))).mp hj)
    have htc0 : cdfTransCoeff C oddI oddQ m mQ = 0 := by
      simp only [cdfTransCoeff]
      exact ite_eq_right_iff.mpr (fun h => (hnot h.1).elim)
    rw [htc0, map_zero, zero_mul]
  -- 1st derivative fiber identity (in `B` with involution `σB`, for reuse in 2nd derivative!)
  have h1_gen : ∀ {B : Type uA} [Ring B] (σB : B →+* B) (ι : A →+* B)
      (x : (ℕ ×ₗ I) → B)
      (hcomm : ∀ j₁ j₂, x j₁ * x j₂ =
        if oddI' j₁ = true ∧ oddI' j₂ = true then -(x j₂ * x j₁) else x j₂ * x j₁)
      (hsq : ∀ j, oddI' j = true → x j * x j = 0)
      (hcent : ∀ (c : ℂ) (b : B), ι (algebraMap ℂ A c) * b = b * ι (algebraMap ℂ A c))
      (k₀ : ℕ) (i₀ : I)
      (hσ_fI : ∀ m, σB (ι (fI m)) = ι (fI m))
      (hσ_fQ : ∀ mQ, σB (ι (fQ mQ)) = ι (fQ mQ))
      (hσ_x : ∀ j, σB (x j) =
        (-1 : B) ^ ((degI i₀ : ZMod 2).val * (degI (sndI j) : ZMod 2).val) * x j)
      (hσ_scal : ∀ c : ℂ, σB (ι (algebraMap ℂ A c)) = ι (algebraMap ℂ A c))
      (p : ℕ →₀ ℕ),
      let y : (ℕ ×ₗ Q) → B := fun j =>
        ∑ i : I, ι (algebraMap ℂ A (C i (sndQ j))) * x (toLex (fstQ j, i))
      ∑ m ∈ cdfPowerFiber I p,
          ι (DI (toLex (k₀, i₀)) fI m) * ((m.support.sort (· ≤ ·)).map fun j => x j ^ m j).prod =
        ∑ q : Q, ι (algebraMap ℂ A (C i₀ q)) *
          ∑ mQ ∈ cdfPowerFiber Q p,
            ι (DQ (toLex (k₀, q)) fQ mQ) * ((mQ.support.sort (· ≤ ·)).map fun j => y j ^ mQ j).prod := by
    intro B _ σB ι x hcomm hsq hcent k₀ i₀ hσ_fI hσ_fQ hσ_x hσ_scal p y
    let _ : Ring (CdfSuperDual B) := cdfSuperDualRing σB
    let ιSD : A →+* CdfSuperDual B :=
      { toFun := fun a => ⟨ι a, 0⟩
        map_one' := congrArg (fun b => CdfSuperDual.mk b (0 : B)) (map_one ι)
        map_mul' := fun a₁ a₂ => by
          refine congrArg₂ CdfSuperDual.mk (map_mul ι a₁ a₂) ?_
          change (0 : B) = σB (ι a₁) * 0 + 0 * ι a₂
          simp
        map_zero' := congrArg (fun b => CdfSuperDual.mk b (0 : B)) (map_zero ι)
        map_add' := fun a₁ a₂ => by
          refine congrArg₂ CdfSuperDual.mk (map_add ι a₁ a₂) ?_
          change (0 : B) = 0 + 0
          simp }
    let x' : (ℕ ×ₗ I) → CdfSuperDual B := fun j =>
      ⟨x j, if fstI j = k₀ then (if sndI j = i₀ then 1 else 0) else 0⟩
    have hx'_comm : ∀ j₁ j₂, x' j₁ * x' j₂ =
        if oddI' j₁ = true ∧ oddI' j₂ = true then -(x' j₂ * x' j₁) else x' j₂ * x' j₁ := by
      intro j₁ j₂
      dsimp only [x']
      have hc := hcomm j₁ j₂
      have h1 : ∀ j, (if fstI j = k₀ then (if sndI j = i₀ then (1 : B) else 0) else 0) =
          if j = toLex (k₀, i₀) then 1 else 0 := fun j => by
        by_cases h : j = toLex (k₀, i₀)
        · subst h; simp [fstI, sndI]
        · have hne : ¬ (fstI j = k₀ ∧ sndI j = i₀) := by
            rintro ⟨h1, h2⟩; exact h (Equiv.injective ofLex (Prod.ext h1 h2))
          rw [ite_eq_right h]
          split_ifs with h1' h2'
          · exact (hne ⟨h1', h2'⟩).elim
          · rfl
          · rfl
      simp_rw [h1]
      by_cases hj1 : j₁ = toLex (k₀, i₀) <;> by_cases hj2 : j₂ = toLex (k₀, i₀)
      · subst hj1; subst hj2
        simp only [↓reduceIte]
        by_cases ho : oddI' (toLex (k₀, i₀)) = true
        · simp only [ho, and_self, ↓reduceIte]
          have hdeg1 : (degI i₀ : ZMod 2) = 1 := (hzmod_iff (degI i₀)).mpr ho
          have hσ1 : σB (x (toLex (k₀, i₀))) = -x (toLex (k₀, i₀)) := by
            rw [hσ_x, show sndI (toLex (k₀, i₀)) = i₀ from rfl, hdeg1]; simp [ZMod.val_one]
          refine congrArg₂ CdfSuperDual.mk ?_ ?_
          · change x (toLex (k₀, i₀)) * x (toLex (k₀, i₀)) = -(x (toLex (k₀, i₀)) * x (toLex (k₀, i₀)))
            rw [hsq _ ho, neg_zero]
          · change σB (x (toLex (k₀, i₀))) * 1 + 1 * x (toLex (k₀, i₀)) =
              -(σB (x (toLex (k₀, i₀))) * 1 + 1 * x (toLex (k₀, i₀)))
            rw [hσ1, mul_one, one_mul, neg_add_cancel, neg_zero]
        · simp [ho]
      · subst hj1
        simp only [↓reduceIte, hj2]
        have hσ2 := hσ_x j₂
        by_cases ho1 : oddI' (toLex (k₀, i₀)) = true <;> by_cases ho2 : oddI' j₂ = true
        · simp only [ho1, ho2, and_self, ↓reduceIte] at hc ⊢
          have hd1 : (degI i₀ : ZMod 2) = 1 := (hzmod_iff (degI i₀)).mpr ho1
          have hd2 : (degI (sndI j₂) : ZMod 2) = 1 := (hzmod_iff (degI (sndI j₂))).mpr ho2
          rw [hd1, hd2] at hσ2
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x (toLex (k₀, i₀))) * 0 + 1 * x j₂ = -(σB (x j₂) * 1 + 0 * x (toLex (k₀, i₀)))
          simp [hσ2, ZMod.val_one]
        · simp [ho1, ho2] at hc ⊢
          have hd2 : (degI (sndI j₂) : ZMod 2) = 0 :=
            hzmod2_eq_zero _ fun h => ho2 ((hzmod_iff _).mp h)
          rw [hd2] at hσ2
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x (toLex (k₀, i₀))) * 0 + 1 * x j₂ = σB (x j₂) * 1 + 0 * x (toLex (k₀, i₀))
          simp [hσ2, ZMod.val_zero]
        · simp [ho1, ho2] at hc ⊢
          have hd1 : (degI i₀ : ZMod 2) = 0 :=
            hzmod2_eq_zero _ fun h => ho1 ((hzmod_iff _).mp h)
          rw [hd1] at hσ2
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x (toLex (k₀, i₀))) * 0 + 1 * x j₂ = σB (x j₂) * 1 + 0 * x (toLex (k₀, i₀))
          simp [hσ2, ZMod.val_zero]
        · simp [ho1, ho2] at hc ⊢
          have hd1 : (degI i₀ : ZMod 2) = 0 :=
            hzmod2_eq_zero _ fun h => ho1 ((hzmod_iff _).mp h)
          rw [hd1] at hσ2
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x (toLex (k₀, i₀))) * 0 + 1 * x j₂ = σB (x j₂) * 1 + 0 * x (toLex (k₀, i₀))
          simp [hσ2, ZMod.val_zero]
      · subst hj2
        simp only [↓reduceIte, hj1]
        have hσ1 := hσ_x j₁
        by_cases ho1 : oddI' j₁ = true <;> by_cases ho2 : oddI' (toLex (k₀, i₀)) = true
        · simp only [ho1, ho2, and_self, ↓reduceIte] at hc ⊢
          have hd1 : (degI (sndI j₁) : ZMod 2) = 1 := (hzmod_iff _).mpr ho1
          have hd2 : (degI i₀ : ZMod 2) = 1 := (hzmod_iff _).mpr ho2
          rw [hd1, hd2] at hσ1
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x j₁) * 1 + 0 * x (toLex (k₀, i₀)) = -(σB (x (toLex (k₀, i₀))) * 0 + 1 * x j₁)
          simp [hσ1, ZMod.val_one]
        · simp [ho1, ho2] at hc ⊢
          have hd2 : (degI i₀ : ZMod 2) = 0 :=
            hzmod2_eq_zero _ fun h => ho2 ((hzmod_iff _).mp h)
          rw [hd2] at hσ1
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x j₁) * 1 + 0 * x (toLex (k₀, i₀)) = σB (x (toLex (k₀, i₀))) * 0 + 1 * x j₁
          simp [hσ1, ZMod.val_zero]
        · simp [ho1, ho2] at hc ⊢
          have hd1 : (degI (sndI j₁) : ZMod 2) = 0 :=
            hzmod2_eq_zero _ fun h => ho1 ((hzmod_iff _).mp h)
          rw [hd1] at hσ1
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x j₁) * 1 + 0 * x (toLex (k₀, i₀)) = σB (x (toLex (k₀, i₀))) * 0 + 1 * x j₁
          simp [hσ1, ZMod.val_zero]
        · simp [ho1, ho2] at hc ⊢
          have hd2 : (degI i₀ : ZMod 2) = 0 :=
            hzmod2_eq_zero _ fun h => ho2 ((hzmod_iff _).mp h)
          rw [hd2] at hσ1
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x j₁) * 1 + 0 * x (toLex (k₀, i₀)) = σB (x (toLex (k₀, i₀))) * 0 + 1 * x j₁
          simp [hσ1, ZMod.val_zero]
      · simp only [hj1, hj2, ↓reduceIte]
        by_cases ho : oddI' j₁ = true ∧ oddI' j₂ = true
        · simp only [ho] at hc ⊢
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x j₁) * 0 + 0 * x j₂ = -(σB (x j₂) * 0 + 0 * x j₁)
          simp
        · simp only [ho] at hc ⊢
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σB (x j₁) * 0 + 0 * x j₂ = σB (x j₂) * 0 + 0 * x j₁
          simp
    have hx'_sq : ∀ j, oddI' j = true → x' j * x' j = 0 := by
      intro j hj
      dsimp only [x']
      by_cases h1 : fstI j = k₀ ∧ sndI j = i₀
      · have hdeg1 : (degI i₀ : ZMod 2) = 1 := (hzmod_iff (degI i₀)).mpr (h1.2 ▸ hj)
        have hσj : σB (x j) = -x j := by
          rw [hσ_x, h1.2, hdeg1]; simp [ZMod.val_one]
        simp only [h1.1, h1.2, ↓reduceIte]
        refine congrArg₂ CdfSuperDual.mk (hsq j hj) ?_
        change σB (x j) * 1 + 1 * x j = 0
        rw [hσj, mul_one, one_mul, neg_add_cancel]
      · have h0 : (if fstI j = k₀ then (if sndI j = i₀ then (1 : B) else 0) else 0) = 0 := by
          split_ifs with hk hi
          · exact (h1 ⟨hk, hi⟩).elim
          · rfl
          · rfl
        rw [h0]
        refine congrArg₂ CdfSuperDual.mk (hsq j hj) ?_
        change σB (x j) * 0 + 0 * x j = 0; simp
    have hcentSD : ∀ (c : ℂ) (b : CdfSuperDual B), ιSD (algebraMap ℂ A c) * b = b * ιSD (algebraMap ℂ A c) := by
      intro c b
      rcases b with ⟨b1, b2⟩
      refine congrArg₂ CdfSuperDual.mk (hcent c b1) ?_
      change σB (ι (algebraMap ℂ A c)) * b2 + 0 * b1 = σB b1 * 0 + b2 * ι (algebraMap ℂ A c)
      rw [hσ_scal c, zero_mul, add_zero, mul_zero, zero_add, hcent c b2]
    have hfib := hgen_fiber ιSD x' hx'_comm hx'_sq hcentSD (p + Finsupp.single k₀ 1)
    dsimp only at hfib
    -- Identify `y'` in `hfib`
    have hy'_eq : ∀ j : ℕ ×ₗ Q,
        (∑ i : I, ιSD (algebraMap ℂ A (C i (sndQ j))) * x' (toLex (fstQ j, i))) =
        ⟨y j, if fstQ j = k₀ then ι (algebraMap ℂ A (C i₀ (sndQ j))) else 0⟩ := by
      intro j
      have hsum_mk : ∀ (s : Finset I) (F : I → CdfSuperDual B),
          ∑ i ∈ s, F i = ⟨∑ i ∈ s, (F i).fst, ∑ i ∈ s, (F i).snd⟩ := by
        intro s F
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, ih]; rfl
      rw [hsum_mk]
      refine congrArg₂ CdfSuperDual.mk rfl ?_
      have hterm : ∀ i : I,
          (ιSD (algebraMap ℂ A (C i (sndQ j))) * x' (toLex (fstQ j, i))).snd =
            if fstQ j = k₀ then (if i = i₀ then ι (algebraMap ℂ A (C i₀ (sndQ j))) else 0) else 0 := by
        intro i
        change σB (ι (algebraMap ℂ A (C i (sndQ j)))) *
            (if fstI (toLex (fstQ j, i)) = k₀ then (if sndI (toLex (fstQ j, i)) = i₀ then 1 else 0) else 0) +
            0 * x (toLex (fstQ j, i)) = _
        rw [hσ_scal, zero_mul, add_zero]
        have hf : fstI (toLex (fstQ j, i)) = fstQ j := rfl
        have hs : sndI (toLex (fstQ j, i)) = i := rfl
        rw [hf, hs]
        by_cases hk : fstQ j = k₀
        · simp only [hk, ↓reduceIte]
          by_cases hi : i = i₀
          · subst hi; simp
          · simp [hi]
        · simp [hk]
      simp_rw [hterm]
      by_cases hk : fstQ j = k₀
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      · simp [hk]
    simp_rw [hy'_eq] at hfib
    have hsnd := congrArg CdfSuperDual.snd hfib
    have hσ_y : ∀ j : ℕ ×ₗ Q, σB (y j) =
        (-1 : B) ^ ((degI i₀ : ZMod 2).val * (degQ (sndQ j) : ZMod 2).val) * y j := by
      intro j
      dsimp only [y]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hC0 : C i (sndQ j) = 0
      · simp [hC0]
      · rw [map_mul, hσ_scal, hσ_x, show sndI (toLex (fstQ j, i)) = i from rfl,
          ← hCdeg i (sndQ j) hC0, ← mul_assoc, ← mul_assoc]
        congr 1
        have hneg_comm : ∀ (m : ℕ) (b : B), (-1 : B) ^ m * b = b * (-1 : B) ^ m := fun m b => by
          simpa using (Int.cast_commute ((-1 : ℤ) ^ m) b).eq
        exact (hneg_comm _ _).symm
    have hL := cdf_superDual_diff_one_side σB degI (degI i₀ : ZMod 2) k₀ (fun m => ι (fI m)) x
      (fun i => if i = i₀ then 1 else 0) hσ_fI
      (fun m hm => by rw [hfI_inv m hm, map_zero]) hσ_x
      (fun a b => by split_ifs <;> simp)
      (fun a ha => if h : a = i₀ then h ▸ rfl else (ha (ite_eq_right h)).elim) p
    have hR := cdf_superDual_diff_one_side σB degQ (degI i₀ : ZMod 2) k₀ (fun mQ => ι (fQ mQ)) y
      (fun q => ι (algebraMap ℂ A (C i₀ q))) hσ_fQ
      (fun mQ hmQ => by rw [hfQ_invalid mQ hmQ, map_zero]) hσ_y
      (fun q b => hcent (C i₀ q) b)
      (fun q hq => by
        have hCne : C i₀ q ≠ 0 := fun h0 => hq (by rw [h0, map_zero, map_zero])
        rw [hCdeg i₀ q hCne]) p
    dsimp only at hL hR
    have hιSD : ∀ a, ιSD a = ⟨ι a, 0⟩ := fun _ => rfl
    simp_rw [hιSD] at hsnd
    dsimp only [x', fstI, sndI, fstQ, sndQ] at hsnd
    rw [hL, hR] at hsnd
    have hL_simp : ∑ a : I, (if a = i₀ then (1 : B) else 0) *
        ∑ m' ∈ cdfPowerFiber I p,
          (if validI (m' + Finsupp.single (toLex (k₀, a)) 1) then
            (-1 : B) ^ ((degI (sndI (toLex (k₀, a))) : ZMod 2).val *
              m'.sum fun l e => if l < toLex (k₀, a) then (degI (sndI l) : ZMod 2).val * e else 0) *
            (m' (toLex (k₀, a)) + 1 : ℕ) * ι (fI (m' + Finsupp.single (toLex (k₀, a)) 1))
          else 0) * ((m'.support.sort (· ≤ ·)).map fun j => x j ^ m' j).prod =
        ∑ m' ∈ cdfPowerFiber I p,
          ι (DI (toLex (k₀, i₀)) fI m') * ((m'.support.sort (· ≤ ·)).map fun j => x j ^ m' j).prod := by
      rw [Finset.sum_eq_single i₀]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun m' _ => ?_
        congr 1
        dsimp only [DI]
        split_ifs <;> simp [map_mul, map_pow, map_neg, map_one, map_natCast, sndI]
      · intro a _ ha; simp [ha]
      · intro h; exact (h (Finset.mem_univ i₀)).elim
    have hR_simp : ∑ q : Q, ι (algebraMap ℂ A (C i₀ q)) *
        ∑ mQ ∈ cdfPowerFiber Q p,
          (if validQ (mQ + Finsupp.single (toLex (k₀, q)) 1) then
            (-1 : B) ^ ((degQ (sndQ (toLex (k₀, q))) : ZMod 2).val *
              mQ.sum fun l e => if l < toLex (k₀, q) then (degQ (sndQ l) : ZMod 2).val * e else 0) *
            (mQ (toLex (k₀, q)) + 1 : ℕ) * ι (fQ (mQ + Finsupp.single (toLex (k₀, q)) 1))
          else 0) * ((mQ.support.sort (· ≤ ·)).map fun j => y j ^ mQ j).prod =
        ∑ q : Q, ι (algebraMap ℂ A (C i₀ q)) *
          ∑ mQ ∈ cdfPowerFiber Q p,
            ι (DQ (toLex (k₀, q)) fQ mQ) * ((mQ.support.sort (· ≤ ·)).map fun j => y j ^ mQ j).prod := by
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun mQ _ => ?_
      congr 1
      dsimp only [DQ]
      split_ifs <;> simp [map_mul, map_pow, map_neg, map_one, map_natCast, sndQ]
    rw [← hL_simp, ← hR_simp]
    exact hsnd
  -- 1st derivative in `A`
  have h1 : ∀ (k₀ : ℕ) (i₀ : I) (p : ℕ →₀ ℕ),
      ∑ m ∈ cdfPowerFiber I p, termI (DI (toLex (k₀, i₀)) fI) m =
        ∑ q : Q, algebraMap ℂ A (C i₀ q) *
          ∑ mQ ∈ cdfPowerFiber Q p, termQ (DQ (toLex (k₀, q)) fQ) mQ := fun k₀ i₀ p => by
    simpa only [termI, termQ, u, fstI, sndI, fstQ, sndQ, RingHom.id_apply, ofLex_toLex] using
      h1_gen (parityAut (degI i₀ : ZMod 2)) (RingHom.id A) (fun j => t (fstI j) (sndI j))
        (fun _ _ => ht_comm _ _ _ _) (fun _ hj => ht_sq _ _ hj) hscal_comm k₀ i₀
        (hfI_even_aut _) (hfQ_even_aut _)
        (fun j => by
          obtain ⟨w, hw⟩ := ht_hom (fstI j) (sndI j)
          exact hparityAut_pow (degI i₀ : ZMod 2) (degI (sndI j) : ZMod 2) w _ hw)
        (fun c => hparityAut_even _ 0 _ (hscal c)) p
  -- 2nd derivative in `A`: apply `h1_gen` to `CdfSuperDual A` (twisted by `parityAut (degI i₁)`)!
  have h2 : ∀ (l₀ k₀ : ℕ) (i₁ i₀ : I) (p : ℕ →₀ ℕ),
      ∑ m ∈ cdfPowerFiber I p, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) m =
        ∑ q₁ : Q, ∑ q₀ : Q, algebraMap ℂ A (C i₁ q₁ * C i₀ q₀) *
          ∑ mQ ∈ cdfPowerFiber Q p, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) mQ := by
    intro l₀ k₀ i₁ i₀ p
    let p₁ : ZMod 2 := (degI i₁ : ZMod 2)
    let p₀ : ZMod 2 := (degI i₀ : ZMod 2)
    let σ₁ : A →+* A := parityAut p₁
    let σ₀ : A →+* A := parityAut p₀
    let _ : Ring (CdfSuperDual A) := cdfSuperDualRing σ₁
    have hσ_comm : ∀ a : A, σ₀ (σ₁ a) = σ₁ (σ₀ a) := by
      intro a
      have ha := (DirectSum.decomposeAddEquiv grading).symm_apply_apply a
      rw [← ha]
      generalize DirectSum.decomposeAddEquiv grading a = da
      induction da using DirectSum.induction_on with
      | zero => simp
      | add x y ihx ihy => simp only [map_add, ihx, ihy]
      | of w x =>
        have hx_eq : (DirectSum.decomposeAddEquiv grading).symm (DirectSum.of _ w x) = (x : A) := by
          rw [← DirectSum.decompose_of_mem grading x.2]
          exact (DirectSum.decomposeAddEquiv grading).symm_apply_apply (x : A)
        rw [hx_eq]
        dsimp only [σ₀, σ₁]
        have h1 := hparityAut_hom p₁ w _ x.2
        have h0 := hparityAut_hom p₀ w _ x.2
        by_cases hA : p₀ = 1 ∧ w.2 = 1
        · rw [ite_eq_left hA] at h0
          by_cases hB : p₁ = 1 ∧ w.2 = 1
          · rw [ite_eq_left hB] at h1; rw [h1, h0, map_neg, map_neg, h0, h1]
          · rw [ite_eq_right hB] at h1; rw [h1, h0, map_neg, h1]
        · rw [ite_eq_right hA] at h0
          by_cases hB : p₁ = 1 ∧ w.2 = 1
          · rw [ite_eq_left hB] at h1; rw [h1, h0, map_neg, h0, h1]
          · rw [ite_eq_right hB] at h1; rw [h1, h0, h1]
    let sgn : A := (-1 : A) ^ (p₀.val * p₁.val)
    have hsgn_comm : ∀ a : A, sgn * a = a * sgn := by
      intro a; dsimp only [sgn]
      rcases hzmod2_cases p₀ with hp₀ | hp₀ <;> rcases hzmod2_cases p₁ with hp₁ | hp₁ <;>
        simp [hp₀, hp₁, ZMod.val_zero, ZMod.val_one]
    let σ₀SD : CdfSuperDual A →+* CdfSuperDual A :=
      { toFun := fun z => ⟨σ₀ z.fst, sgn * σ₀ z.snd⟩
        map_one' := by
          refine congrArg₂ CdfSuperDual.mk (map_one σ₀) ?_
          change sgn * σ₀ 0 = 0; simp
        map_mul' := fun z₁ z₂ => by
          rcases z₁ with ⟨a₁, b₁⟩; rcases z₂ with ⟨a₂, b₂⟩
          refine congrArg₂ CdfSuperDual.mk (map_mul σ₀ a₁ a₂) ?_
          change sgn * σ₀ (σ₁ a₁ * b₂ + b₁ * a₂) =
            σ₁ (σ₀ a₁) * (sgn * σ₀ b₂) + (sgn * σ₀ b₁) * σ₀ a₂
          rw [map_add, map_mul, map_mul, mul_add, hσ_comm a₁, ← mul_assoc, ← mul_assoc,
            hsgn_comm (σ₁ (σ₀ a₁)), mul_assoc, mul_assoc]
        map_zero' := by
          refine congrArg₂ CdfSuperDual.mk (map_zero σ₀) ?_
          change sgn * σ₀ 0 = 0; simp
        map_add' := fun z₁ z₂ => by
          rcases z₁ with ⟨a₁, b₁⟩; rcases z₂ with ⟨a₂, b₂⟩
          refine congrArg₂ CdfSuperDual.mk (map_add σ₀ a₁ a₂) ?_
          change sgn * σ₀ (b₁ + b₂) = sgn * σ₀ b₁ + sgn * σ₀ b₂
          rw [map_add, mul_add] }
    let ιSD : A →+* CdfSuperDual A :=
      { toFun := fun a => ⟨a, 0⟩
        map_one' := rfl
        map_mul' := fun a₁ a₂ => by
          refine congrArg₂ CdfSuperDual.mk rfl ?_
          change (0 : A) = σ₁ a₁ * 0 + 0 * a₂; simp
        map_zero' := rfl
        map_add' := fun a₁ a₂ => by
          refine congrArg₂ CdfSuperDual.mk rfl ?_
          change (0 : A) = 0 + 0; simp }
    let x' : (ℕ ×ₗ I) → CdfSuperDual A := fun j =>
      ⟨t (fstI j) (sndI j), if fstI j = l₀ then (if sndI j = i₁ then 1 else 0) else 0⟩
    have hx'_comm : ∀ j₁ j₂, x' j₁ * x' j₂ =
        if oddI' j₁ = true ∧ oddI' j₂ = true then -(x' j₂ * x' j₁) else x' j₂ * x' j₁ := by
      intro j₁ j₂
      dsimp only [x']
      have hc : t (fstI j₁) (sndI j₁) * t (fstI j₂) (sndI j₂) =
          if oddI' j₁ = true ∧ oddI' j₂ = true then
            -(t (fstI j₂) (sndI j₂) * t (fstI j₁) (sndI j₁))
          else t (fstI j₂) (sndI j₂) * t (fstI j₁) (sndI j₁) :=
        ht_comm (fstI j₁) (fstI j₂) (sndI j₁) (sndI j₂)
      have h1 : ∀ j, (if fstI j = l₀ then (if sndI j = i₁ then (1 : A) else 0) else 0) =
          if j = toLex (l₀, i₁) then 1 else 0 := fun j => by
        by_cases h : j = toLex (l₀, i₁)
        · subst h; simp [fstI, sndI]
        · have hne : ¬ (fstI j = l₀ ∧ sndI j = i₁) := by
            rintro ⟨h1, h2⟩; exact h (Equiv.injective ofLex (Prod.ext h1 h2))
          rw [ite_eq_right h]
          split_ifs with h1' h2'
          · exact (hne ⟨h1', h2'⟩).elim
          · rfl
          · rfl
      simp_rw [h1]
      have hσ1_t : ∀ j, σ₁ (t (fstI j) (sndI j)) =
          (-1 : A) ^ (p₁.val * (degI (sndI j) : ZMod 2).val) * t (fstI j) (sndI j) := fun j => by
        obtain ⟨w, hw⟩ := ht_hom (fstI j) (sndI j)
        exact hparityAut_pow p₁ _ w _ hw
      by_cases hj1 : j₁ = toLex (l₀, i₁) <;> by_cases hj2 : j₂ = toLex (l₀, i₁)
      · subst hj1; subst hj2
        simp only [↓reduceIte]
        by_cases ho : oddI' (toLex (l₀, i₁)) = true
        · simp only [ho, and_self, ↓reduceIte]
          have hd1 : p₁ = 1 := (hzmod_iff (degI i₁)).mpr ho
          have hσt : σ₁ (t l₀ i₁) = -t l₀ i₁ := by
            have h := hσ1_t (toLex (l₀, i₁))
            change σ₁ (t l₀ i₁) = (-1 : A) ^ (p₁.val * p₁.val) * t l₀ i₁ at h
            rw [hd1, ZMod.val_one] at h; simpa using h
          refine congrArg₂ CdfSuperDual.mk ?_ ?_
          · change t l₀ i₁ * t l₀ i₁ = -(t l₀ i₁ * t l₀ i₁)
            rw [ht_sq l₀ i₁ ho, neg_zero]
          · change σ₁ (t l₀ i₁) * 1 + 1 * t l₀ i₁ = -(σ₁ (t l₀ i₁) * 1 + 1 * t l₀ i₁)
            rw [hσt, mul_one, one_mul, neg_add_cancel, neg_zero]
        · simp [ho]
      · subst hj1
        simp only [↓reduceIte, hj2]
        have hσ2 := hσ1_t j₂
        by_cases ho1 : oddI' (toLex (l₀, i₁)) = true <;> by_cases ho2 : oddI' j₂ = true
        · simp only [ho1, ho2, and_self, ↓reduceIte] at hc ⊢
          have hd1 : p₁ = 1 := (hzmod_iff _).mpr ho1
          have hd2 : (degI (sndI j₂) : ZMod 2) = 1 := (hzmod_iff _).mpr ho2
          rw [hd1, hd2] at hσ2
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t l₀ i₁) * 0 + 1 * t (fstI j₂) (sndI j₂) = -(σ₁ (t (fstI j₂) (sndI j₂)) * 1 + 0 * t l₀ i₁)
          simp [hσ2, ZMod.val_one]
        · simp [ho1, ho2] at hc ⊢
          have hd2 : (degI (sndI j₂) : ZMod 2) = 0 :=
            hzmod2_eq_zero _ fun h => ho2 ((hzmod_iff _).mp h)
          rw [hd2] at hσ2
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t l₀ i₁) * 0 + 1 * t (fstI j₂) (sndI j₂) = σ₁ (t (fstI j₂) (sndI j₂)) * 1 + 0 * t l₀ i₁
          simp [hσ2, ZMod.val_zero]
        · simp [ho1, ho2] at hc ⊢
          have hd1 : p₁ = 0 := hzmod2_eq_zero _ fun h => ho1 ((hzmod_iff _).mp h)
          rw [hd1] at hσ2
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t l₀ i₁) * 0 + 1 * t (fstI j₂) (sndI j₂) = σ₁ (t (fstI j₂) (sndI j₂)) * 1 + 0 * t l₀ i₁
          simp [hσ2, ZMod.val_zero]
        · simp [ho1, ho2] at hc ⊢
          have hd1 : p₁ = 0 := hzmod2_eq_zero _ fun h => ho1 ((hzmod_iff _).mp h)
          rw [hd1] at hσ2
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t l₀ i₁) * 0 + 1 * t (fstI j₂) (sndI j₂) = σ₁ (t (fstI j₂) (sndI j₂)) * 1 + 0 * t l₀ i₁
          simp [hσ2, ZMod.val_zero]
      · subst hj2
        simp only [↓reduceIte, hj1]
        have hσ1 := hσ1_t j₁
        by_cases ho1 : oddI' j₁ = true <;> by_cases ho2 : oddI' (toLex (l₀, i₁)) = true
        · simp only [ho1, ho2, and_self, ↓reduceIte] at hc ⊢
          have hd1 : (degI (sndI j₁) : ZMod 2) = 1 := (hzmod_iff _).mpr ho1
          have hd2 : p₁ = 1 := (hzmod_iff _).mpr ho2
          rw [hd1, hd2] at hσ1
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t (fstI j₁) (sndI j₁)) * 1 + 0 * t l₀ i₁ = -(σ₁ (t l₀ i₁) * 0 + 1 * t (fstI j₁) (sndI j₁))
          simp [hσ1, ZMod.val_one]
        · simp [ho1, ho2] at hc ⊢
          have hd2 : p₁ = 0 := hzmod2_eq_zero _ fun h => ho2 ((hzmod_iff _).mp h)
          rw [hd2] at hσ1
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t (fstI j₁) (sndI j₁)) * 1 + 0 * t l₀ i₁ = σ₁ (t l₀ i₁) * 0 + 1 * t (fstI j₁) (sndI j₁)
          simp [hσ1, ZMod.val_zero]
        · simp [ho1, ho2] at hc ⊢
          have hd1 : (degI (sndI j₁) : ZMod 2) = 0 :=
            hzmod2_eq_zero _ fun h => ho1 ((hzmod_iff _).mp h)
          rw [hd1] at hσ1
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t (fstI j₁) (sndI j₁)) * 1 + 0 * t l₀ i₁ = σ₁ (t l₀ i₁) * 0 + 1 * t (fstI j₁) (sndI j₁)
          simp [hσ1, ZMod.val_zero]
        · simp [ho1, ho2] at hc ⊢
          have hd2 : p₁ = 0 := hzmod2_eq_zero _ fun h => ho2 ((hzmod_iff _).mp h)
          rw [hd2] at hσ1
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t (fstI j₁) (sndI j₁)) * 1 + 0 * t l₀ i₁ = σ₁ (t l₀ i₁) * 0 + 1 * t (fstI j₁) (sndI j₁)
          simp [hσ1, ZMod.val_zero]
      · simp only [hj1, hj2, ↓reduceIte]
        by_cases ho : oddI' j₁ = true ∧ oddI' j₂ = true
        · simp only [ho] at hc ⊢
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t (fstI j₁) (sndI j₁)) * 0 + 0 * t (fstI j₂) (sndI j₂) =
            -(σ₁ (t (fstI j₂) (sndI j₂)) * 0 + 0 * t (fstI j₁) (sndI j₁))
          simp
        · simp only [ho] at hc ⊢
          refine congrArg₂ CdfSuperDual.mk hc ?_
          change σ₁ (t (fstI j₁) (sndI j₁)) * 0 + 0 * t (fstI j₂) (sndI j₂) =
            σ₁ (t (fstI j₂) (sndI j₂)) * 0 + 0 * t (fstI j₁) (sndI j₁)
          simp
    have hx'_sq : ∀ j, oddI' j = true → x' j * x' j = 0 := by
      intro j hj
      dsimp only [x']
      by_cases h1 : fstI j = l₀ ∧ sndI j = i₁
      · have hd1 : p₁ = 1 := (hzmod_iff (degI i₁)).mpr (h1.2 ▸ hj)
        obtain ⟨w, hw⟩ := ht_hom (fstI j) (sndI j)
        have hσj : σ₁ (t (fstI j) (sndI j)) = -t (fstI j) (sndI j) := by
          have h := hparityAut_pow p₁ (degI (sndI j) : ZMod 2) w _ hw
          rw [h1.2] at h ⊢
          dsimp only [σ₁]
          rw [show (degI i₁ : ZMod 2) = p₁ from rfl] at h
          rw [hd1] at h ⊢
          rw [ZMod.val_one] at h
          simpa using h
        have hite : (if fstI j = l₀ then (if sndI j = i₁ then (1 : A) else 0) else 0) = 1 := by
          rw [ite_eq_left h1.1, ite_eq_left h1.2]
        rw [hite]
        refine congrArg₂ CdfSuperDual.mk (ht_sq _ _ hj) ?_
        change σ₁ (t (fstI j) (sndI j)) * 1 + 1 * t (fstI j) (sndI j) = 0
        rw [hσj, mul_one, one_mul, neg_add_cancel]
      · have h0 : (if fstI j = l₀ then (if sndI j = i₁ then (1 : A) else 0) else 0) = 0 := by
          split_ifs with hk hi
          · exact (h1 ⟨hk, hi⟩).elim
          · rfl
          · rfl
        rw [h0]
        refine congrArg₂ CdfSuperDual.mk (ht_sq _ _ hj) ?_
        change σ₁ _ * 0 + 0 * _ = 0; simp
    have hcentSD : ∀ (c : ℂ) (b : CdfSuperDual A), ιSD (algebraMap ℂ A c) * b = b * ιSD (algebraMap ℂ A c) := by
      intro c b
      rcases b with ⟨b1, b2⟩
      refine congrArg₂ CdfSuperDual.mk (hscal_comm c b1) ?_
      change σ₁ (algebraMap ℂ A c) * b2 + 0 * b1 = σ₁ b1 * 0 + b2 * algebraMap ℂ A c
      rw [hparityAut_even p₁ 0 _ (hscal c), zero_mul, add_zero, mul_zero, zero_add, hscal_comm c b2]
    have hσ0_x' : ∀ j, σ₀SD (x' j) =
        (-1 : CdfSuperDual A) ^ (p₀.val * (degI (sndI j) : ZMod 2).val) * x' j := by
      intro j
      obtain ⟨w, hw⟩ := ht_hom (fstI j) (sndI j)
      have hfst := hparityAut_pow p₀ _ w _ hw
      have hnegSD : ∀ n : ℕ, ((-1 : CdfSuperDual A) ^ n) = ⟨(-1 : A) ^ n, 0⟩ := by
        intro n
        have : ((-1 : CdfSuperDual A) ^ n) = ιSD ((-1 : A) ^ n) := by simp [map_pow, map_neg, map_one]
        exact this
      rw [hnegSD]
      refine congrArg₂ CdfSuperDual.mk hfst ?_
      change sgn * σ₀ (if fstI j = l₀ then (if sndI j = i₁ then 1 else 0) else 0) =
        σ₁ ((-1 : A) ^ (p₀.val * (degI (sndI j) : ZMod 2).val)) *
          (if fstI j = l₀ then (if sndI j = i₁ then 1 else 0) else 0) +
        0 * t (fstI j) (sndI j)
      rw [zero_mul, add_zero, map_pow, map_neg, map_one]
      by_cases h1 : fstI j = l₀ <;> by_cases h2 : sndI j = i₁
      · simp only [h1, h2, ↓reduceIte, map_one, mul_one, sgn, p₁]
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
    have hfib1 := h1_gen σ₀SD ιSD x' hx'_comm hx'_sq hcentSD k₀ i₀
      (fun m => by refine congrArg₂ CdfSuperDual.mk (hfI_even_aut p₀ m) ?_; change sgn * σ₀ 0 = 0; simp)
      (fun mQ => by refine congrArg₂ CdfSuperDual.mk (hfQ_even_aut p₀ mQ) ?_; change sgn * σ₀ 0 = 0; simp)
      hσ0_x'
      (fun c => by refine congrArg₂ CdfSuperDual.mk (hparityAut_even p₀ 0 _ (hscal c)) ?_; change sgn * σ₀ 0 = 0; simp)
      (p + Finsupp.single l₀ 1)
    dsimp only at hfib1
    -- Identify `y'` and combine the `∑ q₀` into a single `gQ`
    have hy'_eq : ∀ j : ℕ ×ₗ Q,
        (∑ i : I, ιSD (algebraMap ℂ A (C i (sndQ j))) * x' (toLex (fstQ j, i))) =
        ⟨u (fstQ j) (sndQ j), if fstQ j = l₀ then algebraMap ℂ A (C i₁ (sndQ j)) else 0⟩ := by
      intro j
      have hsum_mk : ∀ (s : Finset I) (F : I → CdfSuperDual A),
          ∑ i ∈ s, F i = ⟨∑ i ∈ s, (F i).fst, ∑ i ∈ s, (F i).snd⟩ := by
        intro s F
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, ih]; rfl
      rw [hsum_mk]
      refine congrArg₂ CdfSuperDual.mk rfl ?_
      have hterm : ∀ i : I,
          (ιSD (algebraMap ℂ A (C i (sndQ j))) * x' (toLex (fstQ j, i))).snd =
            if fstQ j = l₀ then (if i = i₁ then algebraMap ℂ A (C i₁ (sndQ j)) else 0) else 0 := by
        intro i
        change σ₁ (algebraMap ℂ A (C i (sndQ j))) *
            (if fstI (toLex (fstQ j, i)) = l₀ then (if sndI (toLex (fstQ j, i)) = i₁ then 1 else 0) else 0) +
            0 * t (fstQ j) i = _
        rw [hparityAut_even p₁ 0 _ (hscal _), zero_mul, add_zero]
        have hf : fstI (toLex (fstQ j, i)) = fstQ j := rfl
        have hs : sndI (toLex (fstQ j, i)) = i := rfl
        rw [hf, hs]
        by_cases hk : fstQ j = l₀
        · simp only [hk, ↓reduceIte]
          by_cases hi : i = i₁
          · subst hi; simp
          · simp [hi]
        · simp [hk]
      simp_rw [hterm]
      by_cases hk : fstQ j = l₀
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single i₁]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact (h (Finset.mem_univ i₁)).elim
      · simp [hk]
    simp_rw [hy'_eq] at hfib1
    let gQ : ((ℕ ×ₗ Q) →₀ ℕ) → A := fun mQ =>
      ∑ q₀ : Q, algebraMap ℂ A (C i₀ q₀) * DQ (toLex (k₀, q₀)) fQ mQ
    have hrhs_rew :
        ∑ q₀ : Q, ιSD (algebraMap ℂ A (C i₀ q₀)) *
          ∑ mQ ∈ cdfPowerFiber Q (p + Finsupp.single l₀ 1),
            ιSD (DQ (toLex (k₀, q₀)) fQ mQ) *
              ((mQ.support.sort (· ≤ ·)).map fun j =>
                (⟨u (fstQ j) (sndQ j), if fstQ j = l₀ then algebraMap ℂ A (C i₁ (sndQ j)) else 0⟩ : CdfSuperDual A) ^ mQ j).prod =
        ∑ mQ ∈ cdfPowerFiber Q (p + Finsupp.single l₀ 1),
          (⟨gQ mQ, 0⟩ : CdfSuperDual A) *
            ((mQ.support.sort (· ≤ ·)).map fun j =>
              (⟨u (fstQ j) (sndQ j), if fstQ j = l₀ then algebraMap ℂ A (C i₁ (sndQ j)) else 0⟩ : CdfSuperDual A) ^ mQ j).prod := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mQ _ => ?_
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      have h1 : ∀ q₀ : Q, ιSD (algebraMap ℂ A (C i₀ q₀)) * ιSD (DQ (toLex (k₀, q₀)) fQ mQ) =
          ιSD (algebraMap ℂ A (C i₀ q₀) * DQ (toLex (k₀, q₀)) fQ mQ) := fun q₀ =>
        (map_mul ιSD _ _).symm
      simp_rw [h1]
      rw [← map_sum ιSD]
      rfl
    rw [hrhs_rew] at hfib1
    have hsnd := congrArg CdfSuperDual.snd hfib1
    -- Check `σ₁` fixes `DI (k₀, i₀) fI` and `gQ`, and both vanish on invalid monomials
    have hDI_even : ∀ m, σ₁ (DI (toLex (k₀, i₀)) fI m) = DI (toLex (k₀, i₀)) fI m := by
      intro m; dsimp only [DI]; split_ifs
      · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, hfI_even_aut p₁]
      · exact map_zero σ₁
    have hDQ_even : ∀ q₀ mQ, σ₁ (DQ (toLex (k₀, q₀)) fQ mQ) = DQ (toLex (k₀, q₀)) fQ mQ := by
      intro q₀ mQ; dsimp only [DQ]; split_ifs
      · rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, hfQ_even_aut p₁]
      · exact map_zero σ₁
    have hgQ_even : ∀ mQ, σ₁ (gQ mQ) = gQ mQ := by
      intro mQ; dsimp only [gQ]; rw [map_sum]
      refine Finset.sum_congr rfl fun q₀ _ => ?_
      rw [map_mul, hparityAut_even p₁ 0 _ (hscal _), hDQ_even]
    have hDI_inv : ∀ m, ¬ validI m → DI (toLex (k₀, i₀)) fI m = 0 := by
      intro m hm; dsimp only [DI]
      refine ite_eq_right_iff.mpr (fun hv => (hm fun j hj => ?_).elim)
      have := hv j hj
      rw [Finsupp.add_apply] at this; omega
    have hgQ_inv : ∀ mQ, ¬ validQ mQ → gQ mQ = 0 := by
      intro mQ hmQ; dsimp only [gQ]
      refine Finset.sum_eq_zero fun q₀ _ => ?_
      have h0 : DQ (toLex (k₀, q₀)) fQ mQ = 0 := by
        dsimp only [DQ]
        refine ite_eq_right_iff.mpr (fun hv => (hmQ fun j hj => ?_).elim)
        have := hv j hj
        rw [Finsupp.add_apply] at this; omega
      rw [h0, mul_zero]
    have hL := cdf_superDual_diff_one_side σ₁ degI p₁ l₀ (DI (toLex (k₀, i₀)) fI) (fun j => t (fstI j) (sndI j))
      (fun i => if i = i₁ then 1 else 0) hDI_even hDI_inv
      (fun j => by obtain ⟨w, hw⟩ := ht_hom (fstI j) (sndI j); exact hparityAut_pow p₁ _ w _ hw)
      (fun a b => by split_ifs <;> simp)
      (fun a ha => if h : a = i₁ then h ▸ rfl else (ha (ite_eq_right h)).elim) p
    have hR := cdf_superDual_diff_one_side σ₁ degQ p₁ l₀ gQ (fun j => u (fstQ j) (sndQ j))
      (fun q => algebraMap ℂ A (C i₁ q)) hgQ_even hgQ_inv
      (fun j => hu_hom (fstQ j) (sndQ j) p₁)
      (fun q b => hscal_comm (C i₁ q) b)
      (fun q hq => by
        have hCne : C i₁ q ≠ 0 := fun h0 => hq (by rw [h0, map_zero])
        rw [hCdeg i₁ q hCne]) p
    dsimp only at hL hR
    dsimp only [fstI, sndI, fstQ, sndQ] at hL hR
    have hιSD : ∀ a, ιSD a = ⟨a, 0⟩ := fun _ => rfl
    simp_rw [hιSD] at hsnd
    dsimp only [x', fstI, sndI, fstQ, sndQ] at hsnd
    rw [hL, hR] at hsnd
    have hL_simp : ∑ a : I, (if a = i₁ then (1 : A) else 0) *
        ∑ m' ∈ cdfPowerFiber I p,
          (if validI (m' + Finsupp.single (toLex (l₀, a)) 1) then
            (-1 : A) ^ ((degI (sndI (toLex (l₀, a))) : ZMod 2).val *
              m'.sum fun l e => if l < toLex (l₀, a) then (degI (sndI l) : ZMod 2).val * e else 0) *
            (m' (toLex (l₀, a)) + 1 : ℕ) * DI (toLex (k₀, i₀)) fI (m' + Finsupp.single (toLex (l₀, a)) 1)
          else 0) * ((m'.support.sort (· ≤ ·)).map fun j => t (fstI j) (sndI j) ^ m' j).prod =
        ∑ m' ∈ cdfPowerFiber I p, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) m' := by
      rw [Finset.sum_eq_single i₁]
      · simp only [↓reduceIte, one_mul]; rfl
      · intro a _ ha; simp [ha]
      · intro h; exact (h (Finset.mem_univ i₁)).elim
    have hR_simp : ∑ q₁ : Q, algebraMap ℂ A (C i₁ q₁) *
        ∑ mQ ∈ cdfPowerFiber Q p,
          (if validQ (mQ + Finsupp.single (toLex (l₀, q₁)) 1) then
            (-1 : A) ^ ((degQ (sndQ (toLex (l₀, q₁))) : ZMod 2).val *
              mQ.sum fun l e => if l < toLex (l₀, q₁) then (degQ (sndQ l) : ZMod 2).val * e else 0) *
            (mQ (toLex (l₀, q₁)) + 1 : ℕ) * gQ (mQ + Finsupp.single (toLex (l₀, q₁)) 1)
          else 0) * ((mQ.support.sort (· ≤ ·)).map fun j => u (fstQ j) (sndQ j) ^ mQ j).prod =
        ∑ q₁ : Q, ∑ q₀ : Q, algebraMap ℂ A (C i₁ q₁ * C i₀ q₀) *
          ∑ mQ ∈ cdfPowerFiber Q p, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) mQ := by
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      have hDQ_gQ : ∀ mQ,
          (if validQ (mQ + Finsupp.single (toLex (l₀, q₁)) 1) then
            (-1 : A) ^ ((degQ (sndQ (toLex (l₀, q₁))) : ZMod 2).val *
              mQ.sum fun l e => if l < toLex (l₀, q₁) then (degQ (sndQ l) : ZMod 2).val * e else 0) *
            (mQ (toLex (l₀, q₁)) + 1 : ℕ) * gQ (mQ + Finsupp.single (toLex (l₀, q₁)) 1)
          else 0) =
          ∑ q₀ : Q, algebraMap ℂ A (C i₀ q₀) * DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ) mQ := by
        intro mQ
        dsimp only [gQ, DQ]
        split_ifs with hv
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₀ _ => ?_
          rw [← mul_assoc, ← mul_assoc, hscal_comm (C i₀ q₀), mul_assoc, mul_assoc]
        · simp
      simp_rw [hDQ_gQ, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₀ _ => ?_
      rw [map_mul, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun mQ _ => ?_
      dsimp only [termQ]
      rw [mul_assoc]
    rw [← hL_simp, ← hR_simp]
    exact hsnd
  exact ⟨h0, h1, h2⟩

open scoped Classical in
private theorem cdf_summable_of_finite_outside_ideals.{uA}
    {α : Type} {A : Type uA} [Ring A] [SupercommutativeRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [T2Space A]
    (hadm_basis : letI := SupercommutativeRing.graded (A := A)
      ∀ U ∈ nhds (0 : A), ∃ J : Ideal A, J.IsTwoSided ∧
      J.IsHomogeneous (SupercommutativeRing.grading (A := A)) ∧
      IsOpen (J : Set A) ∧ (J : Set A) ⊆ U)
    (hadm_complete : ∀ w, IsComplete (SupercommutativeRing.grading (A := A) w : Set A))
    (W : Finset (ℤ × ZMod 2)) (f : α → A)
    (hf_wt : ∀ x, f x ∈ ⨆ w ∈ W, SupercommutativeRing.grading (A := A) w)
    (hf_fin : letI := SupercommutativeRing.graded (A := A)
      ∀ J : Ideal A, J.IsTwoSided →
      J.IsHomogeneous (SupercommutativeRing.grading (A := A)) →
      IsOpen (J : Set A) → {x : α | f x ∉ J}.Finite) :
    letI := SupercommutativeRing.graded (A := A)
    Summable f ∧
    (∀ J : Ideal A, J.IsTwoSided →
      J.IsHomogeneous (SupercommutativeRing.grading (A := A)) →
      IsOpen (J : Set A) →
      ∀ s : Finset α, {x : α | f x ∉ J} ⊆ (s : Set α) →
        (∑' x, f x) - ∑ x ∈ s, f x ∈ J) ∧
    (∀ w : ℤ × ZMod 2, (∀ x, f x ∈ SupercommutativeRing.grading (A := A) w) →
      (∑' x, f x) ∈ SupercommutativeRing.grading (A := A) w) := by
  let grading := SupercommutativeRing.grading (A := A)
  let _ : GradedRing grading := SupercommutativeRing.graded (A := A)
  have hJ_closed : ∀ (J : Ideal A), IsOpen (J : Set A) → IsClosed (J : Set A) := by
    intro J hJo
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hopen : IsOpen ((x + ·) '' (J : Set A)) := (Homeomorph.addLeft x).isOpenMap _ hJo
    have hxmem : x ∈ (x + ·) '' (J : Set A) := ⟨0, J.zero_mem, add_zero x⟩
    refine Filter.mem_of_superset (hopen.mem_nhds hxmem) ?_
    rintro _ ⟨y, hy, rfl⟩ hxy
    exact hx (by simpa using J.sub_mem hxy hy)
  have hsingle : ∀ (w : ℤ × ZMod 2) (g : α → A),
      (∀ x, g x ∈ grading w) →
      (∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        {x : α | g x ∉ J}.Finite) →
      ∃ L ∈ grading w, HasSum g L := by
    intro w g hg_wt hg_fin
    let S : Finset α → A := fun s => ∑ x ∈ s, g x
    have hCauchy : Cauchy (Filter.map S Filter.atTop) := by
      rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
      refine ⟨inferInstance, ?_⟩
      rw [Filter.tendsto_def]
      intro U hU
      obtain ⟨J, hJtwo, hJhom, hJopen, hJsub⟩ := hadm_basis U hU
      have hfin := hg_fin J hJtwo hJhom hJopen
      let K : Finset α := hfin.toFinset
      have hIci : Set.Ici K ∈ (Filter.atTop : Filter (Finset α)) := Filter.Ici_mem_atTop K
      refine Filter.mem_of_superset (Filter.prod_mem_prod hIci hIci) ?_
      rintro ⟨s₁, s₂⟩ ⟨hs₁, hs₂⟩
      change S s₁ - S s₂ ∈ U
      apply hJsub
      have h1 : S s₁ = ∑ x ∈ K, g x + ∑ x ∈ s₁ \ K, g x := by
        dsimp only [S]
        rw [← Finset.sum_sdiff hs₁, add_comm]
      have h2 : S s₂ = ∑ x ∈ K, g x + ∑ x ∈ s₂ \ K, g x := by
        dsimp only [S]
        rw [← Finset.sum_sdiff hs₂, add_comm]
      rw [h1, h2, add_sub_add_left_eq_sub]
      refine J.sub_mem (J.sum_mem fun x hx => ?_) (J.sum_mem fun x hx => ?_)
      · by_contra hnot
        exact (Finset.mem_sdiff.mp hx).2 (hfin.mem_toFinset.mpr hnot)
      · by_contra hnot
        exact (Finset.mem_sdiff.mp hx).2 (hfin.mem_toFinset.mpr hnot)
    have hle : Filter.map S Filter.atTop ≤ Filter.principal (grading w : Set A) :=
      Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall fun s =>
        sum_mem fun x _ => hg_wt x))
    obtain ⟨L, hLw, hL⟩ := hadm_complete w _ hCauchy hle
    exact ⟨L, hLw, hL⟩
  have hdecomp_sum : ∀ y ∈ ⨆ w ∈ W, grading w,
      ∑ w ∈ W, (DirectSum.decompose grading y w : A) = y := by
    intro y hy
    let M : AddSubgroup A :=
      { carrier := {z | ∑ w ∈ W, (DirectSum.decompose grading z w : A) = z}
        add_mem' := fun {a b} ha hb => by
          change ∑ w ∈ W, (DirectSum.decompose grading (a + b) w : A) = a + b
          have hlin : ∀ w, (DirectSum.decompose grading (a + b) w : A) =
              (DirectSum.decompose grading a w : A) + (DirectSum.decompose grading b w : A) := fun w => by
            rw [← DirectSum.decomposeAddEquiv_apply, map_add]; rfl
          simp_rw [hlin, Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) ha hb
        zero_mem' := by
          change ∑ w ∈ W, (DirectSum.decompose grading 0 w : A) = 0
          simp
        neg_mem' := fun {a} ha => by
          change ∑ w ∈ W, (DirectSum.decompose grading (-a) w : A) = -a
          have hneg : ∀ w, (DirectSum.decompose grading (-a) w : A) =
              -(DirectSum.decompose grading a w : A) := fun w => by
            rw [← DirectSum.decomposeAddEquiv_apply, map_neg]; rfl
          simp_rw [hneg, Finset.sum_neg_distrib]
          exact congrArg (-·) ha }
    have hle : (⨆ w ∈ W, grading w) ≤ M := by
      refine iSup₂_le fun w hw z hz => ?_
      change ∑ w' ∈ W, (DirectSum.decompose grading z w' : A) = z
      rw [Finset.sum_eq_single w]
      · rw [DirectSum.decompose_of_mem_same grading hz]
      · intro w' _ hne
        rw [DirectSum.decompose_of_mem_ne grading hz (Ne.symm hne)]
      · intro h; exact (h hw).elim
    exact hle hy
  have hsum_w : ∀ w ∈ W, Summable (fun x => (DirectSum.decompose grading (f x) w : A)) := by
    intro w _
    obtain ⟨L, _, hL⟩ := hsingle w (fun x => (DirectSum.decompose grading (f x) w : A))
      (fun x => SetLike.coe_mem _) fun J hJtwo hJhom hJopen => by
        refine (hf_fin J hJtwo hJhom hJopen).subset fun x hx => ?_
        intro hfx
        exact hx ((hJhom.mem_iff.mp hfx) w)
    exact hL.summable
  have hsum : Summable f := by
    have hfeq : f = fun x => ∑ w ∈ W, (DirectSum.decompose grading (f x) w : A) :=
      funext fun x => (hdecomp_sum (f x) (hf_wt x)).symm
    rw [hfeq]
    exact summable_sum fun w hw => hsum_w w hw
  have htail : ∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
      ∀ s : Finset α, {x : α | f x ∉ J} ⊆ (s : Set α) →
        (∑' x, f x) - ∑ x ∈ s, f x ∈ J := by
    intro J _ _ hJopen s hs
    have htend : Filter.Tendsto (fun t : Finset α => (∑ x ∈ t, f x) - ∑ x ∈ s, f x)
        Filter.atTop (nhds ((∑' x, f x) - ∑ x ∈ s, f x)) :=
      Filter.Tendsto.sub hsum.hasSum tendsto_const_nhds
    have hev : ∀ᶠ t : Finset α in Filter.atTop, (∑ x ∈ t, f x) - ∑ x ∈ s, f x ∈ (J : Set A) := by
      rw [Filter.eventually_atTop]
      refine ⟨s, fun t hst => ?_⟩
      have hdiff : (∑ x ∈ t, f x) - ∑ x ∈ s, f x = ∑ x ∈ t \ s, f x :=
        sub_eq_of_eq_add (by rw [Finset.sum_sdiff hst])
      rw [hdiff]
      refine J.sum_mem fun x hx => ?_
      by_contra hnot
      exact (Finset.mem_sdiff.mp hx).2 (hs hnot)
    exact (hJ_closed J hJopen).mem_of_tendsto htend hev
  have hmem_single : ∀ w : ℤ × ZMod 2, (∀ x, f x ∈ grading w) → (∑' x, f x) ∈ grading w := by
    intro w hfw
    obtain ⟨L, hLw, hL⟩ := hsingle w f hfw hf_fin
    rw [hL.tsum_eq]
    exact hLw
  exact ⟨hsum, htail, hmem_single⟩

open scoped Classical in
private theorem cdf_transfer_ordinaryRulingAtCoefficients.{uA}
    {I Q : Type} [Fintype I] [LinearOrder I] [Fintype Q] [LinearOrder Q]
    {A : Type uA} [Ring A] [Algebra ℂ A] [SupercommutativeRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [T2Space A]
    (oneI : I) (oneQ : Q) (degI : I → ℕ) (degQ : Q → ℕ) (dim : ℕ)
    (C : I → Q → ℂ) (Cinv : Q → I → ℂ)
    (hC_left : ∀ i₁ i₂, (∑ q, C i₁ q * Cinv q i₂) = if i₁ = i₂ then 1 else 0)
    (hC_right : ∀ q₁ q₂, (∑ i, Cinv q₁ i * C i q₂) = if q₁ = q₂ then 1 else 0)
    (hC_deg : ∀ i q, C i q ≠ 0 → degQ q = degI i)
    (hCinv_deg : ∀ q i, Cinv q i ≠ 0 → degI i = degQ q)
    (hC_one : ∀ q, C oneI q = if q = oneQ then 1 else 0)
    (hCinv_one : ∀ i, Cinv oneQ i = if i = oneI then 1 else 0)
    (dualI : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (dualQ : (Q → ℂ) ≃ₗ[ℂ] (Q → ℂ))
    (hdual_Q_from_I : ∀ s qa,
      ∑ c : I, ∑ a : I, C c s * dualI (Pi.single a 1) c * C a qa = dualQ (Pi.single qa 1) s)
    (hdual_I_from_Q : ∀ c a,
      dualI (Pi.single a 1) c = ∑ s : Q, ∑ qa : Q, Cinv s c * dualQ (Pi.single qa 1) s * Cinv qa a)
    (fI : ((ℕ ×ₗ I) →₀ ℕ) → A) (fQ : ((ℕ ×ₗ Q) →₀ ℕ) → A)
    (hfI_eq : ∀ m, fI m = ∑ mQ ∈ cdfPowerFiber Q (m.mapDomain fun j : ℕ ×ₗ I => (ofLex j).1),
      algebraMap ℂ A (cdfTransCoeff C (fun a => decide (degI a % 2 = 1))
        (fun q => decide (degQ q % 2 = 1)) m mQ) * fQ mQ)
    (hadm_basis : letI := SupercommutativeRing.graded (A := A)
      ∀ U ∈ nhds (0 : A), ∃ J : Ideal A, J.IsTwoSided ∧
      J.IsHomogeneous (SupercommutativeRing.grading (A := A)) ∧
      IsOpen (J : Set A) ∧ (J : Set A) ⊆ U)
    (hadm_complete : ∀ w, IsComplete (SupercommutativeRing.grading (A := A) w : Set A))
    (hadm_scal : ∀ c : ℂ, algebraMap ℂ A c ∈ SupercommutativeRing.grading (A := A) (0, 0))
    (hadm_oddSq : ∀ w x, x ∈ SupercommutativeRing.grading (A := A) (w, 1) → x * x = 0)
    (hRulingQ : OrdinaryRulingAtCoefficients oneQ degQ dim dualQ fQ) :
    OrdinaryRulingAtCoefficients oneI degI dim dualI fI := by
  -- Unpack `OrdinaryRulingAtCoefficients` for both `Q` and `I`
  rw [ordinaryRulingAtCoefficients_iff] at hRulingQ ⊢
  dsimp only at hRulingQ ⊢
  rcases hRulingQ with ⟨hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7, hQ8, hQ9, hQ10, hQ11⟩
  let grading := SupercommutativeRing.grading (A := A)
  let _ : GradedRing grading := SupercommutativeRing.graded (A := A)
  let fstI : ℕ ×ₗ I → ℕ := fun j => (ofLex j).1
  let sndI : ℕ ×ₗ I → I := fun j => (ofLex j).2
  let fstQ : ℕ ×ₗ Q → ℕ := fun j => (ofLex j).1
  let sndQ : ℕ ×ₗ Q → Q := fun j => (ofLex j).2
  let oddI : I → Bool := fun a => decide (degI a % 2 = 1)
  let oddQ : Q → Bool := fun q => decide (degQ q % 2 = 1)
  let oddI' : ℕ ×ₗ I → Bool := fun j => oddI (sndI j)
  let oddQ' : ℕ ×ₗ Q → Bool := fun j => oddQ (sndQ j)
  let Mmat : (ℕ ×ₗ I) → (ℕ ×ₗ Q) → ℂ :=
    fun j₁ j₂ => if fstI j₁ = fstQ j₂ then C (sndI j₁) (sndQ j₂) else 0
  have hzmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hzmod_iff : ∀ n : ℕ, ((n : ZMod 2) = 1) ↔ (decide (n % 2 = 1) = true) := by
    intro n
    rw [decide_eq_true_iff]
    constructor
    · intro h
      have hne : (n : ZMod 2) ≠ 0 := by rw [h]; decide
      have hndvd : ¬ 2 ∣ n := fun hd => hne ((ZMod.natCast_eq_zero_iff n 2).mpr hd)
      omega
    · intro h
      have hndvd : ¬ 2 ∣ n := by omega
      have hne : (n : ZMod 2) ≠ 0 := fun hz => hndvd ((ZMod.natCast_eq_zero_iff n 2).mp hz)
      exact (hzmod2_cases (n : ZMod 2)).resolve_left hne
  -- Basic topological helpers: equality from open homogeneous two-sided ideals, nilpotence closure
  have heq_of_sub_mem : ∀ x y : A,
      (∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) → x - y ∈ J) →
      x = y := by
    intro x y h
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨U, V, hUo, hVo, hxU, h0V, hdisj⟩ := t2_separation hsub
    obtain ⟨J, hJtwo, hJhom, hJopen, hJsub⟩ := hadm_basis V (hVo.mem_nhds h0V)
    exact Set.disjoint_left.mp hdisj hxU (hJsub (h J hJtwo hJhom hJopen))
  have htn_mul_comm : ∀ {c a : A}, Commute c a → IsTopologicallyNilpotent a →
      IsTopologicallyNilpotent (c * a) := by
    intro c a hcomm ha
    rw [IsTopologicallyNilpotent, Filter.tendsto_def]
    intro U hU
    obtain ⟨J, hJtwo, hJhom, hJopen, hJsub⟩ := hadm_basis U hU
    have hev := ha.eventually_mem (hJopen.mem_nhds J.zero_mem)
    refine Filter.mem_of_superset hev fun n hn => ?_
    change (c * a) ^ n ∈ U
    apply hJsub
    rw [hcomm.mul_pow]
    exact J.mul_mem_left (c ^ n) hn
  have htwo_right : ∀ {J : Ideal A}, J.IsTwoSided → ∀ {x : A} (y : A), x ∈ J → x * y ∈ J :=
    fun {J} hJ {x} y hx => (Ideal.isTwoSided_iff J).mp hJ y hx
  have htn_add_comm : ∀ {a b : A}, Commute a b →
      IsTopologicallyNilpotent a → IsTopologicallyNilpotent b →
      IsTopologicallyNilpotent (a + b) := by
    intro a b hcomm ha hb
    rw [IsTopologicallyNilpotent, Filter.tendsto_def]
    intro U hU
    obtain ⟨J, hJtwo, hJhom, hJopen, hJsub⟩ := hadm_basis U hU
    obtain ⟨na, hna⟩ := ha.exists_pow_mem_of_mem_nhds (hJopen.mem_nhds J.zero_mem)
    obtain ⟨nb, hnb⟩ := hb.exists_pow_mem_of_mem_nhds (hJopen.mem_nhds J.zero_mem)
    change ∀ᶠ n in Filter.atTop, (a + b) ^ n ∈ U
    refine Filter.eventually_atTop.mpr ⟨na + nb, fun n hn => hJsub ?_⟩
    rw [hcomm.add_pow]
    refine J.sum_mem fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hka : na ≤ k
    · have hpow : a ^ k ∈ J := by
        rw [show k = (k - na) + na by omega, pow_add]
        exact J.mul_mem_left _ hna
      exact htwo_right hJtwo _ (htwo_right hJtwo _ hpow)
    · have hkb : nb ≤ n - k := by omega
      have hpow : b ^ (n - k) ∈ J := by
        rw [show n - k = ((n - k) - nb) + nb by omega, pow_add]
        exact J.mul_mem_left _ hnb
      exact htwo_right hJtwo _ (J.mul_mem_left _ hpow)
  have htn_sum_comm : ∀ {γ : Type} (s : Finset γ) (a : γ → A),
      (∀ i ∈ s, IsTopologicallyNilpotent (a i)) →
      (∀ i ∈ s, ∀ j ∈ s, Commute (a i) (a j)) →
      IsTopologicallyNilpotent (∑ i ∈ s, a i) := by
    intro γ s a htn hcomm
    induction s using Finset.cons_induction with
    | empty => simpa using IsTopologicallyNilpotent.zero
    | cons x s hx ih =>
      rw [Finset.sum_cons]
      refine htn_add_comm ?_ (htn x (Finset.mem_cons_self x s))
        (ih (fun i hi => htn i (Finset.mem_cons_of_mem hi))
          (fun i hi j hj => hcomm i (Finset.mem_cons_of_mem hi) j (Finset.mem_cons_of_mem hj)))
      exact Commute.sum_right s _ _ fun j hj =>
        hcomm x (Finset.mem_cons_self x s) j (Finset.mem_cons_of_mem hj)
  -- Transition-coefficient preservation of additive weight/degree/length statistics
  have hTC_stat : ∀ {M : Type} [AddCommMonoid M]
      (gI : ℕ ×ₗ I → M) (gQ : ℕ ×ₗ Q → M)
      (hg : ∀ j₁ j₂, Mmat j₁ j₂ ≠ 0 → gI j₁ = gQ j₂)
      (m : (ℕ ×ₗ I) →₀ ℕ) (mQ : (ℕ ×ₗ Q) →₀ ℕ),
      cdfTransCoeff C oddI oddQ m mQ ≠ 0 →
      m.sum (fun j e => e • gI j) = mQ.sum (fun j e => e • gQ j) := by
    intro M _ gI gQ hg m mQ htc
    have hex : ∃ l ∈ m.toMultiset.toList.permutations.toFinset,
        descendantListProdM Mmat l (mQ.toMultiset.sort (· ≤ ·)) ≠ 0 := by
      simp only [cdfTransCoeff] at htc
      split_ifs at htc with hcond
      · by_contra hall; push Not at hall
        apply htc
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [hall l hl, mul_zero]
      · exact (htc rfl).elim
    obtain ⟨l, hl, hprod⟩ := hex
    have hlist_eq : ∀ (l₁ : List (ℕ ×ₗ I)) (l₂ : List (ℕ ×ₗ Q)),
        descendantListProdM Mmat l₁ l₂ ≠ 0 → (l₁.map gI).sum = (l₂.map gQ).sum := by
      intro l₁; induction l₁ with
      | nil =>
        intro l₂ h; cases l₂ with
        | nil => rfl
        | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
      | cons a as ih =>
        intro l₂ h; cases l₂ with
        | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
        | cons b bs =>
          simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at h
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            hg a b (left_ne_zero_of_mul h), ih bs (right_ne_zero_of_mul h)]
    have hmult_sum : ∀ {α : Type} [DecidableEq α] (g : α → M) (n : α →₀ ℕ),
        (n.toMultiset.map g).sum = n.sum (fun j e => e • g j) := by
      intro α _ g n
      induction n using Finsupp.induction with
      | zero => simp
      | single_add j e n hj he ih =>
        rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih,
          Finsupp.sum_add_index' (h := fun j e => e • g j) (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _),
          Finsupp.sum_single_index (h := fun j e => e • g j) (zero_smul ℕ _), Finsupp.toMultiset_single,
          Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton]
    have h1 : (l.map gI).sum = m.sum (fun j e => e • gI j) := by
      have hp : List.Perm l m.toMultiset.toList := List.mem_permutations.mp (List.mem_toFinset.mp hl)
      rw [(hp.map gI).sum_eq]
      have h2 : (m.toMultiset.toList.map gI).sum = (m.toMultiset.map gI).sum := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
      rw [h2, hmult_sum]
    have h2 : ((mQ.toMultiset.sort (· ≤ ·)).map gQ).sum = mQ.sum (fun j e => e • gQ j) := by
      have h3 : ((mQ.toMultiset.sort (· ≤ ·)).map gQ).sum = (mQ.toMultiset.map gQ).sum := by
        rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
      rw [h3, hmult_sum]
    rw [← h1, ← h2]
    exact hlist_eq l (mQ.toMultiset.sort (· ≤ ·)) hprod
  -- Conjuncts 1-7
  have hc1 : ∀ c : ℂ, algebraMap ℂ A c ∈ grading (0, 0) := hadm_scal
  have hc2 : degI oneI = 0 := by
    have h1 : C oneI oneQ ≠ 0 := by rw [hC_one oneQ]; simp
    rw [← hC_deg oneI oneQ h1]
    exact hQ2
  have hc3 : ∀ a b : I, dualI (Pi.single a 1) b ≠ 0 → degI a + degI b = 2 * dim := by
    intro a b hne
    rw [hdual_I_from_Q b a] at hne
    have hex : ∃ s : Q, ∃ qa : Q, Cinv s b * dualQ (Pi.single qa 1) s * Cinv qa a ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne
      exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun qa _ => hall s qa
    obtain ⟨s, qa, hsqa⟩ := hex
    have h1 : Cinv s b ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hsqa)
    have h2 : dualQ (Pi.single qa 1) s ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hsqa)
    have h3 : Cinv qa a ≠ 0 := right_ne_zero_of_mul hsqa
    rw [hCinv_deg qa a h3, hCinv_deg s b h1]
    exact hQ3 qa s h2
  have hc4 : ∀ a b : I, dualI (Pi.single a 1) b =
      (-1 : ℂ) ^ ((degI a : ZMod 2).val * (degI b : ZMod 2).val) * dualI (Pi.single b 1) a := by
    intro a b
    rw [hdual_I_from_Q b a, hdual_I_from_Q a b, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qa _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h1 : Cinv s b = 0
    · simp [h1]
    · by_cases h2 : Cinv qa a = 0
      · simp [h2]
      · rw [hCinv_deg qa a h2, hCinv_deg s b h1, hQ4 qa s]
        ring
  have hc5 : ∀ m : (ℕ ×ₗ I) →₀ ℕ,
      fI m ∈ grading (6 - 2 * (dim : ℤ) -
        m.sum (fun j e => (e : ℤ) * (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))), 0) := by
    intro m
    rw [hfI_eq m]
    refine sum_mem fun mQ _ => ?_
    by_cases htc : cdfTransCoeff C oddI oddQ m mQ = 0
    · rw [htc, map_zero, zero_mul]; exact zero_mem _
    · have hsum_eq := hTC_stat
        (fun j : ℕ ×ₗ I => (2 - (degI (sndI j) : ℤ) - 2 * (fstI j : ℤ)))
        (fun j : ℕ ×ₗ Q => (2 - (degQ (sndQ j) : ℤ) - 2 * (fstQ j : ℤ)))
        (fun j₁ j₂ hM => by
          dsimp only [Mmat] at hM
          split_ifs at hM with hf
          · rw [hf, hC_deg _ _ hM]
          · exact (hM rfl).elim) m mQ htc
      have hmul : algebraMap ℂ A (cdfTransCoeff C oddI oddQ m mQ) * fQ mQ ∈
          grading ((0, 0) + (6 - 2 * (dim : ℤ) -
            mQ.sum (fun j e => (e : ℤ) * (2 - (degQ (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))), 0)) :=
        SetLike.mul_mem_graded (hadm_scal _) (hQ5 mQ)
      rw [Prod.mk_add_mk, zero_add, zero_add] at hmul
      have heq_s : m.sum (fun j e => (e : ℤ) * (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))) =
          mQ.sum (fun j e => (e : ℤ) * (2 - (degQ (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))) := by
        simpa [nsmul_eq_mul, fstI, sndI, fstQ, sndQ] using hsum_eq
      rwa [heq_s]
  have hc6 : ∀ m : (ℕ ×ₗ I) →₀ ℕ,
      ((¬ ∀ j : ℕ ×ₗ I, (degI (ofLex j).2 : ZMod 2) = 1 → m j ≤ 1) ∨
        Odd (m.sum fun j e => (degI (ofLex j).2 : ZMod 2).val * e)) → fI m = 0 := by
    intro m hm
    rw [hfI_eq m]
    refine Finset.sum_eq_zero fun mQ _ => ?_
    by_cases htc : cdfTransCoeff C oddI oddQ m mQ = 0
    · rw [htc, map_zero, zero_mul]
    · rcases hm with hinv | hodd
      · exfalso; apply hinv; intro j hj
        simp only [cdfTransCoeff] at htc
        split_ifs at htc with hc
        · exact hc.1 j ((hzmod_iff (degI (sndI j))).mp hj)
        · exact (htc rfl).elim
      · have hodd_eq := hTC_stat
          (fun j : ℕ ×ₗ I => (degI (sndI j) : ZMod 2).val)
          (fun j : ℕ ×ₗ Q => (degQ (sndQ j) : ZMod 2).val)
          (fun j₁ j₂ hM => by
            dsimp only [Mmat] at hM
            split_ifs at hM with hf
            · rw [hC_deg _ _ hM]
            · exact (hM rfl).elim) m mQ htc
        have hoddQ : Odd (mQ.sum fun j e => (degQ (ofLex j).2 : ZMod 2).val * e) := by
          have heq : m.sum (fun j e => (degI (ofLex j).2 : ZMod 2).val * e) =
              mQ.sum (fun j e => (degQ (ofLex j).2 : ZMod 2).val * e) := by
            simpa [smul_eq_mul, mul_comm, sndI, sndQ] using hodd_eq
          rwa [← heq]
        rw [hQ6 mQ (Or.inr hoddQ), mul_zero]
  have hc7 : ∀ m : (ℕ ×ₗ I) →₀ ℕ, m.sum (fun _ e => e) < 3 → IsTopologicallyNilpotent (fI m) := by
    intro m hm
    rw [hfI_eq m]
    refine htn_sum_comm _ _ (fun mQ _ => ?_) (fun mQ₁ _ mQ₂ _ => ?_)
    · by_cases htc : cdfTransCoeff C oddI oddQ m mQ = 0
      · rw [htc, map_zero, zero_mul]; exact IsTopologicallyNilpotent.zero
      · have hlen_eq := hTC_stat (fun _ : ℕ ×ₗ I => (1 : ℕ)) (fun _ : ℕ ×ₗ Q => (1 : ℕ))
          (fun _ _ _ => rfl) m mQ htc
        have hmQ_lt : mQ.sum (fun _ e => e) < 3 := by
          have : m.sum (fun _ e => e) = mQ.sum (fun _ e => e) := by
            simpa [smul_eq_mul] using hlen_eq
          omega
        exact htn_mul_comm (Algebra.commutes _ _) (hQ7 mQ hmQ_lt)
    · have h1 := SetLike.mul_mem_graded (hadm_scal (cdfTransCoeff C oddI oddQ m mQ₁)) (hQ5 mQ₁)
      rw [Prod.mk_add_mk, zero_add, zero_add] at h1
      have h2 := SetLike.mul_mem_graded (hadm_scal (cdfTransCoeff C oddI oddQ m mQ₂)) (hQ5 mQ₂)
      rw [Prod.mk_add_mk, zero_add, zero_add] at h2
      change _ = _
      simpa using SupercommutativeRing.supercomm h1 h2
  -- Loop bijection `Φ : (ℤ → I → A) → (ℤ → Q → A)` and inverse `Ψ`
  let Φ : (ℤ → I → A) → (ℤ → Q → A) := fun v n q => ∑ i : I, algebraMap ℂ A (C i q) * v n i
  let Ψ : (ℤ → Q → A) → (ℤ → I → A) := fun u n i => ∑ q : Q, algebraMap ℂ A (Cinv q i) * u n q
  have hΨΦ : ∀ v, Ψ (Φ v) = v := by
    intro v; funext n i
    dsimp only [Ψ, Φ]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have hsum : ∀ i' : I, ∑ q : Q, Cinv q i * C i' q = if i' = i then 1 else 0 := fun i' => by
      have := hC_left i' i
      simpa only [mul_comm] using this
    simp_rw [hsum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [hi']
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hΦΨ : ∀ u, Φ (Ψ u) = u := by
    intro u; funext n q
    dsimp only [Φ, Ψ]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum]
    have hsum : ∀ q' : Q, ∑ i : I, C i q * Cinv q' i = if q' = q then 1 else 0 := fun q' => by
      have := hC_right q' q
      simpa only [mul_comm] using this
    simp_rw [hsum]
    rw [Finset.sum_eq_single q]
    · simp
    · intro q' _ hq'; simp [hq']
    · intro h; exact (h (Finset.mem_univ q)).elim
  have hΦ_inj : Function.Injective Φ := fun v₁ v₂ h => by
    have := congrArg Ψ h; rwa [hΨΦ, hΨΦ] at this
  have hΦ_add : ∀ v₁ v₂, Φ (v₁ + v₂) = Φ v₁ + Φ v₂ := fun v₁ v₂ => by
    funext n q; dsimp only [Φ, Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hΦ_sub : ∀ v₁ v₂, Φ (v₁ - v₂) = Φ v₁ - Φ v₂ := fun v₁ v₂ => by
    funext n q; dsimp only [Φ, Pi.sub_apply]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hΦ_z : ∀ v, Φ (fun n a => v (n - 1) a) = (fun n q => Φ v (n - 1) q) := fun _ => rfl
  have hΦ_pos : ∀ v, Φ (fun n a => if n < 0 then 0 else v n a) =
      (fun n q => if n < 0 then 0 else Φ v n q) := fun v => by
    funext n q; dsimp only [Φ]; split_ifs <;> simp
  have hΦ_unit : Φ (fun n a => if n = 0 ∧ a = oneI then (1 : A) else 0) =
      (fun n q => if n = 0 ∧ q = oneQ then (1 : A) else 0) := by
    funext n q; dsimp only [Φ]
    by_cases hn : n = 0
    · simp only [hn, true_and]
      rw [Finset.sum_eq_single oneI]
      · simp [hC_one q]
      · intro i _ hi; simp [hi]
      · intro h; exact (h (Finset.mem_univ oneI)).elim
    · simp [hn]
  -- Transfer of `ofWeight`, `completed`, `small` (on homogeneous loops), `P`, `displacements`, `primaries`, `units`
  have hΦ_wt : ∀ (w : ℤ × ZMod 2) (v : ℤ → I → A),
      (∀ n i, v n i ∈ grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2))) →
      (∀ n q, Φ v n q ∈ grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2))) := by
    intro w v hv n q
    refine sum_mem fun i _ => ?_
    by_cases hC0 : C i q = 0
    · rw [hC0, map_zero, zero_mul]; exact zero_mem _
    · rw [hC_deg i q hC0]
      simpa using SetLike.mul_mem_graded (hadm_scal (C i q)) (hv n i)
  have hΨ_wt : ∀ (w : ℤ × ZMod 2) (u : ℤ → Q → A),
      (∀ n q, u n q ∈ grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2))) →
      (∀ n i, Ψ u n i ∈ grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2))) := by
    intro w u hu n i
    refine sum_mem fun q _ => ?_
    by_cases hC0 : Cinv q i = 0
    · rw [hC0, map_zero, zero_mul]; exact zero_mem _
    · rw [hCinv_deg q i hC0]
      simpa using SetLike.mul_mem_graded (hadm_scal (Cinv q i)) (hu n q)
  have hΦ_comp : ∀ v : ℤ → I → A,
      ((∀ U ∈ nhds (0 : A), {j : ℤ × I | v j.1 j.2 ∉ U}.Finite) ∧
        (∃ W : Finset (ℤ × ZMod 2), ∀ n i,
          v n i ∈ ⨆ w ∈ W, grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2)))) →
      ((∀ U ∈ nhds (0 : A), {j : ℤ × Q | Φ v j.1 j.2 ∉ U}.Finite) ∧
        (∃ W : Finset (ℤ × ZMod 2), ∀ n q,
          Φ v n q ∈ ⨆ w ∈ W, grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2)))) := by
    rintro v ⟨hfin, W, hW⟩
    refine ⟨fun U hU => ?_, W, fun n q => ?_⟩
    · obtain ⟨J, _, _, hJopen, hJsub⟩ := hadm_basis U hU
      have hK := hfin (J : Set A) (hJopen.mem_nhds J.zero_mem)
      refine ((hK.image Prod.fst).prod Set.finite_univ).subset fun ⟨n, q⟩ hnq => ?_
      refine ⟨?_, Set.mem_univ q⟩
      have hnotJ : Φ v n q ∉ J := fun hJ => hnq (hJsub hJ)
      by_contra hnot
      apply hnotJ
      refine J.sum_mem fun i _ => J.mul_mem_left _ ?_
      by_contra hvi
      exact hnot ⟨(n, i), hvi, rfl⟩
    · refine sum_mem fun i _ => ?_
      by_cases hC0 : C i q = 0
      · rw [hC0, map_zero, zero_mul]; exact zero_mem _
      · rw [hC_deg i q hC0]
        have hmul_sub : ∀ (M : AddSubgroup A),
            (∀ w ∈ W, grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2)) ≤ M) →
            (⨆ w ∈ W, grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2))) ≤ M :=
          fun _ => iSup₂_le
        let M : AddSubgroup A :=
          ⨆ w ∈ W, grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2))
        let L : AddSubgroup A :=
          { carrier := {x | algebraMap ℂ A (C i q) * x ∈ M}
            add_mem' := fun {a b} ha hb => show algebraMap ℂ A (C i q) * (a + b) ∈ M by
              rw [mul_add]; exact add_mem ha hb
            zero_mem' := show algebraMap ℂ A (C i q) * 0 ∈ M by rw [mul_zero]; exact zero_mem M
            neg_mem' := fun {a} ha => show algebraMap ℂ A (C i q) * (-a) ∈ M by
              rw [mul_neg]; exact neg_mem ha }
        exact hmul_sub L (fun w hw x hx =>
          le_iSup₂ (f := fun w (_ : w ∈ W) =>
            grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2))) w hw
            (by simpa using SetLike.mul_mem_graded (hadm_scal (C i q)) hx)) (hW n i)
  have hΨ_comp : ∀ u : ℤ → Q → A,
      ((∀ U ∈ nhds (0 : A), {j : ℤ × Q | u j.1 j.2 ∉ U}.Finite) ∧
        (∃ W : Finset (ℤ × ZMod 2), ∀ n q,
          u n q ∈ ⨆ w ∈ W, grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2)))) →
      ((∀ U ∈ nhds (0 : A), {j : ℤ × I | Ψ u j.1 j.2 ∉ U}.Finite) ∧
        (∃ W : Finset (ℤ × ZMod 2), ∀ n i,
          Ψ u n i ∈ ⨆ w ∈ W, grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2)))) := by
    rintro u ⟨hfin, W, hW⟩
    refine ⟨fun U hU => ?_, W, fun n i => ?_⟩
    · obtain ⟨J, _, _, hJopen, hJsub⟩ := hadm_basis U hU
      have hK := hfin (J : Set A) (hJopen.mem_nhds J.zero_mem)
      refine ((hK.image Prod.fst).prod Set.finite_univ).subset fun ⟨n, i⟩ hni => ?_
      refine ⟨?_, Set.mem_univ i⟩
      have hnotJ : Ψ u n i ∉ J := fun hJ => hni (hJsub hJ)
      by_contra hnot
      apply hnotJ
      refine J.sum_mem fun q _ => J.mul_mem_left _ ?_
      by_contra huq
      exact hnot ⟨(n, q), huq, rfl⟩
    · refine sum_mem fun q _ => ?_
      by_cases hC0 : Cinv q i = 0
      · rw [hC0, map_zero, zero_mul]; exact zero_mem _
      · rw [hCinv_deg q i hC0]
        let M : AddSubgroup A :=
          ⨆ w ∈ W, grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2))
        let L : AddSubgroup A :=
          { carrier := {x | algebraMap ℂ A (Cinv q i) * x ∈ M}
            add_mem' := fun {a b} ha hb => show algebraMap ℂ A (Cinv q i) * (a + b) ∈ M by
              rw [mul_add]; exact add_mem ha hb
            zero_mem' := show algebraMap ℂ A (Cinv q i) * 0 ∈ M by rw [mul_zero]; exact zero_mem M
            neg_mem' := fun {a} ha => show algebraMap ℂ A (Cinv q i) * (-a) ∈ M by
              rw [mul_neg]; exact neg_mem ha }
        have hle : (⨆ w ∈ W, grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2))) ≤ L :=
          iSup₂_le fun w hw x hx =>
            le_iSup₂ (f := fun w (_ : w ∈ W) =>
              grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2))) w hw
              (by simpa using SetLike.mul_mem_graded (hadm_scal (Cinv q i)) hx)
        exact hle (hW n q)
  have hΦ_small_hom : ∀ (w : ℤ × ZMod 2) (v : ℤ → I → A),
      (∀ n i, v n i ∈ grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2))) →
      (∀ n i, IsTopologicallyNilpotent (v n i)) →
      (∀ n q, IsTopologicallyNilpotent (Φ v n q)) := by
    intro w v hv hsm n q
    rcases hzmod2_cases (w.2 - (degQ q : ZMod 2)) with hpar | hpar
    · refine htn_sum_comm Finset.univ _ (fun i _ => htn_mul_comm (Algebra.commutes _ _) (hsm n i))
        (fun i₁ _ i₂ _ => ?_)
      by_cases h1 : C i₁ q = 0
      · simp [h1]
      · by_cases h2 : C i₂ q = 0
        · simp [h2]
        · have hm1 : algebraMap ℂ A (C i₁ q) * v n i₁ ∈ grading (w.1 - (degQ q : ℤ) - 2 * n, 0) := by
            rw [← hpar, hC_deg i₁ q h1]
            simpa using SetLike.mul_mem_graded (hadm_scal (C i₁ q)) (hv n i₁)
          have hm2 : algebraMap ℂ A (C i₂ q) * v n i₂ ∈ grading (w.1 - (degQ q : ℤ) - 2 * n, 0) := by
            rw [← hpar, hC_deg i₂ q h2]
            simpa using SetLike.mul_mem_graded (hadm_scal (C i₂ q)) (hv n i₂)
          change _ = _
          simpa using SupercommutativeRing.supercomm hm1 hm2
    · have hmem : Φ v n q ∈ grading (w.1 - (degQ q : ℤ) - 2 * n, 1) := by
        rw [← hpar]; exact hΦ_wt w v hv n q
      exact IsNilpotent.isTopologicallyNilpotent ⟨2, by rw [pow_two]; exact hadm_oddSq _ _ hmem⟩
  have hΨ_small_hom : ∀ (w : ℤ × ZMod 2) (u : ℤ → Q → A),
      (∀ n q, u n q ∈ grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2))) →
      (∀ n q, IsTopologicallyNilpotent (u n q)) →
      (∀ n i, IsTopologicallyNilpotent (Ψ u n i)) := by
    intro w u hu hsm n i
    rcases hzmod2_cases (w.2 - (degI i : ZMod 2)) with hpar | hpar
    · refine htn_sum_comm Finset.univ _ (fun q _ => htn_mul_comm (Algebra.commutes _ _) (hsm n q))
        (fun q₁ _ q₂ _ => ?_)
      by_cases h1 : Cinv q₁ i = 0
      · simp [h1]
      · by_cases h2 : Cinv q₂ i = 0
        · simp [h2]
        · have hm1 : algebraMap ℂ A (Cinv q₁ i) * u n q₁ ∈ grading (w.1 - (degI i : ℤ) - 2 * n, 0) := by
            rw [← hpar, hCinv_deg q₁ i h1]
            simpa using SetLike.mul_mem_graded (hadm_scal (Cinv q₁ i)) (hu n q₁)
          have hm2 : algebraMap ℂ A (Cinv q₂ i) * u n q₂ ∈ grading (w.1 - (degI i : ℤ) - 2 * n, 0) := by
            rw [← hpar, hCinv_deg q₂ i h2]
            simpa using SetLike.mul_mem_graded (hadm_scal (Cinv q₂ i)) (hu n q₂)
          change _ = _
          simpa using SupercommutativeRing.supercomm hm1 hm2
    · have hmem : Ψ u n i ∈ grading (w.1 - (degI i : ℤ) - 2 * n, 1) := by
        rw [← hpar]; exact hΨ_wt w u hu n i
      exact IsNilpotent.isTopologicallyNilpotent ⟨2, by rw [pow_two]; exact hadm_oddSq _ _ hmem⟩
  -- Abbreviations for the `I`-side and `Q`-side sets/operators matching `OrdinaryRulingAtCoefficients`
  let unitI : ℤ → I → A := fun n a => if n = 0 ∧ a = oneI then 1 else 0
  let unitQ : ℤ → Q → A := fun n q => if n = 0 ∧ q = oneQ then 1 else 0
  let posI : (ℤ → I → A) → (ℤ → I → A) := fun v n a => if n < 0 then 0 else v n a
  let posQ : (ℤ → Q → A) → (ℤ → Q → A) := fun u n q => if n < 0 then 0 else u n q
  let PI : Set (ℤ → I → A) :=
    {v | ((∀ U ∈ nhds (0 : A), {j : ℤ × I | v j.1 j.2 ∉ U}.Finite) ∧
      (∃ W : Finset (ℤ × ZMod 2), ∀ n i,
        v n i ∈ ⨆ w ∈ W, grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2)))) ∧ posI v = v}
  let PQ : Set (ℤ → Q → A) :=
    {u | ((∀ U ∈ nhds (0 : A), {j : ℤ × Q | u j.1 j.2 ∉ U}.Finite) ∧
      (∃ W : Finset (ℤ × ZMod 2), ∀ n q,
        u n q ∈ ⨆ w ∈ W, grading (w.1 - (degQ q : ℤ) - 2 * n, w.2 - (degQ q : ZMod 2)))) ∧ posQ u = u}
  let dispI : Set (ℤ → I → A) :=
    {t ∈ PI | (∀ n i, t n i ∈ grading (2 - (degI i : ℤ) - 2 * n, 0 - (degI i : ZMod 2))) ∧
      (∀ n i, IsTopologicallyNilpotent (t n i))}
  let dispQ : Set (ℤ → Q → A) :=
    {u ∈ PQ | (∀ n q, u n q ∈ grading (2 - (degQ q : ℤ) - 2 * n, 0 - (degQ q : ZMod 2))) ∧
      (∀ n q, IsTopologicallyNilpotent (u n q))}
  let primI : Set (ℤ → I → A) := {τ ∈ dispI | ∀ n ≠ 0, ∀ a, τ n a = 0}
  let primQ : Set (ℤ → Q → A) := {τ ∈ dispQ | ∀ n ≠ 0, ∀ q, τ n q = 0}
  let unitsI : Set (ℤ → I → A) :=
    {v ∈ PI | (∀ n i, v n i ∈ grading (0 - (degI i : ℤ) - 2 * n, 0 - (degI i : ZMod 2))) ∧
      (∀ n i, IsTopologicallyNilpotent ((v - unitI) n i))}
  let unitsQ : Set (ℤ → Q → A) :=
    {u ∈ PQ | (∀ n q, u n q ∈ grading (0 - (degQ q : ℤ) - 2 * n, 0 - (degQ q : ZMod 2))) ∧
      (∀ n q, IsTopologicallyNilpotent ((u - unitQ) n q))}
  have hΦ_unit' : Φ unitI = unitQ := hΦ_unit
  have hΦ_pos' : ∀ v, Φ (posI v) = posQ (Φ v) := hΦ_pos
  have hunitI_wt : ∀ n i, unitI n i ∈ grading (0 - (degI i : ℤ) - 2 * n, 0 - (degI i : ZMod 2)) := by
    intro n i; dsimp only [unitI]; split_ifs with h
    · rw [h.1, h.2, hc2]
      have h0 : (0 - ((0 : ℕ) : ℤ) - 2 * (0 : ℤ), (0 : ZMod 2) - ((0 : ℕ) : ZMod 2)) = 0 := by simp
      rw [h0]; exact SetLike.one_mem_graded grading
    · exact zero_mem _
  have hunitQ_wt : ∀ n q, unitQ n q ∈ grading (0 - (degQ q : ℤ) - 2 * n, 0 - (degQ q : ZMod 2)) := by
    intro n q; dsimp only [unitQ]; split_ifs with h
    · rw [h.1, h.2, hQ2]
      have h0 : (0 - ((0 : ℕ) : ℤ) - 2 * (0 : ℤ), (0 : ZMod 2) - ((0 : ℕ) : ZMod 2)) = 0 := by simp
      rw [h0]; exact SetLike.one_mem_graded grading
    · exact zero_mem _
  have hΦ_P : ∀ v, v ∈ PI ↔ Φ v ∈ PQ := by
    intro v; constructor
    · rintro ⟨hc, hp⟩
      exact ⟨hΦ_comp v hc, by rw [← hΦ_pos' v, hp]⟩
    · rintro ⟨hc, hp⟩
      refine ⟨?_, ?_⟩
      · simpa only [hΨΦ] using hΨ_comp (Φ v) hc
      · apply hΦ_inj; rw [hΦ_pos' v, hp]
  have hΦ_disp : ∀ t, t ∈ dispI ↔ Φ t ∈ dispQ := by
    intro t; constructor
    · rintro ⟨htP, hwt, hsm⟩
      exact ⟨(hΦ_P t).mp htP, hΦ_wt (2, 0) t hwt, hΦ_small_hom (2, 0) t hwt hsm⟩
    · rintro ⟨huP, hwt, hsm⟩
      refine ⟨(hΦ_P t).mpr huP, ?_, ?_⟩
      · simpa only [hΨΦ] using hΨ_wt (2, 0) (Φ t) hwt
      · simpa only [hΨΦ] using hΨ_small_hom (2, 0) (Φ t) hwt hsm
  have hΦ_prim : ∀ τ, τ ∈ primI ↔ Φ τ ∈ primQ := by
    intro τ; constructor
    · rintro ⟨hτd, h0⟩
      refine ⟨(hΦ_disp τ).mp hτd, fun n hn q => ?_⟩
      dsimp only [Φ]; refine Finset.sum_eq_zero fun i _ => by rw [h0 n hn i, mul_zero]
    · rintro ⟨hτd, h0⟩
      refine ⟨(hΦ_disp τ).mpr hτd, fun n hn i => ?_⟩
      rw [← hΨΦ τ]; dsimp only [Ψ]
      refine Finset.sum_eq_zero fun q _ => by rw [h0 n hn q, mul_zero]
  have hΦ_units : ∀ v, v ∈ unitsI ↔ Φ v ∈ unitsQ := by
    intro v; constructor
    · rintro ⟨hvP, hwt, hsm⟩
      have hsub_wt : ∀ n i, (v - unitI) n i ∈ grading (0 - (degI i : ℤ) - 2 * n, 0 - (degI i : ZMod 2)) :=
        fun n i => sub_mem (hwt n i) (hunitI_wt n i)
      refine ⟨(hΦ_P v).mp hvP, hΦ_wt (0, 0) v hwt, ?_⟩
      simpa only [hΦ_sub, hΦ_unit'] using hΦ_small_hom (0, 0) (v - unitI) hsub_wt hsm
    · rintro ⟨huP, hwt, hsm⟩
      have hsub_wt : ∀ n q, (Φ v - unitQ) n q ∈ grading (0 - (degQ q : ℤ) - 2 * n, 0 - (degQ q : ZMod 2)) :=
        fun n q => sub_mem (hwt n q) (hunitQ_wt n q)
      refine ⟨(hΦ_P v).mpr huP, by simpa only [hΨΦ] using hΨ_wt (0, 0) (Φ v) hwt, ?_⟩
      have hΨ_sub : Ψ (Φ v - unitQ) = v - unitI := by
        apply hΦ_inj; rw [hΦΨ, hΦ_sub, hΦ_unit']
      simpa only [hΨ_sub] using hΨ_small_hom (0, 0) (Φ v - unitQ) hsub_wt hsm
  -- Derivatives, terms, evaluation, and gradient/second/hessian/M transfer for `t ∈ dispI`
  let validI (m : (ℕ ×ₗ I) →₀ ℕ) : Prop := ∀ j : ℕ ×ₗ I, (degI (ofLex j).2 : ZMod 2) = 1 → m j ≤ 1
  let validQ (m : (ℕ ×ₗ Q) →₀ ℕ) : Prop := ∀ j : ℕ ×ₗ Q, (degQ (ofLex j).2 : ZMod 2) = 1 → m j ≤ 1
  let DI (j : ℕ ×ₗ I) (f : ((ℕ ×ₗ I) →₀ ℕ) → A) (m : (ℕ ×ₗ I) →₀ ℕ) : A :=
    let next := m + Finsupp.single j 1
    if validI next then
      let exponent := (degI (ofLex j).2 : ZMod 2).val *
        m.sum (fun l e => if l < j then (degI (ofLex l).2 : ZMod 2).val * e else 0)
      (-1 : A) ^ exponent * (m j + 1 : ℕ) * f next
    else 0
  let DQ (j : ℕ ×ₗ Q) (f : ((ℕ ×ₗ Q) →₀ ℕ) → A) (m : (ℕ ×ₗ Q) →₀ ℕ) : A :=
    let next := m + Finsupp.single j 1
    if validQ next then
      let exponent := (degQ (ofLex j).2 : ZMod 2).val *
        m.sum (fun l e => if l < j then (degQ (ofLex l).2 : ZMod 2).val * e else 0)
      (-1 : A) ^ exponent * (m j + 1 : ℕ) * f next
    else 0
  let termI (f : ((ℕ ×ₗ I) →₀ ℕ) → A) (t : ℤ → I → A) (m : (ℕ ×ₗ I) →₀ ℕ) : A :=
    f m * ((m.support.sort (· ≤ ·)).map fun j => t (ofLex j).1 (ofLex j).2 ^ m j).prod
  let termQ (f : ((ℕ ×ₗ Q) →₀ ℕ) → A) (u : ℤ → Q → A) (m : (ℕ ×ₗ Q) →₀ ℕ) : A :=
    f m * ((m.support.sort (· ≤ ·)).map fun j => u (ofLex j).1 (ofLex j).2 ^ m j).prod
  -- Helper: weight of monomial product `((m.support.sort (· ≤ ·)).map fun j => t j.1 j.2 ^ m j).prod`
  have hprod_wt : ∀ (t : ℤ → I → A),
      (∀ n i, t n i ∈ grading (2 - (degI i : ℤ) - 2 * n, 0 - (degI i : ZMod 2))) →
      ∀ m : (ℕ ×ₗ I) →₀ ℕ,
        ((m.support.sort (· ≤ ·)).map fun j => t (ofLex j).1 (ofLex j).2 ^ m j).prod ∈
          grading (m.sum (fun j e => (e : ℤ) * (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))),
            -((m.sum (fun j e => (degI (ofLex j).2 : ZMod 2).val * e) : ℕ) : ZMod 2)) := by
    intro t ht m
    have hpow_wt : ∀ (w : ℤ × ZMod 2) (a : A) (e : ℕ), a ∈ grading w → a ^ e ∈ grading (e • w) := by
      intro w a e ha
      induction e with
      | zero => simpa using SetLike.one_mem_graded grading
      | succ e ih =>
        rw [pow_succ, succ_nsmul]
        exact SetLike.mul_mem_graded ih ha
    have hlist_wt : ∀ (L : List (ℕ ×ₗ I)),
        (L.map fun j => t (ofLex j).1 (ofLex j).2 ^ m j).prod ∈
          grading ((L.map fun j => m j • (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ),
            -(degI (ofLex j).2 : ZMod 2))).sum) := by
      intro L
      induction L with
      | nil => simpa using SetLike.one_mem_graded grading
      | cons a as ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        exact SetLike.mul_mem_graded
          (hpow_wt _ _ (m a) (by simpa using ht (ofLex a).1 (ofLex a).2)) ih
    have h1 := hlist_wt (m.support.sort (· ≤ ·))
    have hperm : List.Perm (m.support.sort (· ≤ ·)) m.support.toList := by
      rw [← Multiset.coe_eq_coe, Finset.sort_eq, Finset.coe_toList]
    have hsum_eq : ((m.support.sort (· ≤ ·)).map fun j =>
        m j • (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ), -(degI (ofLex j).2 : ZMod 2))).sum =
        (m.sum (fun j e => (e : ℤ) * (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))),
          -((m.sum (fun j e => (degI (ofLex j).2 : ZMod 2).val * e) : ℕ) : ZMod 2)) := by
      rw [(hperm.map _).sum_eq, Finset.sum_map_toList]
      refine Prod.ext ?_ ?_
      · simp [Finsupp.sum, Prod.fst_sum]
      · simp only [Finsupp.sum, Prod.snd_sum, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (m j • -(degI (ofLex j).2 : ZMod 2)) = -((degI (ofLex j).2 : ZMod 2) * (m j : ZMod 2))
        rw [nsmul_eq_mul, mul_neg, mul_comm]
    rwa [hsum_eq] at h1
  -- Helper: finiteness of `{m | termI f t m ∉ J}` for any `t ∈ dispI` and any `f`
  have hterm_fin_I : ∀ (f : ((ℕ ×ₗ I) →₀ ℕ) → A) (t : ℤ → I → A), t ∈ dispI →
      ∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        {m : (ℕ ×ₗ I) →₀ ℕ | termI f t m ∉ J}.Finite := by
    intro f t ⟨⟨⟨hfin, _⟩, _⟩, _, hsm⟩ J hJtwo _ hJopen
    have hK := hfin (J : Set A) (hJopen.mem_nhds J.zero_mem)
    let S : Set (ℕ ×ₗ I) := {j | ((fstI j : ℤ), sndI j) ∈ {p : ℤ × I | t p.1 p.2 ∉ J}}
    have hS_fin : S.Finite := by
      refine (hK.preimage ?_)
      intro j₁ _ j₂ _ h
      dsimp only at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Equiv.injective ofLex (Prod.ext (Int.ofNat.inj h1) h2)
    let Sf : Finset (ℕ ×ₗ I) := hS_fin.toFinset
    have hpow_ex : ∀ j : ℕ ×ₗ I, ∃ N : ℕ, t (fstI j) (sndI j) ^ N ∈ J := fun j =>
      (hsm (fstI j) (sndI j)).exists_pow_mem_of_mem_nhds (hJopen.mem_nhds J.zero_mem)
    choose N hN using hpow_ex
    have hprod_mem_J : ∀ (L : List A), (∃ a ∈ L, a ∈ J) → L.prod ∈ J := by
      intro L; induction L with
      | nil => rintro ⟨_, h, _⟩; exact (List.not_mem_nil h).elim
      | cons a as ih =>
        rintro ⟨b, hb, hbJ⟩
        rw [List.prod_cons]
        rcases List.mem_cons.mp hb with rfl | hbas
        · exact htwo_right hJtwo _ hbJ
        · exact J.mul_mem_left _ (ih ⟨b, hbas, hbJ⟩)
    let Mmax : ℕ := (Sf.image N).sup id + 1
    let Bset : Set ((ℕ ×ₗ I) →₀ ℕ) := {m | m.support ⊆ Sf ∧ ∀ j ∈ Sf, m j < Mmax}
    have hB_fin : Bset.Finite := by
      have hinj : Set.InjOn (fun (m : (ℕ ×ₗ I) →₀ ℕ) (j : Sf) =>
          if h : m j < Mmax then (⟨m j, h⟩ : Fin Mmax) else ⟨0, Nat.zero_lt_succ _⟩) Bset := by
        intro m₁ hm₁ m₂ hm₂ h
        ext j
        by_cases hj : j ∈ Sf
        · have h1 := congrArg Fin.val (congrFun h ⟨j, hj⟩)
          have hlt1 : m₁ j < Mmax := hm₁.2 j hj
          have hlt2 : m₂ j < Mmax := hm₂.2 j hj
          simpa [hlt1, hlt2] using h1
        · have h1 : m₁ j = 0 := Finsupp.notMem_support_iff.mp (fun hs => hj (hm₁.1 hs))
          have h2 : m₂ j = 0 := Finsupp.notMem_support_iff.mp (fun hs => hj (hm₂.1 hs))
          rw [h1, h2]
      exact Set.Finite.of_finite_image (Set.toFinite _) hinj
    refine hB_fin.subset fun m hm => ?_
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · by_contra hjS
      apply hm
      refine J.mul_mem_left _ (hprod_mem_J _ ⟨t (fstI j) (sndI j) ^ m j, ?_, ?_⟩)
      · exact List.mem_map.mpr ⟨j, (Finset.mem_sort (· ≤ ·)).mpr hj, rfl⟩
      · have htj : t (fstI j) (sndI j) ∈ J := by
          by_contra hnot
          exact hjS (hS_fin.mem_toFinset.mpr hnot)
        have hmpos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        rw [show m j = (m j - 1) + 1 by omega, pow_add, pow_one]
        exact J.mul_mem_left _ htj
    · by_contra hge
      push Not at hge
      have hleN : N j ≤ m j := by
        have h1 : N j ≤ (Sf.image N).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem N hj)
        omega
      have hmj_pos : m j ≠ 0 := by
        by_contra h0
        have hN0 : N j = 0 := by omega
        have h1J : (1 : A) ∈ J := by simpa [hN0] using hN j
        apply hm
        simpa using J.mul_mem_left (termI f t m) h1J
      apply hm
      refine J.mul_mem_left _ (hprod_mem_J _ ⟨t (fstI j) (sndI j) ^ m j, ?_, ?_⟩)
      · exact List.mem_map.mpr ⟨j, (Finset.mem_sort (· ≤ ·)).mpr (Finsupp.mem_support_iff.mpr hmj_pos), rfl⟩
      · rw [show m j = (m j - N j) + N j by omega, pow_add]
        exact J.mul_mem_left _ (hN j)
  -- Same finiteness for `Q` side (`u ∈ dispQ`)
  have hterm_fin_Q : ∀ (f : ((ℕ ×ₗ Q) →₀ ℕ) → A) (u : ℤ → Q → A), u ∈ dispQ →
      ∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        {mQ : (ℕ ×ₗ Q) →₀ ℕ | termQ f u mQ ∉ J}.Finite := by
    intro f u ⟨⟨⟨hfin, _⟩, _⟩, _, hsm⟩ J hJtwo _ hJopen
    have hK := hfin (J : Set A) (hJopen.mem_nhds J.zero_mem)
    let S : Set (ℕ ×ₗ Q) := {j | ((fstQ j : ℤ), sndQ j) ∈ {p : ℤ × Q | u p.1 p.2 ∉ J}}
    have hS_fin : S.Finite := by
      refine (hK.preimage ?_)
      intro j₁ _ j₂ _ h
      dsimp only at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Equiv.injective ofLex (Prod.ext (Int.ofNat.inj h1) h2)
    let Sf : Finset (ℕ ×ₗ Q) := hS_fin.toFinset
    have hpow_ex : ∀ j : ℕ ×ₗ Q, ∃ N : ℕ, u (fstQ j) (sndQ j) ^ N ∈ J := fun j =>
      (hsm (fstQ j) (sndQ j)).exists_pow_mem_of_mem_nhds (hJopen.mem_nhds J.zero_mem)
    choose N hN using hpow_ex
    have hprod_mem_J : ∀ (L : List A), (∃ a ∈ L, a ∈ J) → L.prod ∈ J := by
      intro L; induction L with
      | nil => rintro ⟨_, h, _⟩; exact (List.not_mem_nil h).elim
      | cons a as ih =>
        rintro ⟨b, hb, hbJ⟩
        rw [List.prod_cons]
        rcases List.mem_cons.mp hb with rfl | hbas
        · exact htwo_right hJtwo _ hbJ
        · exact J.mul_mem_left _ (ih ⟨b, hbas, hbJ⟩)
    let Mmax : ℕ := (Sf.image N).sup id + 1
    let Bset : Set ((ℕ ×ₗ Q) →₀ ℕ) := {m | m.support ⊆ Sf ∧ ∀ j ∈ Sf, m j < Mmax}
    have hB_fin : Bset.Finite := by
      have hinj : Set.InjOn (fun (m : (ℕ ×ₗ Q) →₀ ℕ) (j : Sf) =>
          if h : m j < Mmax then (⟨m j, h⟩ : Fin Mmax) else ⟨0, Nat.zero_lt_succ _⟩) Bset := by
        intro m₁ hm₁ m₂ hm₂ h
        ext j
        by_cases hj : j ∈ Sf
        · have h1 := congrArg Fin.val (congrFun h ⟨j, hj⟩)
          have hlt1 : m₁ j < Mmax := hm₁.2 j hj
          have hlt2 : m₂ j < Mmax := hm₂.2 j hj
          simpa [hlt1, hlt2] using h1
        · have h1 : m₁ j = 0 := Finsupp.notMem_support_iff.mp (fun hs => hj (hm₁.1 hs))
          have h2 : m₂ j = 0 := Finsupp.notMem_support_iff.mp (fun hs => hj (hm₂.1 hs))
          rw [h1, h2]
      exact Set.Finite.of_finite_image (Set.toFinite _) hinj
    refine hB_fin.subset fun m hm => ?_
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · by_contra hjS
      apply hm
      refine J.mul_mem_left _ (hprod_mem_J _ ⟨u (fstQ j) (sndQ j) ^ m j, ?_, ?_⟩)
      · exact List.mem_map.mpr ⟨j, (Finset.mem_sort (· ≤ ·)).mpr hj, rfl⟩
      · have huj : u (fstQ j) (sndQ j) ∈ J := by
          by_contra hnot
          exact hjS (hS_fin.mem_toFinset.mpr hnot)
        have hmpos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        rw [show m j = (m j - 1) + 1 by omega, pow_add, pow_one]
        exact J.mul_mem_left _ huj
    · by_contra hge
      push Not at hge
      have hleN : N j ≤ m j := by
        have h1 : N j ≤ (Sf.image N).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem N hj)
        omega
      have hmj_pos : m j ≠ 0 := by
        by_contra h0
        have hN0 : N j = 0 := by omega
        have h1J : (1 : A) ∈ J := by simpa [hN0] using hN j
        apply hm
        simpa using J.mul_mem_left (termQ f u m) h1J
      apply hm
      refine J.mul_mem_left _ (hprod_mem_J _ ⟨u (fstQ j) (sndQ j) ^ m j, ?_, ?_⟩)
      · exact List.mem_map.mpr ⟨j, (Finset.mem_sort (· ≤ ·)).mpr (Finsupp.mem_support_iff.mpr hmj_pos), rfl⟩
      · rw [show m j = (m j - N j) + N j by omega, pow_add]
        exact J.mul_mem_left _ (hN j)
  -- Single-weight lemmas for `termI fI t`, `termI (DI j fI) t`, `termI (DI l (DI j fI)) t`
  have hneg1_mem0 : ∀ n : ℕ, (-1 : A) ^ n ∈ grading (0, 0) := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact SetLike.one_mem_graded grading
    | succ n ih => rw [pow_succ]; simpa using SetLike.mul_mem_graded ih (neg_mem (SetLike.one_mem_graded grading))
  have hnat_mem0 : ∀ n : ℕ, (n : A) ∈ grading (0, 0) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero]; exact zero_mem _
    | succ n ih => rw [Nat.cast_succ]; exact add_mem ih (SetLike.one_mem_graded grading)
  have hterm0_wt : ∀ (t : ℤ → I → A), t ∈ dispI → ∀ m, termI fI t m ∈ grading (6 - 2 * (dim : ℤ), 0) := by
    intro t ⟨_, hwt, _⟩ m
    by_cases hodd : Odd (m.sum fun j e => (degI (ofLex j).2 : ZMod 2).val * e)
    · dsimp only [termI]; rw [hc6 m (Or.inr hodd), zero_mul]; exact zero_mem _
    · have hev : Even (m.sum fun j e => (degI (ofLex j).2 : ZMod 2).val * e) := Nat.not_odd_iff_even.mp hodd
      have hz0 : ((m.sum fun j e => (degI (ofLex j).2 : ZMod 2).val * e : ℕ) : ZMod 2) = 0 := by
        obtain ⟨k, hk⟩ := hev
        rw [hk, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
      have hmul := SetLike.mul_mem_graded (hc5 m) (hprod_wt t hwt m)
      have hdeg : (6 - 2 * (dim : ℤ) - m.sum (fun j e => (e : ℤ) * (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))), (0 : ZMod 2)) +
          (m.sum (fun j e => (e : ℤ) * (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ))),
            -((m.sum (fun j e => (degI (ofLex j).2 : ZMod 2).val * e) : ℕ) : ZMod 2)) = (6 - 2 * (dim : ℤ), 0) := by
        rw [Prod.mk_add_mk]
        refine Prod.ext (by ring) ?_
        rw [hz0, neg_zero, add_zero]
      rwa [hdeg] at hmul
  have hterm1_wt : ∀ (t : ℤ → I → A), t ∈ dispI → ∀ j m,
      termI (DI j fI) t m ∈ grading (6 - 2 * (dim : ℤ) - (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)),
        (degI (ofLex j).2 : ZMod 2)) := by
    intro t ⟨_, hwt, _⟩ j m
    dsimp only [termI, DI]
    split_ifs with hv
    · let next := m + Finsupp.single j 1
      by_cases hodd : Odd (next.sum fun l e => (degI (ofLex l).2 : ZMod 2).val * e)
      · rw [hc6 next (Or.inr hodd), mul_zero, zero_mul]; exact zero_mem _
      · have hev : Even (next.sum fun l e => (degI (ofLex l).2 : ZMod 2).val * e) := Nat.not_odd_iff_even.mp hodd
        have hz0 : ((next.sum fun l e => (degI (ofLex l).2 : ZMod 2).val * e : ℕ) : ZMod 2) = 0 := by
          obtain ⟨k, hk⟩ := hev
          rw [hk, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
        have hnext_odd : ((next.sum fun l e => (degI (ofLex l).2 : ZMod 2).val * e : ℕ) : ZMod 2) =
            ((m.sum fun l e => (degI (ofLex l).2 : ZMod 2).val * e : ℕ) : ZMod 2) + (degI (ofLex j).2 : ZMod 2) := by
          dsimp only [next]
          rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
            Finsupp.sum_single_index (mul_zero _), mul_one, Nat.cast_add, ZMod.natCast_zmod_val]
        have hpar : -((m.sum (fun l e => (degI (ofLex l).2 : ZMod 2).val * e) : ℕ) : ZMod 2) =
            (degI (ofLex j).2 : ZMod 2) := by
          have h0 := hz0.symm.trans hnext_odd
          rcases hzmod2_cases ((m.sum fun l e => (degI (ofLex l).2 : ZMod 2).val * e : ℕ) : ZMod 2) with h1 | h1 <;>
            rcases hzmod2_cases (degI (ofLex j).2 : ZMod 2) with h2 | h2 <;>
            rw [h1, h2] at h0 ⊢ <;> revert h0 <;> decide
        have hnext_wt : next.sum (fun l e => (e : ℤ) * (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ))) =
            m.sum (fun l e => (e : ℤ) * (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ))) +
              (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)) := by
          dsimp only [next]
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
            Finsupp.sum_single_index (by simp)]
          simp
        have hc_mem : ∀ exp : ℕ, (-1 : A) ^ exp * (m j + 1 : ℕ) * fI next ∈
            grading (6 - 2 * (dim : ℤ) - next.sum (fun l e => (e : ℤ) * (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ))), 0) := fun exp => by
          have h1 := SetLike.mul_mem_graded (hneg1_mem0 exp) (hnat_mem0 (m j + 1))
          have h2 := SetLike.mul_mem_graded h1 (hc5 next)
          simpa using h2
        have hdeg : (6 - 2 * (dim : ℤ) - next.sum (fun l e => (e : ℤ) * (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ))), (0 : ZMod 2)) +
            (m.sum (fun l e => (e : ℤ) * (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ))),
              -((m.sum (fun l e => (degI (ofLex l).2 : ZMod 2).val * e) : ℕ) : ZMod 2)) =
            (6 - 2 * (dim : ℤ) - (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)), (degI (ofLex j).2 : ZMod 2)) := by
          rw [Prod.mk_add_mk]
          refine Prod.ext (by rw [hnext_wt]; ring) ?_
          rw [zero_add, hpar]
        exact hdeg ▸ SetLike.mul_mem_graded (hc_mem _) (hprod_wt t hwt m)
    · rw [zero_mul]; exact zero_mem _
  have hterm2_wt : ∀ (t : ℤ → I → A), t ∈ dispI → ∀ l j m,
      termI (DI l (DI j fI)) t m ∈
        grading (6 - 2 * (dim : ℤ) - (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)) -
          (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ)),
          (degI (ofLex j).2 : ZMod 2) + (degI (ofLex l).2 : ZMod 2)) := by
    intro t ⟨_, hwt, _⟩ l j m
    dsimp only [termI, DI]
    split_ifs with hv1 hv2
    · let next := (m + Finsupp.single l 1) + Finsupp.single j 1
      by_cases hodd : Odd (next.sum fun r e => (degI (ofLex r).2 : ZMod 2).val * e)
      · rw [hc6 next (Or.inr hodd), mul_zero, mul_zero, zero_mul]; exact zero_mem _
      · have hev : Even (next.sum fun r e => (degI (ofLex r).2 : ZMod 2).val * e) := Nat.not_odd_iff_even.mp hodd
        have hz0 : ((next.sum fun r e => (degI (ofLex r).2 : ZMod 2).val * e : ℕ) : ZMod 2) = 0 := by
          obtain ⟨k, hk⟩ := hev
          rw [hk, ← two_mul, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
        have hnext_odd : ((next.sum fun r e => (degI (ofLex r).2 : ZMod 2).val * e : ℕ) : ZMod 2) =
            ((m.sum fun r e => (degI (ofLex r).2 : ZMod 2).val * e : ℕ) : ZMod 2) +
              ((degI (ofLex j).2 : ZMod 2) + (degI (ofLex l).2 : ZMod 2)) := by
          dsimp only [next]
          rw [Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
            Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ _ _ => mul_add _ _ _),
            Finsupp.sum_single_index (mul_zero _), Finsupp.sum_single_index (mul_zero _),
            mul_one, mul_one, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          ring
        have hpar : -((m.sum (fun r e => (degI (ofLex r).2 : ZMod 2).val * e) : ℕ) : ZMod 2) =
            (degI (ofLex j).2 : ZMod 2) + (degI (ofLex l).2 : ZMod 2) := by
          have h0 := hz0.symm.trans hnext_odd
          rcases hzmod2_cases ((m.sum fun r e => (degI (ofLex r).2 : ZMod 2).val * e : ℕ) : ZMod 2) with h1 | h1 <;>
            rcases hzmod2_cases ((degI (ofLex j).2 : ZMod 2) + (degI (ofLex l).2 : ZMod 2)) with h2 | h2 <;>
            rw [h1, h2] at h0 ⊢ <;> revert h0 <;> decide
        have hnext_wt : next.sum (fun r e => (e : ℤ) * (2 - (degI (ofLex r).2 : ℤ) - 2 * ((ofLex r).1 : ℤ))) =
            m.sum (fun r e => (e : ℤ) * (2 - (degI (ofLex r).2 : ℤ) - 2 * ((ofLex r).1 : ℤ))) +
              (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ)) +
              (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)) := by
          dsimp only [next]
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
            Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
            Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
          simp
        have hc_mem : ∀ exp1 exp2 : ℕ, (-1 : A) ^ exp1 * (m l + 1 : ℕ) * ((-1 : A) ^ exp2 * (((m + Finsupp.single l (1 : ℕ)) j + 1 : ℕ) : A) * fI next) ∈
            grading (6 - 2 * (dim : ℤ) - next.sum (fun r e => (e : ℤ) * (2 - (degI (ofLex r).2 : ℤ) - 2 * ((ofLex r).1 : ℤ))), 0) := fun exp1 exp2 => by
          have h1 := SetLike.mul_mem_graded (hneg1_mem0 exp1) (hnat_mem0 (m l + 1))
          have h2 := SetLike.mul_mem_graded (hneg1_mem0 exp2) (hnat_mem0 ((m + Finsupp.single l (1 : ℕ)) j + 1))
          have h3 := SetLike.mul_mem_graded h2 (hc5 next)
          have h4 := SetLike.mul_mem_graded h1 h3
          simpa using h4
        have hdeg : (6 - 2 * (dim : ℤ) - next.sum (fun r e => (e : ℤ) * (2 - (degI (ofLex r).2 : ℤ) - 2 * ((ofLex r).1 : ℤ))), (0 : ZMod 2)) +
            (m.sum (fun r e => (e : ℤ) * (2 - (degI (ofLex r).2 : ℤ) - 2 * ((ofLex r).1 : ℤ))),
              -((m.sum (fun r e => (degI (ofLex r).2 : ZMod 2).val * e) : ℕ) : ZMod 2)) =
            (6 - 2 * (dim : ℤ) - (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)) -
              (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ)),
              (degI (ofLex j).2 : ZMod 2) + (degI (ofLex l).2 : ZMod 2)) := by
          rw [Prod.mk_add_mk]
          refine Prod.ext (by rw [hnext_wt]; ring) ?_
          rw [zero_add, hpar]
        exact hdeg ▸ SetLike.mul_mem_graded (hc_mem _ _) (hprod_wt t hwt m)
    · rw [mul_zero, zero_mul]; exact zero_mem _
    · rw [zero_mul]; exact zero_mem _
  -- Summability + tail + single-weight for `termI fI t`, `termI (DI j fI) t`, `termI (DI l (DI j fI)) t`
  have hsum0 : ∀ t ∈ dispI, Summable (termI fI t) := fun t ht =>
    (cdf_summable_of_finite_outside_ideals hadm_basis hadm_complete
      {(6 - 2 * (dim : ℤ), 0)} (termI fI t)
      (fun m => le_iSup₂ (f := fun w (_ : w ∈ ({(6 - 2 * (dim : ℤ), 0)} : Finset _)) => grading w)
        _ (Finset.mem_singleton_self _) (hterm0_wt t ht m))
      (hterm_fin_I fI t ht)).1
  have hsum1_pkg : ∀ t ∈ dispI, ∀ j,
      Summable (termI (DI j fI) t) ∧
      (∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        ∀ s : Finset ((ℕ ×ₗ I) →₀ ℕ), {m | termI (DI j fI) t m ∉ J} ⊆ (s : Set _) →
          (∑' m, termI (DI j fI) t m) - ∑ m ∈ s, termI (DI j fI) t m ∈ J) := fun t ht j =>
    let r := cdf_summable_of_finite_outside_ideals hadm_basis hadm_complete
      {(6 - 2 * (dim : ℤ) - (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)), (degI (ofLex j).2 : ZMod 2))}
      (termI (DI j fI) t)
      (fun m => le_iSup₂ (f := fun w (_ : w ∈ ({_} : Finset _)) => grading w)
        _ (Finset.mem_singleton_self _) (hterm1_wt t ht j m))
      (hterm_fin_I (DI j fI) t ht)
    ⟨r.1, r.2.1⟩
  have hsum2_pkg : ∀ t ∈ dispI, ∀ l j,
      Summable (termI (DI l (DI j fI)) t) ∧
      (∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        ∀ s : Finset ((ℕ ×ₗ I) →₀ ℕ), {m | termI (DI l (DI j fI)) t m ∉ J} ⊆ (s : Set _) →
          (∑' m, termI (DI l (DI j fI)) t m) - ∑ m ∈ s, termI (DI l (DI j fI)) t m ∈ J) ∧
      ((∑' m, termI (DI l (DI j fI)) t m) ∈
        grading (6 - 2 * (dim : ℤ) - (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)) -
          (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ)),
          (degI (ofLex j).2 : ZMod 2) + (degI (ofLex l).2 : ZMod 2))) := fun t ht l j =>
    let w2 : ℤ × ZMod 2 :=
      (6 - 2 * (dim : ℤ) - (2 - (degI (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)) -
        (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ)),
        (degI (ofLex j).2 : ZMod 2) + (degI (ofLex l).2 : ZMod 2))
    let r := cdf_summable_of_finite_outside_ideals hadm_basis hadm_complete
      {w2} (termI (DI l (DI j fI)) t)
      (fun m => le_iSup₂ (f := fun w (_ : w ∈ ({w2} : Finset _)) => grading w)
        _ (Finset.mem_singleton_self _) (hterm2_wt t ht l j m))
      (hterm_fin_I (DI l (DI j fI)) t ht)
    ⟨r.1, r.2.1, r.2.2 w2 (hterm2_wt t ht l j)⟩
  -- Tail lemma for `Q`-side `termQ` (already summable by `hQ8`)
  have hQ_tail : ∀ (g : ((ℕ ×ₗ Q) →₀ ℕ) → A) (u : ℤ → Q → A), Summable (termQ g u) →
      ∀ J : Ideal A, IsOpen (J : Set A) →
        ∀ s : Finset ((ℕ ×ₗ Q) →₀ ℕ), {mQ | termQ g u mQ ∉ J} ⊆ (s : Set _) →
          (∑' mQ, termQ g u mQ) - ∑ mQ ∈ s, termQ g u mQ ∈ J := by
    intro g u hsum J hJo s hs
    have hJc : IsClosed (J : Set A) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      have hopen : IsOpen ((x + ·) '' (J : Set A)) := (Homeomorph.addLeft x).isOpenMap _ hJo
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨0, J.zero_mem, add_zero x⟩) ?_
      rintro _ ⟨y, hy, rfl⟩ hxy
      exact hx (by simpa using J.sub_mem hxy hy)
    have htend : Filter.Tendsto (fun t : Finset _ => (∑ mQ ∈ t, termQ g u mQ) - ∑ mQ ∈ s, termQ g u mQ)
        Filter.atTop (nhds ((∑' mQ, termQ g u mQ) - ∑ mQ ∈ s, termQ g u mQ)) :=
      Filter.Tendsto.sub hsum.hasSum tendsto_const_nhds
    have hev : ∀ᶠ t : Finset _ in Filter.atTop,
        (∑ mQ ∈ t, termQ g u mQ) - ∑ mQ ∈ s, termQ g u mQ ∈ (J : Set A) := by
      rw [Filter.eventually_atTop]
      refine ⟨s, fun t hst => ?_⟩
      rw [sub_eq_of_eq_add (by rw [Finset.sum_sdiff hst] : ∑ mQ ∈ t, _ = ∑ mQ ∈ t \ s, _ + _)]
      refine J.sum_mem fun mQ hmQ => ?_
      by_contra hnot
      exact (Finset.mem_sdiff.mp hmQ).2 (hs hnot)
    exact hJc.mem_of_tendsto htend hev
  -- Exact `eval` derivative transfer using `cdf_fiber_eval_and_derivs_eq` + finite fiber truncation!
  have heval1_eq : ∀ t ∈ dispI, ∀ (k₀ : ℕ) (i₀ : I),
      (∑' m, termI (DI (toLex (k₀, i₀)) fI) t m) =
        ∑ q : Q, algebraMap ℂ A (C i₀ q) * ∑' mQ, termQ (DQ (toLex (k₀, q)) fQ) (Φ t) mQ := by
    intro t ht k₀ i₀
    have hu : Φ t ∈ dispQ := (hΦ_disp t).mp ht
    have hfib : ∀ p : ℕ →₀ ℕ,
        ∑ m ∈ cdfPowerFiber I p, termI (DI (toLex (k₀, i₀)) fI) t m =
          ∑ q : Q, algebraMap ℂ A (C i₀ q) *
            ∑ mQ ∈ cdfPowerFiber Q p, termQ (DQ (toLex (k₀, q)) fQ) (Φ t) mQ :=
      (cdf_fiber_eval_and_derivs_eq degI degQ C hC_deg hadm_oddSq hadm_scal fI fQ hfI_eq
        (fun mQ => ⟨_, hQ5 mQ⟩) (fun mQ hmQ => hQ6 mQ (Or.inl hmQ)) t
        (fun n i => ⟨2 - (degI i : ℤ) - 2 * n, by simpa using ht.2.1 n i⟩)).2.1 k₀ i₀
    refine heq_of_sub_mem _ _ fun J hJtwo hJhom hJopen => ?_
    have hfinI := hterm_fin_I (DI (toLex (k₀, i₀)) fI) t ht J hJtwo hJhom hJopen
    have hfinQ : ∀ q : Q, {mQ | termQ (DQ (toLex (k₀, q)) fQ) (Φ t) mQ ∉ J}.Finite := fun q =>
      hterm_fin_Q (DQ (toLex (k₀, q)) fQ) (Φ t) hu J hJtwo hJhom hJopen
    let P_J : Finset (ℕ →₀ ℕ) :=
      hfinI.toFinset.image (Finsupp.mapDomain fstI) ∪
      Finset.univ.biUnion fun q : Q => (hfinQ q).toFinset.image (Finsupp.mapDomain fstQ)
    let SI : Finset ((ℕ ×ₗ I) →₀ ℕ) := P_J.biUnion (cdfPowerFiber I)
    let SQ : Finset ((ℕ ×ₗ Q) →₀ ℕ) := P_J.biUnion (cdfPowerFiber Q)
    have hSI_sub : {m | termI (DI (toLex (k₀, i₀)) fI) t m ∉ J} ⊆ (SI : Set _) := fun m hm => by
      simp only [Finset.mem_coe, SI, Finset.mem_biUnion]
      refine ⟨m.mapDomain fstI, Finset.mem_union_left _ ?_, (cdf_mem_powerFiber _ _).mpr rfl⟩
      exact Finset.mem_image_of_mem _ (hfinI.mem_toFinset.mpr hm)
    have hSQ_sub : ∀ q : Q, {mQ | termQ (DQ (toLex (k₀, q)) fQ) (Φ t) mQ ∉ J} ⊆ (SQ : Set _) := fun q mQ hmQ => by
      simp only [Finset.mem_coe, SQ, Finset.mem_biUnion]
      refine ⟨mQ.mapDomain fstQ, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, ?_⟩),
        (cdf_mem_powerFiber _ _).mpr rfl⟩
      exact Finset.mem_image_of_mem _ ((hfinQ q).mem_toFinset.mpr hmQ)
    have hdisjI : Set.PairwiseDisjoint (P_J : Set (ℕ →₀ ℕ)) (cdfPowerFiber I) := fun p₁ _ p₂ _ hne =>
      Finset.disjoint_left.mpr fun m hm1 hm2 =>
        hne (((cdf_mem_powerFiber p₁ m).mp hm1).symm.trans ((cdf_mem_powerFiber p₂ m).mp hm2))
    have hdisjQ : Set.PairwiseDisjoint (P_J : Set (ℕ →₀ ℕ)) (cdfPowerFiber Q) := fun p₁ _ p₂ _ hne =>
      Finset.disjoint_left.mpr fun mQ hm1 hm2 =>
        hne (((cdf_mem_powerFiber p₁ mQ).mp hm1).symm.trans ((cdf_mem_powerFiber p₂ mQ).mp hm2))
    have hfin_eq : ∑ m ∈ SI, termI (DI (toLex (k₀, i₀)) fI) t m =
        ∑ q : Q, algebraMap ℂ A (C i₀ q) * ∑ mQ ∈ SQ, termQ (DQ (toLex (k₀, q)) fQ) (Φ t) mQ := by
      dsimp only [SI, SQ]
      rw [Finset.sum_biUnion hdisjI]
      simp_rw [hfib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.mul_sum, Finset.sum_biUnion hdisjQ]
    have hdiff : (∑' m, termI (DI (toLex (k₀, i₀)) fI) t m) -
        ∑ q : Q, algebraMap ℂ A (C i₀ q) * ∑' mQ, termQ (DQ (toLex (k₀, q)) fQ) (Φ t) mQ =
        ((∑' m, termI (DI (toLex (k₀, i₀)) fI) t m) - ∑ m ∈ SI, termI (DI (toLex (k₀, i₀)) fI) t m) -
        ∑ q : Q, algebraMap ℂ A (C i₀ q) *
          ((∑' mQ, termQ (DQ (toLex (k₀, q)) fQ) (Φ t) mQ) - ∑ mQ ∈ SQ, termQ (DQ (toLex (k₀, q)) fQ) (Φ t) mQ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← hfin_eq]
      abel
    rw [hdiff]
    refine J.sub_mem ((hsum1_pkg t ht (toLex (k₀, i₀))).2 J hJtwo hJhom hJopen SI hSI_sub)
      (J.sum_mem fun q _ => J.mul_mem_left _
        (hQ_tail _ (Φ t) ((hQ8 (Φ t) hu).2.1 (toLex (k₀, q))) J hJopen SQ (hSQ_sub q)))
  have heval2_eq : ∀ t ∈ dispI, ∀ (l₀ k₀ : ℕ) (i₁ i₀ : I),
      (∑' m, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) t m) =
        ∑ q₁ : Q, ∑ q₀ : Q, algebraMap ℂ A (C i₁ q₁ * C i₀ q₀) *
          ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) mQ := by
    intro t ht l₀ k₀ i₁ i₀
    have hu : Φ t ∈ dispQ := (hΦ_disp t).mp ht
    have hfib : ∀ p : ℕ →₀ ℕ,
        ∑ m ∈ cdfPowerFiber I p, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) t m =
          ∑ q₁ : Q, ∑ q₀ : Q, algebraMap ℂ A (C i₁ q₁ * C i₀ q₀) *
            ∑ mQ ∈ cdfPowerFiber Q p, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) mQ :=
      (cdf_fiber_eval_and_derivs_eq degI degQ C hC_deg hadm_oddSq hadm_scal fI fQ hfI_eq
        (fun mQ => ⟨_, hQ5 mQ⟩) (fun mQ hmQ => hQ6 mQ (Or.inl hmQ)) t
        (fun n i => ⟨2 - (degI i : ℤ) - 2 * n, by simpa using ht.2.1 n i⟩)).2.2 l₀ k₀ i₁ i₀
    refine heq_of_sub_mem _ _ fun J hJtwo hJhom hJopen => ?_
    have hfinI := hterm_fin_I (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) t ht J hJtwo hJhom hJopen
    have hfinQ : ∀ q₁ q₀ : Q, {mQ | termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) mQ ∉ J}.Finite :=
      fun q₁ q₀ => hterm_fin_Q (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) hu J hJtwo hJhom hJopen
    let P_J : Finset (ℕ →₀ ℕ) :=
      hfinI.toFinset.image (Finsupp.mapDomain fstI) ∪
      Finset.univ.biUnion fun q₁ : Q => Finset.univ.biUnion fun q₀ : Q =>
        (hfinQ q₁ q₀).toFinset.image (Finsupp.mapDomain fstQ)
    let SI : Finset ((ℕ ×ₗ I) →₀ ℕ) := P_J.biUnion (cdfPowerFiber I)
    let SQ : Finset ((ℕ ×ₗ Q) →₀ ℕ) := P_J.biUnion (cdfPowerFiber Q)
    have hSI_sub : {m | termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) t m ∉ J} ⊆ (SI : Set _) := fun m hm => by
      simp only [Finset.mem_coe, SI, Finset.mem_biUnion]
      refine ⟨m.mapDomain fstI, Finset.mem_union_left _ ?_, (cdf_mem_powerFiber _ _).mpr rfl⟩
      exact Finset.mem_image_of_mem _ (hfinI.mem_toFinset.mpr hm)
    have hSQ_sub : ∀ q₁ q₀ : Q,
        {mQ | termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) mQ ∉ J} ⊆ (SQ : Set _) := fun q₁ q₀ mQ hmQ => by
      simp only [Finset.mem_coe, SQ, Finset.mem_biUnion]
      refine ⟨mQ.mapDomain fstQ, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_univ q₁,
        Finset.mem_biUnion.mpr ⟨q₀, Finset.mem_univ q₀, ?_⟩⟩), (cdf_mem_powerFiber _ _).mpr rfl⟩
      exact Finset.mem_image_of_mem _ ((hfinQ q₁ q₀).mem_toFinset.mpr hmQ)
    have hdisjI : Set.PairwiseDisjoint (P_J : Set (ℕ →₀ ℕ)) (cdfPowerFiber I) := fun p₁ _ p₂ _ hne =>
      Finset.disjoint_left.mpr fun m hm1 hm2 =>
        hne (((cdf_mem_powerFiber p₁ m).mp hm1).symm.trans ((cdf_mem_powerFiber p₂ m).mp hm2))
    have hdisjQ : Set.PairwiseDisjoint (P_J : Set (ℕ →₀ ℕ)) (cdfPowerFiber Q) := fun p₁ _ p₂ _ hne =>
      Finset.disjoint_left.mpr fun mQ hm1 hm2 =>
        hne (((cdf_mem_powerFiber p₁ mQ).mp hm1).symm.trans ((cdf_mem_powerFiber p₂ mQ).mp hm2))
    have hfin_eq : ∑ m ∈ SI, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) t m =
        ∑ q₁ : Q, ∑ q₀ : Q, algebraMap ℂ A (C i₁ q₁ * C i₀ q₀) *
          ∑ mQ ∈ SQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) mQ := by
      dsimp only [SI, SQ]
      rw [Finset.sum_biUnion hdisjI]
      simp_rw [hfib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₀ _ => ?_
      rw [← Finset.mul_sum, Finset.sum_biUnion hdisjQ]
    have hdiff : (∑' m, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) t m) -
        ∑ q₁ : Q, ∑ q₀ : Q, algebraMap ℂ A (C i₁ q₁ * C i₀ q₀) *
          ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) mQ =
        ((∑' m, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) t m) -
          ∑ m ∈ SI, termI (DI (toLex (l₀, i₁)) (DI (toLex (k₀, i₀)) fI)) t m) -
        ∑ q₁ : Q, ∑ q₀ : Q, algebraMap ℂ A (C i₁ q₁ * C i₀ q₀) *
          ((∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) mQ) -
            ∑ mQ ∈ SQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k₀, q₀)) fQ)) (Φ t) mQ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← hfin_eq]
      abel
    rw [hdiff]
    refine J.sub_mem ((hsum2_pkg t ht (toLex (l₀, i₁)) (toLex (k₀, i₀))).2.1 J hJtwo hJhom hJopen SI hSI_sub)
      (J.sum_mem fun q₁ _ => J.sum_mem fun q₀ _ => J.mul_mem_left _
        (hQ_tail _ (Φ t) ((hQ8 (Φ t) hu).2.2.1 (toLex (k₀, q₀)) (toLex (l₀, q₁))) J hJopen SQ (hSQ_sub q₁ q₀)))
  -- Operators `gradient`, `graph`, `second`, `hessTerm`, `tangent`, `solutionTerm`, `M`
  let resI (g : (ℕ ×ₗ I) → A) : ℤ → I → A := fun n b =>
    if n < 0 then
      let k := (-n - 1).toNat
      ∑ a : I, algebraMap ℂ A (dualI (Pi.single a 1) b) * (-1 : A) ^ (k + (degI a : ZMod 2).val) * g (toLex (k, a))
    else 0
  let resQ (g : (ℕ ×ₗ Q) → A) : ℤ → Q → A := fun n b =>
    if n < 0 then
      let k := (-n - 1).toNat
      ∑ a : Q, algebraMap ℂ A (dualQ (Pi.single a 1) b) * (-1 : A) ^ (k + (degQ a : ZMod 2).val) * g (toLex (k, a))
    else 0
  let gradI (t : ℤ → I → A) : ℤ → I → A := resI fun j => ∑' m, termI (DI j fI) t m
  let gradQ (u : ℤ → Q → A) : ℤ → Q → A := resQ fun j => ∑' m, termQ (DQ j fQ) u m
  let graphI (t : ℤ → I → A) : ℤ → I → A := (fun n a => unitI (n - 1) a) + t + gradI t
  let graphQ (u : ℤ → Q → A) : ℤ → Q → A := (fun n q => unitQ (n - 1) q) + u + gradQ u
  let secondI (t : ℤ → I → A) (l : ℕ ×ₗ I) : ℤ → I → A :=
    resI fun j => ∑' m, termI (DI l (DI j fI)) t m
  let secondQ (u : ℤ → Q → A) (l : ℕ ×ₗ Q) : ℤ → Q → A :=
    resQ fun j => ∑' m, termQ (DQ l (DQ j fQ)) u m
  let hessTermI (t v : ℤ → I → A) (n : ℤ) (a : I) (l : ℕ ×ₗ I) : A :=
    v (ofLex l).1 (ofLex l).2 * secondI t l n a
  let hessTermQ (u w : ℤ → Q → A) (n : ℤ) (q : Q) (l : ℕ ×ₗ Q) : A :=
    w (ofLex l).1 (ofLex l).2 * secondQ u l n q
  let tangentI (t v : ℤ → I → A) : ℤ → I → A := v + fun n a => ∑' l, hessTermI t v n a l
  let tangentQ (u w : ℤ → Q → A) : ℤ → Q → A := w + fun n q => ∑' l, hessTermQ u w n q l
  let solTermI (τ v : ℤ → I → A) (n : ℤ) (a : I) (l : ℕ ×ₗ I) : A :=
    v (ofLex l).1 (ofLex l).2 * secondI τ (toLex (0, (ofLex l).2)) (n - (ofLex l).1) a
  let solTermQ (τ w : ℤ → Q → A) (n : ℤ) (q : Q) (l : ℕ ×ₗ Q) : A :=
    w (ofLex l).1 (ofLex l).2 * secondQ τ (toLex (0, (ofLex l).2)) (n - (ofLex l).1) q
  let MI (τ v : ℤ → I → A) : ℤ → I → A := v + fun n a => ∑' l, solTermI τ v n a l
  let MQ (τ w : ℤ → Q → A) : ℤ → Q → A := w + fun n q => ∑' l, solTermQ τ w n q l
  -- Transfer of `gradI`, `graphI`, `secondI`
  have hΦ_grad : ∀ t ∈ dispI, Φ (gradI t) = gradQ (Φ t) := by
    intro t ht; funext n s
    dsimp only [Φ, gradI, gradQ, resI, resQ]
    split_ifs with hn
    · set k := (-n - 1).toNat
      have hterm : ∀ b : I, algebraMap ℂ A (C b s) *
          (∑ a : I, algebraMap ℂ A (dualI (Pi.single a 1) b) * (-1 : A) ^ (k + (degI a : ZMod 2).val) *
            ∑' m, termI (DI (toLex (k, a)) fI) t m) =
          ∑ q : Q, ∑ a : I, algebraMap ℂ A (C b s * dualI (Pi.single a 1) b * C a q) *
            (-1 : A) ^ (k + (degQ q : ZMod 2).val) * ∑' mQ, termQ (DQ (toLex (k, q)) fQ) (Φ t) mQ := by
        intro b
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [heval1_eq t ht k a, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hC0 : C a q = 0
        · simp [hC0]
        · rw [← hC_deg a q hC0]
          have hcomm1 := Algebra.commutes (C a q) ((-1 : A) ^ (k + (degQ q : ZMod 2).val))
          calc algebraMap ℂ A (C b s) * (algebraMap ℂ A (dualI (Pi.single a 1) b) *
                (-1 : A) ^ (k + (degQ q : ZMod 2).val) *
                (algebraMap ℂ A (C a q) * ∑' mQ, termQ (DQ (toLex (k, q)) fQ) (Φ t) mQ))
              = algebraMap ℂ A (C b s) * algebraMap ℂ A (dualI (Pi.single a 1) b) *
                ((-1 : A) ^ (k + (degQ q : ZMod 2).val) * algebraMap ℂ A (C a q)) *
                ∑' mQ, termQ (DQ (toLex (k, q)) fQ) (Φ t) mQ := by simp only [mul_assoc]
            _ = algebraMap ℂ A (C b s) * algebraMap ℂ A (dualI (Pi.single a 1) b) *
                (algebraMap ℂ A (C a q) * (-1 : A) ^ (k + (degQ q : ZMod 2).val)) *
                ∑' mQ, termQ (DQ (toLex (k, q)) fQ) (Φ t) mQ := by rw [← hcomm1]
            _ = _ := by simp only [map_mul, mul_assoc]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp_rw [← Finset.sum_mul, ← map_sum]
      rw [hdual_Q_from_I s q]
    · simp
  have hΦ_graph : ∀ t ∈ dispI, Φ (graphI t) = graphQ (Φ t) := fun t ht => by
    dsimp only [graphI, graphQ]
    rw [hΦ_add, hΦ_add, hΦ_z unitI, hΦ_unit', hΦ_grad t ht]
  have hΦ_second : ∀ t ∈ dispI, ∀ (l₀ : ℕ) (i₁ : I) (n : ℤ) (s : Q),
      Φ (secondI t (toLex (l₀, i₁))) n s =
        ∑ q₁ : Q, algebraMap ℂ A (C i₁ q₁) * secondQ (Φ t) (toLex (l₀, q₁)) n s := by
    intro t ht l₀ i₁ n s
    dsimp only [Φ, secondI, secondQ, resI, resQ]
    split_ifs with hn
    · set k := (-n - 1).toNat
      have hterm : ∀ b : I, algebraMap ℂ A (C b s) *
          (∑ a : I, algebraMap ℂ A (dualI (Pi.single a 1) b) * (-1 : A) ^ (k + (degI a : ZMod 2).val) *
            ∑' m, termI (DI (toLex (l₀, i₁)) (DI (toLex (k, a)) fI)) t m) =
          ∑ q₁ : Q, ∑ q₀ : Q, ∑ a : I,
            algebraMap ℂ A (C i₁ q₁ * (C b s * dualI (Pi.single a 1) b * C a q₀)) *
              (-1 : A) ^ (k + (degQ q₀ : ZMod 2).val) *
              ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k, q₀)) fQ)) (Φ t) mQ := by
        intro b
        rw [Finset.mul_sum]
        have hstep : ∀ a : I, algebraMap ℂ A (C b s) *
            (algebraMap ℂ A (dualI (Pi.single a 1) b) * (-1 : A) ^ (k + (degI a : ZMod 2).val) *
              ∑' m, termI (DI (toLex (l₀, i₁)) (DI (toLex (k, a)) fI)) t m) =
            ∑ q₁ : Q, ∑ q₀ : Q,
              algebraMap ℂ A (C i₁ q₁ * (C b s * dualI (Pi.single a 1) b * C a q₀)) *
                (-1 : A) ^ (k + (degQ q₀ : ZMod 2).val) *
                ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k, q₀)) fQ)) (Φ t) mQ := by
          intro a
          rw [heval2_eq t ht l₀ k i₁ a, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₀ _ => ?_
          by_cases hC0 : C a q₀ = 0
          · simp [hC0]
          · rw [← hC_deg a q₀ hC0]
            have hcomm1 := Algebra.commutes (C i₁ q₁ * C a q₀) ((-1 : A) ^ (k + (degQ q₀ : ZMod 2).val))
            have hsc : C b s * dualI (Pi.single a 1) b * (C i₁ q₁ * C a q₀) =
                C i₁ q₁ * (C b s * dualI (Pi.single a 1) b * C a q₀) := by ring
            calc algebraMap ℂ A (C b s) * (algebraMap ℂ A (dualI (Pi.single a 1) b) *
                  (-1 : A) ^ (k + (degQ q₀ : ZMod 2).val) *
                  (algebraMap ℂ A (C i₁ q₁ * C a q₀) *
                    ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k, q₀)) fQ)) (Φ t) mQ))
                = algebraMap ℂ A (C b s) * algebraMap ℂ A (dualI (Pi.single a 1) b) *
                  ((-1 : A) ^ (k + (degQ q₀ : ZMod 2).val) * algebraMap ℂ A (C i₁ q₁ * C a q₀)) *
                  ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k, q₀)) fQ)) (Φ t) mQ := by
                    simp only [mul_assoc]
              _ = algebraMap ℂ A (C b s) * algebraMap ℂ A (dualI (Pi.single a 1) b) *
                  (algebraMap ℂ A (C i₁ q₁ * C a q₀) * (-1 : A) ^ (k + (degQ q₀ : ZMod 2).val)) *
                  ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k, q₀)) fQ)) (Φ t) mQ := by
                    rw [← hcomm1]
              _ = algebraMap ℂ A (C b s * dualI (Pi.single a 1) b * (C i₁ q₁ * C a q₀)) *
                  (-1 : A) ^ (k + (degQ q₀ : ZMod 2).val) *
                  ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k, q₀)) fQ)) (Φ t) mQ := by
                    simp only [map_mul, mul_assoc]
              _ = _ := by rw [hsc]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_comm
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₀ _ => ?_
      have hsplit : ∀ b a : I,
          algebraMap ℂ A (C i₁ q₁ * (C b s * dualI (Pi.single a 1) b * C a q₀)) *
            (-1 : A) ^ (k + (degQ q₀ : ZMod 2).val) *
            ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k, q₀)) fQ)) (Φ t) mQ =
          algebraMap ℂ A (C i₁ q₁) *
            (algebraMap ℂ A (C b s * dualI (Pi.single a 1) b * C a q₀) *
              ((-1 : A) ^ (k + (degQ q₀ : ZMod 2).val) *
                ∑' mQ, termQ (DQ (toLex (l₀, q₁)) (DQ (toLex (k, q₀)) fQ)) (Φ t) mQ)) := by
        intro b a; rw [map_mul]; simp only [mul_assoc]
      simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, ← map_sum]
      rw [hdual_Q_from_I s q₀]
      simp only [mul_assoc]
      rfl
    · simp
  -- Weight of `secondI t (l₀, i₁) n b` -> summability of `hessTermI` and `solTermI`!
  have hsecondI_wt : ∀ t ∈ dispI, ∀ (l : ℕ ×ₗ I) (n : ℤ) (b : I),
      secondI t l n b ∈ grading ((degI (ofLex l).2 : ℤ) + 2 * ((ofLex l).1 : ℤ) - (degI b : ℤ) - 2 * n,
        (degI (ofLex l).2 : ZMod 2) - (degI b : ZMod 2)) := by
    intro t ht l n b
    dsimp only [secondI, resI]
    split_ifs with hn
    · refine sum_mem fun a _ => ?_
      by_cases hd0 : dualI (Pi.single a 1) b = 0
      · rw [hd0, map_zero, zero_mul, zero_mul]; exact zero_mem _
      · have hdegab := hc3 a b hd0
        have hdegabZ : (degI a : ℤ) + (degI b : ℤ) = 2 * (dim : ℤ) := by exact_mod_cast hdegab
        have hk_eq : ((-n - 1).toNat : ℤ) = -n - 1 := Int.toNat_of_nonneg (by omega)
        have h1 := SetLike.mul_mem_graded (hadm_scal (dualI (Pi.single a 1) b))
          (hneg1_mem0 ((-n - 1).toNat + (degI a : ZMod 2).val))
        have h2 := SetLike.mul_mem_graded h1 (hsum2_pkg t ht l (toLex ((-n - 1).toNat, a))).2.2
        dsimp only [ofLex_toLex] at h2
        have hdeg : ((0 : ℤ), (0 : ZMod 2)) + (0, 0) +
            (6 - 2 * (dim : ℤ) - (2 - (degI a : ℤ) - 2 * ((-n - 1).toNat : ℤ)) -
              (2 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ)),
              (degI a : ZMod 2) + (degI (ofLex l).2 : ZMod 2)) =
            ((degI (ofLex l).2 : ℤ) + 2 * ((ofLex l).1 : ℤ) - (degI b : ℤ) - 2 * n,
              (degI (ofLex l).2 : ZMod 2) - (degI b : ZMod 2)) := by
          rw [Prod.mk_add_mk, Prod.mk_add_mk]
          refine Prod.ext (by rw [hk_eq]; omega) ?_
          dsimp only
          have hab0 : (degI a : ZMod 2) + (degI b : ZMod 2) = 0 := by
            rw [← Nat.cast_add, hdegab, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul]
          rw [zero_add, zero_add, sub_eq_add_neg]
          have hneg : -(degI b : ZMod 2) = (degI a : ZMod 2) := by
            rw [eq_comm, ← sub_eq_zero, sub_neg_eq_add]; exact hab0
          rw [hneg, add_comm]
        rwa [hdeg] at h2
    · exact zero_mem _
  have hhess_pkg : ∀ t ∈ dispI, ∀ v ∈ PI, ∀ (n : ℤ) (b : I),
      Summable (hessTermI t v n b) ∧
      (∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        ∀ s : Finset (ℕ ×ₗ I), {l | hessTermI t v n b l ∉ J} ⊆ (s : Set _) →
          (∑' l, hessTermI t v n b l) - ∑ l ∈ s, hessTermI t v n b l ∈ J) := by
    intro t ht v ⟨⟨hfin, W, hW⟩, _⟩ n b
    let W' : Finset (ℤ × ZMod 2) := W.image fun w => (w.1 - (degI b : ℤ) - 2 * n, w.2 - (degI b : ZMod 2))
    have hwt : ∀ l : ℕ ×ₗ I, hessTermI t v n b l ∈ ⨆ w' ∈ W', grading w' := by
      intro l
      dsimp only [hessTermI]
      have hsec := hsecondI_wt t ht l n b
      let M : AddSubgroup A := ⨆ w' ∈ W', grading w'
      let L : AddSubgroup A :=
        { carrier := {x | x * secondI t l n b ∈ M}
          add_mem' := fun {x y} hx hy => show (x + y) * secondI t l n b ∈ M by
            rw [add_mul]; exact add_mem hx hy
          zero_mem' := show 0 * secondI t l n b ∈ M by rw [zero_mul]; exact zero_mem M
          neg_mem' := fun {x} hx => show (-x) * secondI t l n b ∈ M by
            rw [neg_mul]; exact neg_mem hx }
      have hle : (⨆ w ∈ W, grading (w.1 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ),
          w.2 - (degI (ofLex l).2 : ZMod 2))) ≤ L := by
        refine iSup₂_le fun w hw x hx => ?_
        change x * secondI t l n b ∈ M
        have hmul := SetLike.mul_mem_graded hx hsec
        have heq : (w.1 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ), w.2 - (degI (ofLex l).2 : ZMod 2)) +
            ((degI (ofLex l).2 : ℤ) + 2 * ((ofLex l).1 : ℤ) - (degI b : ℤ) - 2 * n,
              (degI (ofLex l).2 : ZMod 2) - (degI b : ZMod 2)) =
            (w.1 - (degI b : ℤ) - 2 * n, w.2 - (degI b : ZMod 2)) := by
          rw [Prod.mk_add_mk]
          refine Prod.ext (by ring) (by ring)
        rw [heq] at hmul
        exact le_iSup₂ (f := fun w' (_ : w' ∈ W') => grading w') _
          (Finset.mem_image_of_mem _ hw) hmul
      exact hle (hW (ofLex l).1 (ofLex l).2)
    have hfin_h : ∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        {l : ℕ ×ₗ I | hessTermI t v n b l ∉ J}.Finite := by
      intro J hJtwo _ hJopen
      have hK := hfin (J : Set A) (hJopen.mem_nhds J.zero_mem)
      refine (hK.preimage (f := fun l : ℕ ×ₗ I => ((fstI l : ℤ), sndI l)) fun l₁ _ l₂ _ h => by
        dsimp only at h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Equiv.injective ofLex (Prod.ext (Int.ofNat.inj h1) h2)).subset ?_
      intro l hl hvJ
      exact hl (htwo_right hJtwo _ hvJ)
    let r := cdf_summable_of_finite_outside_ideals hadm_basis hadm_complete W' (hessTermI t v n b) hwt hfin_h
    exact ⟨r.1, r.2.1⟩
  have hsol_pkg : ∀ τ ∈ primI, ∀ v ∈ PI, ∀ (n : ℤ) (b : I),
      Summable (solTermI τ v n b) ∧
      (∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        ∀ s : Finset (ℕ ×ₗ I), {l | solTermI τ v n b l ∉ J} ⊆ (s : Set _) →
          (∑' l, solTermI τ v n b l) - ∑ l ∈ s, solTermI τ v n b l ∈ J) := by
    intro τ hτ v ⟨⟨hfin, W, hW⟩, _⟩ n b
    let W' : Finset (ℤ × ZMod 2) := W.image fun w => (w.1 - (degI b : ℤ) - 2 * n, w.2 - (degI b : ZMod 2))
    have hwt : ∀ l : ℕ ×ₗ I, solTermI τ v n b l ∈ ⨆ w' ∈ W', grading w' := by
      intro l
      dsimp only [solTermI]
      have hsec := hsecondI_wt τ hτ.1 (toLex (0, (ofLex l).2)) (n - (ofLex l).1) b
      let M : AddSubgroup A := ⨆ w' ∈ W', grading w'
      let L : AddSubgroup A :=
        { carrier := {x | x * secondI τ (toLex (0, (ofLex l).2)) (n - (ofLex l).1) b ∈ M}
          add_mem' := fun {x y} hx hy =>
            show (x + y) * secondI τ (toLex (0, (ofLex l).2)) (n - (ofLex l).1) b ∈ M by
              rw [add_mul]; exact add_mem hx hy
          zero_mem' := show 0 * secondI τ (toLex (0, (ofLex l).2)) (n - (ofLex l).1) b ∈ M by
            rw [zero_mul]; exact zero_mem M
          neg_mem' := fun {x} hx =>
            show (-x) * secondI τ (toLex (0, (ofLex l).2)) (n - (ofLex l).1) b ∈ M by
              rw [neg_mul]; exact neg_mem hx }
      have hle : (⨆ w ∈ W, grading (w.1 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ),
          w.2 - (degI (ofLex l).2 : ZMod 2))) ≤ L := by
        refine iSup₂_le fun w hw x hx => ?_
        change x * secondI τ (toLex (0, (ofLex l).2)) (n - (ofLex l).1) b ∈ M
        have hmul := SetLike.mul_mem_graded hx hsec
        dsimp only [ofLex_toLex] at hmul
        have heq : (w.1 - (degI (ofLex l).2 : ℤ) - 2 * ((ofLex l).1 : ℤ), w.2 - (degI (ofLex l).2 : ZMod 2)) +
            ((degI (ofLex l).2 : ℤ) + 2 * ((0 : ℕ) : ℤ) - (degI b : ℤ) - 2 * (n - ((ofLex l).1 : ℤ)),
              (degI (ofLex l).2 : ZMod 2) - (degI b : ZMod 2)) =
            (w.1 - (degI b : ℤ) - 2 * n, w.2 - (degI b : ZMod 2)) := by
          rw [Prod.mk_add_mk]
          refine Prod.ext (by push_cast; ring) (by ring)
        rw [heq] at hmul
        exact le_iSup₂ (f := fun w' (_ : w' ∈ W') => grading w') _
          (Finset.mem_image_of_mem _ hw) hmul
      exact hle (hW (ofLex l).1 (ofLex l).2)
    have hfin_s : ∀ J : Ideal A, J.IsTwoSided → J.IsHomogeneous grading → IsOpen (J : Set A) →
        {l : ℕ ×ₗ I | solTermI τ v n b l ∉ J}.Finite := by
      intro J hJtwo _ hJopen
      have hK := hfin (J : Set A) (hJopen.mem_nhds J.zero_mem)
      refine (hK.preimage (f := fun l : ℕ ×ₗ I => ((fstI l : ℤ), sndI l)) fun l₁ _ l₂ _ h => by
        dsimp only at h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Equiv.injective ofLex (Prod.ext (Int.ofNat.inj h1) h2)).subset ?_
      intro l hl hvJ
      exact hl (htwo_right hJtwo _ hvJ)
    let r := cdf_summable_of_finite_outside_ideals hadm_basis hadm_complete W' (solTermI τ v n b) hwt hfin_s
    exact ⟨r.1, r.2.1⟩
  -- Transfer of `tangentI` and `MI` via `heq_of_sub_mem` + finite `S_N` truncation!
  have hQ_tail_idx : ∀ (g : (ℕ ×ₗ Q) → A), Summable g →
      ∀ J : Ideal A, IsOpen (J : Set A) →
        ∀ s : Finset (ℕ ×ₗ Q), {l | g l ∉ J} ⊆ (s : Set _) →
          (∑' l, g l) - ∑ l ∈ s, g l ∈ J := by
    intro g hsum J hJo s hs
    have hJc : IsClosed (J : Set A) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro x hx
      have hopen : IsOpen ((x + ·) '' (J : Set A)) := (Homeomorph.addLeft x).isOpenMap _ hJo
      refine Filter.mem_of_superset (hopen.mem_nhds ⟨0, J.zero_mem, add_zero x⟩) ?_
      rintro _ ⟨y, hy, rfl⟩ hxy
      exact hx (by simpa using J.sub_mem hxy hy)
    have htend := Filter.Tendsto.sub hsum.hasSum (tendsto_const_nhds (x := ∑ l ∈ s, g l))
    have hev : ∀ᶠ t : Finset _ in Filter.atTop, (∑ l ∈ t, g l) - ∑ l ∈ s, g l ∈ (J : Set A) := by
      rw [Filter.eventually_atTop]
      refine ⟨s, fun t hst => ?_⟩
      rw [sub_eq_of_eq_add (by rw [Finset.sum_sdiff hst] : ∑ l ∈ t, _ = ∑ l ∈ t \ s, _ + _)]
      refine J.sum_mem fun l hl => ?_
      by_contra hnot
      exact (Finset.mem_sdiff.mp hl).2 (hs hnot)
    exact hJc.mem_of_tendsto htend hev
  have hΦ_tangent : ∀ t ∈ dispI, ∀ v ∈ PI, Φ (tangentI t v) = tangentQ (Φ t) (Φ v) := by
    intro t ht v hv
    have hu : Φ t ∈ dispQ := (hΦ_disp t).mp ht
    have hΦv : Φ v ∈ PQ := (hΦ_P v).mp hv
    dsimp only [tangentI, tangentQ]
    rw [hΦ_add]
    congr 1
    funext n q'
    refine heq_of_sub_mem _ _ fun J hJtwo hJhom hJopen => ?_
    have hKI := hv.1.1 (J : Set A) (hJopen.mem_nhds J.zero_mem)
    have hKQ := hΦv.1.1 (J : Set A) (hJopen.mem_nhds J.zero_mem)
    let SN : Finset ℕ :=
      (hKI.toFinset.image fun p => p.1.toNat) ∪ (hKQ.toFinset.image fun p => p.1.toNat)
    let SI : Finset (ℕ ×ₗ I) := SN.biUnion fun k => Finset.univ.image fun i : I => toLex (k, i)
    let SQ : Finset (ℕ ×ₗ Q) := SN.biUnion fun k => Finset.univ.image fun q : Q => toLex (k, q)
    have hSI_sub : ∀ b : I, {l | hessTermI t v n b l ∉ J} ⊆ (SI : Set _) := fun b l hl => by
      have hvnot : v (fstI l) (sndI l) ∉ J := fun hvJ => hl (htwo_right hJtwo _ hvJ)
      simp only [Finset.mem_coe, SI, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fstI l, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨((fstI l : ℤ), sndI l), hKI.mem_toFinset.mpr hvnot, rfl⟩), sndI l, rfl⟩
    have hSQ_sub : {l | hessTermQ (Φ t) (Φ v) n q' l ∉ J} ⊆ (SQ : Set _) := fun l hl => by
      have hvnot : Φ v (fstQ l) (sndQ l) ∉ J := fun hvJ => hl (htwo_right hJtwo _ hvJ)
      simp only [Finset.mem_coe, SQ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fstQ l, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨((fstQ l : ℤ), sndQ l), hKQ.mem_toFinset.mpr hvnot, rfl⟩), sndQ l, rfl⟩
    have hdisjI : Set.PairwiseDisjoint (SN : Set ℕ) (fun k => Finset.univ.image fun i : I => toLex (k, i)) :=
      fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun l h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, heq⟩
        exact hne (congrArg fstI heq).symm
    have hdisjQ : Set.PairwiseDisjoint (SN : Set ℕ) (fun k => Finset.univ.image fun q : Q => toLex (k, q)) :=
      fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun l h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨q₂, _, heq⟩
        exact hne (congrArg fstQ heq).symm
    have hfin_eq : ∑ b : I, algebraMap ℂ A (C b q') * ∑ l ∈ SI, hessTermI t v n b l =
        ∑ lQ ∈ SQ, hessTermQ (Φ t) (Φ v) n q' lQ := by
      dsimp only [SI, SQ]
      simp_rw [Finset.sum_biUnion hdisjI, Finset.sum_biUnion hdisjQ]
      have himgI : ∀ (b : I) (k : ℕ), ∑ l ∈ Finset.univ.image (fun i : I => toLex (k, i)),
          hessTermI t v n b l = ∑ i : I, v k i * secondI t (toLex (k, i)) n b := fun b k => by
        rw [Finset.sum_image]
        · rfl
        · intro i₁ _ i₂ _ h; exact congrArg sndI h
      have himgQ : ∀ k : ℕ, ∑ l ∈ Finset.univ.image (fun q : Q => toLex (k, q)),
          hessTermQ (Φ t) (Φ v) n q' l = ∑ q : Q, Φ v k q * secondQ (Φ t) (toLex (k, q)) n q' := fun k => by
        rw [Finset.sum_image]
        · rfl
        · intro q₁ _ q₂ _ h; exact congrArg sndQ h
      simp_rw [himgI, himgQ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ i : I, ∑ b : I, algebraMap ℂ A (C b q') * (v k i * secondI t (toLex (k, i)) n b) =
          v k i * ∑ q : Q, algebraMap ℂ A (C i q) * secondQ (Φ t) (toLex (k, q)) n q' := fun i => by
        rw [← hΦ_second t ht k i n q']
        dsimp only [Φ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, Algebra.commutes (C b q') (v k i), mul_assoc]
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [Φ]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Algebra.commutes (C i q) (v k i)]
    have hdiff : (∑ b : I, algebraMap ℂ A (C b q') * ∑' l, hessTermI t v n b l) -
        ∑' lQ, hessTermQ (Φ t) (Φ v) n q' lQ =
        (∑ b : I, algebraMap ℂ A (C b q') * ((∑' l, hessTermI t v n b l) - ∑ l ∈ SI, hessTermI t v n b l)) -
        ((∑' lQ, hessTermQ (Φ t) (Φ v) n q' lQ) - ∑ lQ ∈ SQ, hessTermQ (Φ t) (Φ v) n q' lQ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hfin_eq]
      abel
    change (∑ b : I, algebraMap ℂ A (C b q') * ∑' l, hessTermI t v n b l) -
      ∑' lQ, hessTermQ (Φ t) (Φ v) n q' lQ ∈ J
    rw [hdiff]
    refine J.sub_mem (J.sum_mem fun b _ => J.mul_mem_left _
      ((hhess_pkg t ht v hv n b).2 J hJtwo hJhom hJopen SI (hSI_sub b)))
      (hQ_tail_idx _ (((hQ8 (Φ t) hu).2.2.2.2.2 (Φ v) hΦv).1 n q') J hJopen SQ hSQ_sub)
  have hΦ_M : ∀ τ ∈ primI, ∀ v ∈ PI, Φ (MI τ v) = MQ (Φ τ) (Φ v) := by
    intro τ hτ v hv
    have hΦτ : Φ τ ∈ primQ := (hΦ_prim τ).mp hτ
    have hΦv : Φ v ∈ PQ := (hΦ_P v).mp hv
    dsimp only [MI, MQ]
    rw [hΦ_add]
    congr 1
    funext n q'
    refine heq_of_sub_mem _ _ fun J hJtwo hJhom hJopen => ?_
    have hKI := hv.1.1 (J : Set A) (hJopen.mem_nhds J.zero_mem)
    have hKQ := hΦv.1.1 (J : Set A) (hJopen.mem_nhds J.zero_mem)
    let SN : Finset ℕ :=
      (hKI.toFinset.image fun p => p.1.toNat) ∪ (hKQ.toFinset.image fun p => p.1.toNat)
    let SI : Finset (ℕ ×ₗ I) := SN.biUnion fun k => Finset.univ.image fun i : I => toLex (k, i)
    let SQ : Finset (ℕ ×ₗ Q) := SN.biUnion fun k => Finset.univ.image fun q : Q => toLex (k, q)
    have hSI_sub : ∀ b : I, {l | solTermI τ v n b l ∉ J} ⊆ (SI : Set _) := fun b l hl => by
      have hvnot : v (fstI l) (sndI l) ∉ J := fun hvJ => hl (htwo_right hJtwo _ hvJ)
      simp only [Finset.mem_coe, SI, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fstI l, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨((fstI l : ℤ), sndI l), hKI.mem_toFinset.mpr hvnot, rfl⟩), sndI l, rfl⟩
    have hSQ_sub : {l | solTermQ (Φ τ) (Φ v) n q' l ∉ J} ⊆ (SQ : Set _) := fun l hl => by
      have hvnot : Φ v (fstQ l) (sndQ l) ∉ J := fun hvJ => hl (htwo_right hJtwo _ hvJ)
      simp only [Finset.mem_coe, SQ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fstQ l, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨((fstQ l : ℤ), sndQ l), hKQ.mem_toFinset.mpr hvnot, rfl⟩), sndQ l, rfl⟩
    have hdisjI : Set.PairwiseDisjoint (SN : Set ℕ) (fun k => Finset.univ.image fun i : I => toLex (k, i)) :=
      fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun l h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨i₂, _, heq⟩
        exact hne (congrArg fstI heq).symm
    have hdisjQ : Set.PairwiseDisjoint (SN : Set ℕ) (fun k => Finset.univ.image fun q : Q => toLex (k, q)) :=
      fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun l h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨q₂, _, heq⟩
        exact hne (congrArg fstQ heq).symm
    have hfin_eq : ∑ b : I, algebraMap ℂ A (C b q') * ∑ l ∈ SI, solTermI τ v n b l =
        ∑ lQ ∈ SQ, solTermQ (Φ τ) (Φ v) n q' lQ := by
      dsimp only [SI, SQ]
      simp_rw [Finset.sum_biUnion hdisjI, Finset.sum_biUnion hdisjQ]
      have himgI : ∀ (b : I) (k : ℕ), ∑ l ∈ Finset.univ.image (fun i : I => toLex (k, i)),
          solTermI τ v n b l = ∑ i : I, v k i * secondI τ (toLex (0, i)) (n - k) b := fun b k => by
        rw [Finset.sum_image]
        · rfl
        · intro i₁ _ i₂ _ h; exact congrArg sndI h
      have himgQ : ∀ k : ℕ, ∑ l ∈ Finset.univ.image (fun q : Q => toLex (k, q)),
          solTermQ (Φ τ) (Φ v) n q' l = ∑ q : Q, Φ v k q * secondQ (Φ τ) (toLex (0, q)) (n - k) q' := fun k => by
        rw [Finset.sum_image]
        · rfl
        · intro q₁ _ q₂ _ h; exact congrArg sndQ h
      simp_rw [himgI, himgQ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ i : I, ∑ b : I, algebraMap ℂ A (C b q') * (v k i * secondI τ (toLex (0, i)) (n - k) b) =
          v k i * ∑ q : Q, algebraMap ℂ A (C i q) * secondQ (Φ τ) (toLex (0, q)) (n - k) q' := fun i => by
        rw [← hΦ_second τ hτ.1 0 i (n - k) q']
        dsimp only [Φ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, Algebra.commutes (C b q') (v k i), mul_assoc]
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [Φ]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Algebra.commutes (C i q) (v k i)]
    have hdiff : (∑ b : I, algebraMap ℂ A (C b q') * ∑' l, solTermI τ v n b l) -
        ∑' lQ, solTermQ (Φ τ) (Φ v) n q' lQ =
        (∑ b : I, algebraMap ℂ A (C b q') * ((∑' l, solTermI τ v n b l) - ∑ l ∈ SI, solTermI τ v n b l)) -
        ((∑' lQ, solTermQ (Φ τ) (Φ v) n q' lQ) - ∑ lQ ∈ SQ, solTermQ (Φ τ) (Φ v) n q' lQ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hfin_eq]
      abel
    change (∑ b : I, algebraMap ℂ A (C b q') * ∑' l, solTermI τ v n b l) -
      ∑' lQ, solTermQ (Φ τ) (Φ v) n q' lQ ∈ J
    rw [hdiff]
    refine J.sub_mem (J.sum_mem fun b _ => J.mul_mem_left _
      ((hsol_pkg τ hτ v hv n b).2 J hJtwo hJhom hJopen SI (hSI_sub b)))
      (hQ_tail_idx _ (((hQ9 (Φ τ) hΦτ).1 (Φ v) hΦv).1 n q') J hJopen SQ hSQ_sub)
  -- Assemble all 11 conjuncts!
  have hunitI_P : unitI ∈ PI := by
    refine ⟨⟨fun U hU => ?_, {(0, 0)}, fun n i => ?_⟩, ?_⟩
    · refine (Set.finite_singleton ((0 : ℤ), oneI)).subset fun ⟨n, i⟩ hni => ?_
      change (n, i) = (0, oneI)
      by_contra hne
      have h0 : unitI n i = 0 := by
        dsimp only [unitI]; split_ifs with h
        · exact (hne (Prod.ext h.1 h.2)).elim
        · rfl
      exact hni (h0 ▸ mem_of_mem_nhds hU)
    · exact le_iSup₂ (f := fun w (_ : w ∈ ({(0, 0)} : Finset _)) =>
        grading (w.1 - (degI i : ℤ) - 2 * n, w.2 - (degI i : ZMod 2)))
        (0, 0) (Finset.mem_singleton_self _) (hunitI_wt n i)
    · funext n i; dsimp only [posI, unitI]
      by_cases hn : n < 0 <;> simp [hn]
      intro h; omega
  refine ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, ?_, ?_, ?_, ?_⟩
  · -- Conjunct 8
    intro t ht
    have hu := (hΦ_disp t).mp ht
    have hq8 := hQ8 (Φ t) hu
    refine ⟨hsum0 t ht, fun j => (hsum1_pkg t ht j).1, fun j l => (hsum2_pkg t ht l j).1, ?_, ?_, ?_⟩
    · have hc := hΨ_comp (Φ (graphI t)) (hΦ_graph t ht ▸ hq8.2.2.2.1)
      rw [hΨΦ] at hc
      exact hc
    · have hw := hΨ_wt (2, 0) (Φ (graphI t)) (hΦ_graph t ht ▸ hq8.2.2.2.2.1)
      rw [hΨΦ] at hw
      exact hw
    · intro v hv
      have hΦv := (hΦ_P v).mp hv
      refine ⟨fun n b => (hhess_pkg t ht v hv n b).1, ?_⟩
      have hc := hΨ_comp (Φ (tangentI t v)) (hΦ_tangent t ht v hv ▸ (hq8.2.2.2.2.2 (Φ v) hΦv).2)
      rw [hΨΦ] at hc
      exact hc
  · -- Conjunct 9
    intro τ hτ
    have hΦτ := (hΦ_prim τ).mp hτ
    have hq9 := hQ9 (Φ τ) hΦτ
    refine ⟨fun v hv => ⟨fun n b => (hsol_pkg τ hτ v hv n b).1, ?_⟩, ?_, ?_⟩
    · have hc := hΨ_comp (Φ (MI τ v)) (hΦ_M τ hτ v hv ▸ (hq9.1 (Φ v) ((hΦ_P v).mp hv)).2)
      rw [hΨΦ] at hc
      exact hc
    · change (fun n a => MI τ unitI (n - 1) a) = graphI τ
      apply hΦ_inj
      rw [hΦ_z (MI τ unitI), hΦ_M τ hτ unitI hunitI_P, hΦ_unit', hΦ_graph τ hτ.1]
      exact hq9.2.1
    · intro v hv
      obtain ⟨wQ, hwQ, heq⟩ := hq9.2.2 (Φ v) ((hΦ_P v).mp hv)
      refine ⟨Ψ wQ, (hΦ_P (Ψ wQ)).mpr (by rwa [hΦΨ]), ?_⟩
      change (fun n a => MI τ v (n - 1) a) = MI τ (Ψ wQ)
      apply hΦ_inj
      rw [hΦ_z (MI τ v), hΦ_M τ hτ v hv, hΦ_M τ hτ (Ψ wQ) ((hΦ_P _).mpr (by rwa [hΦΨ])), hΦΨ]
      exact heq
  · -- Conjunct 10
    intro τ hτ v hv
    have hΦτ := (hΦ_prim τ).mp hτ
    have hΦv := (hΦ_units v).mp hv
    have hq10 := hQ10 (Φ τ) hΦτ (Φ v) hΦv
    let xI : ℤ → I → A := fun n a => MI τ v (n - 1) a
    let tI : ℤ → I → A := posI xI - fun n a => unitI (n - 1) a
    have hx_eq : Φ xI = (fun n q => MQ (Φ τ) (Φ v) (n - 1) q) := by
      dsimp only [xI]; rw [hΦ_z (MI τ v), hΦ_M τ hτ v hv.1]
    have ht_eq : Φ tI = posQ (fun n q => MQ (Φ τ) (Φ v) (n - 1) q) - fun n q => unitQ (n - 1) q := by
      dsimp only [tI]; rw [hΦ_sub, hΦ_pos', hx_eq, hΦ_z unitI, hΦ_unit']
    have ht_disp : tI ∈ dispI := (hΦ_disp _).mpr (ht_eq ▸ hq10.1)
    refine ⟨ht_disp, ?_, ?_⟩
    · change xI = graphI tI
      apply hΦ_inj
      rw [hx_eq, hΦ_graph _ ht_disp, ht_eq]
      exact hq10.2.1
    · change tangentI tI '' PI = MI τ '' PI
      have hq10_img : tangentQ (posQ (fun n q => MQ (Φ τ) (Φ v) (n - 1) q) -
          fun n q => unitQ (n - 1) q) '' PQ = MQ (Φ τ) '' PQ := hq10.2.2
      ext y
      constructor
      · rintro ⟨w, hwP, rfl⟩
        have hyQ : Φ (tangentI tI w) ∈ MQ (Φ τ) '' PQ := by
          rw [hΦ_tangent _ ht_disp w hwP, ht_eq, ← hq10_img]
          exact ⟨Φ w, (hΦ_P w).mp hwP, rfl⟩
        rcases hyQ with ⟨wQ, hwQP, heq⟩
        refine ⟨Ψ wQ, (hΦ_P _).mpr (by rwa [hΦΨ]), ?_⟩
        apply hΦ_inj
        rw [hΦ_M τ hτ (Ψ wQ) ((hΦ_P _).mpr (by rwa [hΦΨ])), hΦΨ]
        exact heq
      · rintro ⟨w, hwP, rfl⟩
        have hyQ : Φ (MI τ w) ∈ tangentQ (posQ (fun n q => MQ (Φ τ) (Φ v) (n - 1) q) -
            fun n q => unitQ (n - 1) q) '' PQ := by
          rw [hΦ_M τ hτ w hwP, hq10_img]
          exact ⟨Φ w, (hΦ_P w).mp hwP, rfl⟩
        rcases hyQ with ⟨wQ, hwQP, heq⟩
        refine ⟨Ψ wQ, (hΦ_P _).mpr (by rwa [hΦΨ]), ?_⟩
        apply hΦ_inj
        rw [hΦ_tangent _ ht_disp (Ψ wQ) ((hΦ_P _).mpr (by rwa [hΦΨ])), ht_eq, hΦΨ]
        exact heq
  · -- Conjunct 11
    intro t ht
    obtain ⟨⟨⟨τQ, hτQ⟩, ⟨vQ, hvQ⟩⟩, heqQ, huniqQ⟩ := hQ11 (Φ t) ((hΦ_disp t).mp ht)
    have hτI : Ψ τQ ∈ primI := (hΦ_prim _).mpr (by rwa [hΦΨ])
    have hvI : Ψ vQ ∈ unitsI := (hΦ_units _).mpr (by rwa [hΦΨ])
    refine ⟨(⟨Ψ τQ, hτI⟩, ⟨Ψ vQ, hvI⟩), ?_, ?_⟩
    · change graphI t = (fun n a => MI (Ψ τQ) (Ψ vQ) (n - 1) a)
      apply hΦ_inj
      rw [hΦ_graph t ht, hΦ_z (MI (Ψ τQ) (Ψ vQ)), hΦ_M _ hτI _ hvI.1, hΦΨ, hΦΨ]
      exact heqQ
    · rintro ⟨⟨τ, hτ⟩, ⟨v, hv⟩⟩ htv
      have htv' : graphI t = (fun n a => MI τ v (n - 1) a) := htv
      have hΦtv : graphQ (Φ t) = (fun n q => MQ (Φ τ) (Φ v) (n - 1) q) := by
        rw [← hΦ_graph t ht, htv', hΦ_z (MI τ v), hΦ_M τ hτ v hv.1]
      have hpair := huniqQ (⟨Φ τ, (hΦ_prim τ).mp hτ⟩, ⟨Φ v, (hΦ_units v).mp hv⟩) hΦtv
      have h1 : Φ τ = τQ := congrArg (fun p => p.1.1) hpair
      have h2 : Φ v = vQ := congrArg (fun p => p.2.1) hpair
      exact Prod.ext (Subtype.ext (hΦ_inj (by rw [h1, hΦΨ])))
        (Subtype.ext (hΦ_inj (by rw [h2, hΦΨ])))

open scoped Classical in
/-- The ordinary geometric potential in a complex frame satisfies the formal ruling. -/
@[blueprint "complex_descendant_formal_ruling"]
theorem complexDescendantFormalRuling (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (oneIndex : I) (_one : basis oneIndex = 1)
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c) :
    let X := ComplexPoint Y.over
    let H := OrdinaryCohomologyRing X ℂ
    let Δ := effectiveNumericalCurveClasses Y.structureMap
    let R : Type := ↥(novikovRing ℂ Y.over N A hA)
    letI : IsUniformAddGroup R := (novikovRing ℂ Y.over N A hA).toSubring.toAddSubgroup.isUniformAddGroup
    letI : IsTopologicalRing R := (novikovRing ℂ Y.over N A hA).toSubring.instIsTopologicalRing
    let grade := novikov_ring.actualNovikovGrading Y.over N
    let odd (a : I) := decide (degree a % 2 = 1)
    let J := ℕ ×ₗ I
    let F := complexOrdinaryNovikovPotential Y (fun j : J => basis j.2)
      Prod.fst (fun j => odd j.2) N A hA (fun j => degree j.2) (fun j => _homogeneous j.2)
    ∀ (dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
        (cor : Δ → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor →
      (∀ a b, (∑ c, B (basis b) (basis c) * dual (Pi.single a 1) c) =
        if b = a then 1 else 0) →
      ∃ g : SupercommutativeRing R,
      (∀ x : R, (grade '' Function.support (fun d => x.val.coeff d)).Finite) ∧
      (∀ (w : ℤ × ZMod 2) (x : R), x ∈ g.grading w ↔
        ∀ d, x.val.coeff d ≠ 0 → (grade d, (0 : ZMod 2)) = w) ∧
      (letI := g
       OrdinaryRulingOnFormalGerm oneIndex degree N dual F) := by
  intro X H Δ R grade odd J F dual B cor hInputs hdualI
  obtain ⟨M, qbasis, qOne, qdeg, C, Cinv, hqOne, hqHom, hCdeg, hCinv_deg,
    hCsum, _, hCCinv, hCinvC, hC_one, hCinv_one⟩ :=
    cdf_exists_homogeneous_rational_basis_with_unit Y N basis oneIndex _one degree _homogeneous
  obtain ⟨g, dualQ, _, hg_grade, hdualQ, hRulingQ⟩ :=
    ordinaryNovikovPotentialFormalRuling Y N A hA qbasis qOne hqOne qdeg hqHom
  let pairingQ (qa qb : Fin M) : ℂ := ((descendantCorrelators Y 3 (fun _ => 0)).2 0
    ![qbasis qa, qbasis qb, 1] : ℚ)
  let change : OrdinaryCohomologyRing X ℚ →+ H :=
    DirectSum.map (rationalToComplexCohomology (TopCat.of X))
  have hB_expand : ∀ b c : I, B (basis b) (basis c) =
      ∑ qb : Fin M, ∑ qc : Fin M, C b qb * C c qc * pairingQ qb qc := by
    intro b c
    rw [hCsum b, hCsum c, map_sum B, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun qb _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun qc _ => ?_
    rw [map_smul, smul_eq_mul, smul_eq_mul]
    have hBq := hInputs.1 (qbasis qb) (qbasis qc)
    change C b qb * (C c qc * B (change (qbasis qb)) (change (qbasis qc))) = _
    rw [hBq, mul_assoc]
  have hdual_rel := cdf_dual_basis_change_eq C Cinv hCCinv hCinvC
    pairingQ (fun qc qa => dualQ (Pi.single qa 1) qc) (fun c a => dual (Pi.single a 1) c)
    (fun qb qa => hdualQ qa qb)
    (fun b a => by
      have := hdualI a b
      simpa only [hB_expand] using this)
  have hpot_eq := cdf_complexOrdinaryNovikovPotential_eq_sum_rational Y N A hA
    basis degree _homogeneous qbasis qdeg hqHom C hCdeg hCsum
  refine ⟨g, fun x => novikovRing_finiteGradingImage ℂ Y.over N A hA x, hg_grade, ?_⟩
  let _ : IsUniformAddGroup ↥(novikovRing ℂ Y.over N A hA) :=
    (novikovRing ℂ Y.over N A hA).toSubring.toAddSubgroup.isUniformAddGroup
  let _ : IsTopologicalRing ↥(novikovRing ℂ Y.over N A hA) :=
    (novikovRing ℂ Y.over N A hA).toSubring.instIsTopologicalRing
  let _ : SupercommutativeRing ↥(novikovRing ℂ Y.over N A hA) := g
  rw [ordinaryRulingOnFormalGerm_iff] at hRulingQ ⊢
  refine ⟨hRulingQ.1, fun A' _ _ _ _ _ _ _ hadmA' f hf_grad => ?_⟩
  have hRulingQA' := hRulingQ.2 A' hadmA' f hf_grad
  have hfI_A' : ∀ m : (ℕ ×ₗ I) →₀ ℕ,
      f (F m) = ∑ mQ ∈ cdfPowerFiber (Fin M) (m.mapDomain fun j : ℕ ×ₗ I => (ofLex j).1),
        algebraMap ℂ A' (cdfTransCoeff C (fun a => decide (degree a % 2 = 1))
          (fun q => decide (qdeg q % 2 = 1)) m mQ) *
          f (ordinaryNovikovDescendantPotential Y N A hA (fun j : ℕ ×ₗ Fin M => qbasis j.2)
            Prod.fst (fun j => decide (qdeg j.2 % 2 = 1)) (fun j r h => by
              obtain ⟨c, hc⟩ := hqHom j.2
              have hr : r = qdeg j.2 := by
                by_contra hne; apply h; rw [hc]; exact DirectSum.of_eq_of_ne _ _ _ hne
              rw [hr]) mQ) := by
    intro m
    have h1 := congrArg f (hpot_eq m)
    rw [map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun mQ _ => ?_)
    rw [map_smul, Algebra.smul_def]
  exact cdf_transfer_ordinaryRulingAtCoefficients oneIndex qOne degree qdeg N C Cinv
    hCCinv hCinvC hCdeg hCinv_deg hC_one hCinv_one dual dualQ
    hdual_rel.1 hdual_rel.2 (fun m => f (F m)) _ hfI_A'
    hadmA'.1 hadmA'.2.1 hadmA'.2.2.1 hadmA'.2.2.2 hRulingQA'

end HodgeAtoms

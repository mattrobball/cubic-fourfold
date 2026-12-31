module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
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
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling.descendant_list_helpers.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.map_domain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators DirectSum TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

private def finsetOfCard (B : Type*) [Fintype B] [DecidableEq B] (n : ℕ) : Finset (B →₀ ℕ) :=
  (Finset.univ : Finset (Fin n → B)).image fun f => Multiset.toFinsupp (List.ofFn f : Multiset B)

open scoped Classical in
private def superTransition {A B : Type*} [LinearOrder A] [LinearOrder B]
    (oddA : A → Bool) (oddB : B → Bool) (M : A → B → ℂ)
    (v : A →₀ ℕ) (w : B →₀ ℕ) : ℂ :=
  if _ : v.toMultiset.card = w.toMultiset.card ∧
      (∀ a, oddA a = true → v a ≤ 1) ∧ (∀ b, oddB b = true → w b ≤ 1) then
    let u0 := w.toMultiset.sort (· ≤ ·)
    ∑ l ∈ v.toMultiset.toList.permutations.toFinset,
      (-1 : ℂ) ^ descendantOddInv oddA l * descendantListProdM M l u0
  else 0

open scoped Classical in
private def superSubst {A B : Type*} [Fintype A] [LinearOrder A] [Fintype B] [LinearOrder B]
    (εA : A → ZMod 2) (εB : B → ZMod 2) (M : A → B → ℂ)
    (g : {w : B →₀ ℕ // ∀ b, εB b = 1 → w b ≤ 1} → ℂ)
    (v : {v : A →₀ ℕ // ∀ a, εA a = 1 → v a ≤ 1}) : ℂ :=
  ∑ w ∈ finsetOfCard B v.val.toMultiset.card,
    if hw : ∀ b, εB b = 1 → w b ≤ 1 then
      superTransition (fun a => decide (εA a = 1)) (fun b => decide (εB b = 1)) M v.val w *
        g ⟨w, hw⟩
    else 0

private theorem exists_homogeneous_rational_basis_expansion
    (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c) :
    let X := ComplexPoint Y.over
    let Hq := OrdinaryCohomologyRing X ℚ
    let H := OrdinaryCohomologyRing X ℂ
    let change : Hq →+ H := DirectSum.map (rationalToComplexCohomology (TopCat.of X))
    ∃ (M : ℕ) (qbasis : Module.Basis (Fin M) ℚ Hq) (qdeg : Fin M → ℕ) (C : I → Fin M → ℂ),
      (∀ q, ∃ c, qbasis q = DirectSum.of _ (qdeg q) c) ∧
      (∀ i q, C i q ≠ 0 → qdeg q = degree i) ∧
      (∀ i, basis i = ∑ q : Fin M, C i q • change (qbasis q)) := by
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
  let S : Finset ℕ := Finset.univ.image degree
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
      have hmap : liftMap ((1 : ℂ) ⊗ₜ[ℚ] v) = (f v : ℂ) := by
        simp [liftMap]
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
  have hbPiece_exists : ∃ (dim : ℕ → ℕ) (_ : ∀ n : ℕ, Module.Basis (Fin (dim n)) ℚ (HqP n)), True :=
    ⟨fun n => Module.finrank ℚ (HqP n), fun n => letI := hFinDimHqP n; Module.finBasis ℚ (HqP n), trivial⟩
  obtain ⟨dim, bPiece, _⟩ := hbPiece_exists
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
      · intro k hk
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩
      · intro k₁ _ k₂ _ heq
        exact eq_of_heq (Sigma.mk.inj heq).2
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
  exact ⟨Fintype.card Q, qbasis, qdeg, C,
    fun q => ⟨bPiece (eFin.symm q).1.1 (eFin.symm q).2, hqbasis_apply q⟩,
    hCdeg, hCsum⟩

private theorem oddInv_swap_adj
    {α : Type*} [LinearOrder α] (odd : α → Bool)
    (l₁ l₂ : List α) (x y : α)
    (hne : odd x = true → odd y = true → x ≠ y) :
    (-1 : ℂ) ^ descendantOddInv odd (l₁ ++ y :: x :: l₂) =
      (if odd x && odd y then (-1 : ℂ) else 1) * (-1 : ℂ) ^ descendantOddInv odd (l₁ ++ x :: y :: l₂) := by
  have hcons : ∀ (a : α) (as : List α),
      descendantOddInv odd (a :: as) =
        (if odd a then as.countP (fun j => odd j && decide (j < a)) else 0) + descendantOddInv odd as := by
    intro a as
    simp only [descendantOddInv_cons, List.map_cons]
  induction l₁ with
  | nil =>
    simp only [List.nil_append, hcons]
    have hcnt : ∀ (a b : α),
        (a :: l₂).countP (fun j => odd j && decide (j < b)) =
          (if odd a && decide (a < b) then 1 else 0) +
            l₂.countP (fun j => odd j && decide (j < b)) := by
      intro a b
      rw [List.countP_cons]
      cases odd a && decide (a < b) <;> omega
    cases hx : odd x <;> cases hy : odd y
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Bool.and_self, one_mul]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Bool.false_and, one_mul, hcnt]
      simp [hx]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Bool.and_false, one_mul, hcnt]
      simp [hy]
    · simp only [↓reduceIte, Bool.and_self, hcnt, hx, hy, Bool.true_and]
      have hxy : x ≠ y := hne hx hy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have h1 : decide (x < y) = true := decide_eq_true hlt
        have h2 : decide (y < x) = false := decide_eq_false (not_lt.mpr (le_of_lt hlt))
        rw [h1, h2]
        simp only [↓reduceIte, Bool.false_eq_true, zero_add]
        have hexp :
            (1 + l₂.countP (fun j => odd j && decide (j < y))) +
              (l₂.countP (fun j => odd j && decide (j < x)) + descendantOddInv odd l₂) =
            (l₂.countP (fun j => odd j && decide (j < x)) +
              (l₂.countP (fun j => odd j && decide (j < y)) + descendantOddInv odd l₂)) + 1 := by omega
        rw [hexp, pow_succ, mul_comm _ (-1 : ℂ)]
      · have h1 : decide (x < y) = false := decide_eq_false (not_lt.mpr (le_of_lt hgt))
        have h2 : decide (y < x) = true := decide_eq_true hgt
        rw [h1, h2]
        simp only [↓reduceIte, Bool.false_eq_true, zero_add]
        have hexp :
            l₂.countP (fun j => odd j && decide (j < y)) +
              (l₂.countP (fun j => odd j && decide (j < x)) + descendantOddInv odd l₂) + 1 =
            (1 + l₂.countP (fun j => odd j && decide (j < x))) +
              (l₂.countP (fun j => odd j && decide (j < y)) + descendantOddInv odd l₂) := by omega
        rw [← hexp, pow_succ]
        ring
  | cons z zs ih =>
    simp only [List.cons_append, hcons] at ih ⊢
    have hperm : List.Perm (zs ++ y :: x :: l₂) (zs ++ x :: y :: l₂) :=
      List.Perm.append_left zs (List.Perm.swap x y l₂)
    have hcntEq : (zs ++ y :: x :: l₂).countP (fun j => odd j && decide (j < z)) =
        (zs ++ x :: y :: l₂).countP (fun j => odd j && decide (j < z)) :=
      hperm.countP_eq _
    rw [hcntEq, pow_add, pow_add, ih]
    ring

private theorem descendantBulkCoefficient_linearChange
    {I Q : Type*} [LinearOrder I] [Fintype Q] [LinearOrder Q]
    (oddI : I → Bool) (oddQ : Q → Bool) (C : I → Q → ℂ)
    (hC : ∀ i q, C i q ≠ 0 → oddQ q = oddI i)
    (m : I →₀ ℕ) (eval : ∀ n : ℕ, (Fin n → Q) → ℂ) :
    descendantBulkCoefficient oddI m (fun w =>
        ∑ f : Fin w.length → Q, (∏ r : Fin w.length, C (w.get r) (f r)) * eval w.length f) =
      ∑ mQ ∈ finsetOfCard Q m.toMultiset.card,
        superTransition oddI oddQ C m mQ *
          descendantBulkCoefficient oddQ mQ (fun u => eval u.length u.get) := by
  have hlistProdM_append : ∀ (l₁ l₂ : List I) (u₁ u₂ : List Q),
      l₁.length = u₁.length →
      descendantListProdM C (l₁ ++ l₂) (u₁ ++ u₂) = descendantListProdM C l₁ u₁ * descendantListProdM C l₂ u₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ u₁ u₂ hlen
      cases u₁ with
      | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
      | cons _ _ => simp at hlen
    | cons a as ih =>
      intro l₂ u₁ u₂ hlen
      cases u₁ with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.cons_append, descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil, ih l₂ bs u₂ hlen, mul_assoc]
  have hlistProdM_ofFn : ∀ (w : List I) (f : Fin w.length → Q),
      (∏ r : Fin w.length, C (w.get r) (f r)) = descendantListProdM C w (List.ofFn f) := by
    intro w
    induction w with
    | nil => intro f; simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
    | cons a as ih =>
      intro f
      change (∏ r : Fin (as.length + 1), C ((a :: as).get r) (f r)) =
        descendantListProdM C (a :: as) (List.ofFn f)
      rw [Fin.prod_univ_succ, List.ofFn_succ, descendantListProdM_cons_cons]
      congr 1
      exact ih (fun r => f r.succ)
  have hlistProdM_countP : ∀ (w : List I) (u : List Q),
      descendantListProdM C w u ≠ 0 → w.countP oddI = u.countP oddQ := by
    intro w
    induction w with
    | nil =>
      intro u hne
      cases u with
      | nil => rfl
      | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
    | cons a as ih =>
      intro u hne
      cases u with
      | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
      | cons b bs =>
        simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
        have h1 : C a b ≠ 0 := left_ne_zero_of_mul hne
        have h2 : descendantListProdM C as bs ≠ 0 := right_ne_zero_of_mul hne
        rw [List.countP_cons, List.countP_cons, hC a b h1, ih bs h2]
  have hoddInv_sorted : ∀ (u : List Q), u.Pairwise (· ≤ ·) → descendantOddInv oddQ u = 0 := by
    intro u hu
    induction u with
    | nil => simp [descendantOddInv_nil]
    | cons x xs ih =>
      rw [List.pairwise_cons] at hu
      have hcons : descendantOddInv oddQ (x :: xs) =
          (if oddQ x then xs.countP (fun j => oddQ j && decide (j < x)) else 0) + descendantOddInv oddQ xs := by
        simp only [descendantOddInv_cons, List.map_cons]
      rw [hcons, ih hu.2, add_zero]
      cases oddQ x
      · rfl
      · simp only [↓reduceIte, List.countP_eq_zero]
        intro y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
        intro _
        exact not_lt.mpr (hu.1 y hy)
  by_cases hforb : ∃ i ∈ m.support, oddI i = true ∧ 1 < m i
  · have hLHS : descendantBulkCoefficient oddI m (fun w =>
        ∑ f : Fin w.length → Q, (∏ r : Fin w.length, C (w.get r) (f r)) * eval w.length f) = 0 := by
      unfold descendantBulkCoefficient
      exact ite_eq_left_iff.mpr (fun h => (h hforb).elim)
    rw [hLHS]
    symm
    refine Finset.sum_eq_zero fun mQ _ => ?_
    obtain ⟨i, _, hodd, hgt⟩ := hforb
    have hnot : ¬ (∀ a, oddI a = true → m a ≤ 1) := fun h => not_le.mpr hgt (h i hodd)
    simp [superTransition, hnot]
  · have hm : ∀ i, oddI i = true → m i ≤ 1 := by
      intro i hodd
      by_contra hgt
      push Not at hgt
      have hi : i ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
      exact hforb ⟨i, hi, hodd, hgt⟩
    let letters := m.toMultiset.toList
    let n := letters.length
    have hn : n = m.toMultiset.card := Multiset.length_toList m.toMultiset
    let O := letters.countP oddI
    let Pm := letters.permutations.toFinset
    let K (u : List Q) : ℂ :=
      ∑ w ∈ Pm, (-1 : ℂ) ^ descendantOddInv oddI w * descendantListProdM C w u
    have hK_swap : ∀ (pref suf : List Q) (x y : Q),
        pref.length + 2 + suf.length = n →
        K (pref ++ y :: x :: suf) =
          (if oddQ x && oddQ y then (-1 : ℂ) else 1) * K (pref ++ x :: y :: suf) := by
      intro pref suf x y hlen
      let p := pref.length
      let swapAt (w : List I) : List I :=
        match w.drop p with
        | a :: b :: rest => w.take p ++ b :: a :: rest
        | _ => w
      have hswap_decomp : ∀ w ∈ Pm, ∃ (l₁ l₂ : List I) (a b : I),
          l₁.length = p ∧ w = l₁ ++ a :: b :: l₂ ∧ swapAt w = l₁ ++ b :: a :: l₂ := by
        intro w hw
        have hwPerm : List.Perm w letters := List.mem_permutations.mp (List.mem_toFinset.mp hw)
        have hwLen : w.length = n := hwPerm.length_eq
        have hdropLen : 2 ≤ (w.drop p).length := by
          rw [List.length_drop, hwLen]
          omega
        rcases hdrop : w.drop p with _ | ⟨a, _ | ⟨b, rest⟩⟩
        · simp [hdrop] at hdropLen
        · simp [hdrop] at hdropLen
        · refine ⟨w.take p, rest, a, b, ?_, ?_, ?_⟩
          · rw [List.length_take, hwLen]; omega
          · rw [← hdrop, List.take_append_drop]
          · simp [swapAt, hdrop]
      have hswap_mem : ∀ w ∈ Pm, swapAt w ∈ Pm := by
        intro w hw
        obtain ⟨l₁, l₂, a, b, _, hwEq, hswEq⟩ := hswap_decomp w hw
        rw [List.mem_toFinset, List.mem_permutations] at hw ⊢
        rw [hswEq]
        refine (List.Perm.append_left l₁ (List.Perm.swap a b l₂)).trans ?_
        rwa [← hwEq]
      have hswap_invol : ∀ w ∈ Pm, swapAt (swapAt w) = w := by
        intro w hw
        obtain ⟨l₁, l₂, a, b, hl₁, hwEq, hswEq⟩ := hswap_decomp w hw
        rw [hswEq, hwEq]
        have htake : (l₁ ++ b :: a :: l₂).take p = l₁ := by
          rw [← hl₁, List.take_left]
        have hdrop : (l₁ ++ b :: a :: l₂).drop p = b :: a :: l₂ := by
          rw [← hl₁, List.drop_left]
        simp [swapAt, htake, hdrop]
      dsimp only [K]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun w _ => swapAt w) hswap_mem ?_ ?_ ?_
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [← hswap_invol w₁ hw₁, ← hswap_invol w₂ hw₂, heq]
      · intro w hw
        exact ⟨swapAt w, hswap_mem w hw, hswap_invol w hw⟩
      · intro w hw
        obtain ⟨l₁, l₂, a, b, hl₁, hwEq, hswEq⟩ := hswap_decomp w hw
        rw [hswEq, hwEq]
        have hprodEq : descendantListProdM C (l₁ ++ b :: a :: l₂) (pref ++ x :: y :: suf) =
            descendantListProdM C (l₁ ++ a :: b :: l₂) (pref ++ y :: x :: suf) := by
          rw [hlistProdM_append l₁ _ pref _ hl₁, hlistProdM_append l₁ _ pref _ hl₁]
          simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
          ring
        rw [hprodEq]
        by_cases hp0 : descendantListProdM C (l₁ ++ a :: b :: l₂) (pref ++ y :: x :: suf) = 0
        · simp [hp0]
        · rw [hlistProdM_append l₁ _ pref _ hl₁] at hp0
          simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hp0
          have hCay : C a y ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hp0)
          have hCbx : C b x ≠ 0 :=
            left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul hp0))
          have hoy : oddQ y = oddI a := hC a y hCay
          have hox : oddQ x = oddI b := hC b x hCbx
          have habNe : oddI a = true → oddI b = true → a ≠ b := by
            intro hoa _ heq
            subst heq
            have hwPerm : List.Perm (l₁ ++ a :: a :: l₂) letters := by
              rw [← hwEq]
              exact List.mem_permutations.mp (List.mem_toFinset.mp hw)
            have hcnt : 2 ≤ letters.count a := by
              rw [← hwPerm.count_eq, List.count_append, List.count_cons_self, List.count_cons_self]
              omega
            have hmle := hm a hoa
            have hmCnt : m a = letters.count a := by
              rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
            omega
          have hsign := oddInv_swap_adj oddI l₁ l₂ a b habNe
          rw [hsign, hox, hoy]
          cases oddI a <;> cases oddI b <;> simp
    have hK_perm_zero : ∀ {u₁ u₂ : List Q}, List.Perm u₁ u₂ →
        ∀ pref : List Q, pref.length + u₁.length = n →
          (K (pref ++ u₁) = 0 ↔ K (pref ++ u₂) = 0) := by
      intro u₁ u₂ hperm
      induction hperm with
      | nil => intro _ _; rfl
      | cons z _ ih =>
        intro pref hlen
        simpa only [List.append_assoc, List.singleton_append] using
          ih (pref ++ [z]) (by
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega)
      | swap x y l =>
        intro pref hlen
        have hlen' : pref.length + 2 + l.length = n := by
          simp only [List.length_cons] at hlen; omega
        rw [hK_swap pref l x y hlen']
        cases oddQ x <;> cases oddQ y <;> simp
      | trans h₁ _ ih₁ ih₂ =>
        intro pref hlen
        exact (ih₁ pref hlen).trans (ih₂ pref (by rw [← h₁.length_eq]; exact hlen))
    have hK_perm_sign : ∀ {u₁ u₂ : List Q}, List.Perm u₁ u₂ →
        ∀ pref : List Q, pref.length + u₁.length = n →
          (∀ q, oddQ q = true → (pref ++ u₁).count q ≤ 1) →
          (-1 : ℂ) ^ descendantOddInv oddQ (pref ++ u₁) * K (pref ++ u₁) =
            (-1 : ℂ) ^ descendantOddInv oddQ (pref ++ u₂) * K (pref ++ u₂) := by
      intro u₁ u₂ hperm
      induction hperm with
      | nil => intro _ _ _; rfl
      | cons z _ ih =>
        intro pref hlen hnodup
        simpa only [List.append_assoc, List.singleton_append] using
          ih (pref ++ [z])
            (by
              simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
              omega)
            (by simpa only [List.append_assoc, List.singleton_append] using hnodup)
      | swap x y l =>
        intro pref hlen hnodup
        have hlen' : pref.length + 2 + l.length = n := by
          simp only [List.length_cons] at hlen; omega
        have hxy : oddQ x = true → oddQ y = true → x ≠ y := by
          intro hox _ heq
          subst heq
          have hle := hnodup x hox
          rw [List.count_append, List.count_cons_self, List.count_cons_self] at hle
          omega
        rw [hK_swap pref l x y hlen', oddInv_swap_adj oddQ pref l x y hxy]
        cases oddQ x <;> cases oddQ y <;> simp
      | trans h₁ _ ih₁ ih₂ =>
        intro pref hlen hnodup
        exact (ih₁ pref hlen hnodup).trans
          (ih₂ pref (by rw [← h₁.length_eq]; exact hlen) (fun q hq => by
            have hp := (List.Perm.append_left pref h₁).count_eq (a := q)
            rw [← hp]
            exact hnodup q hq))
    have hK_eval : ∀ (u : List Q) (hu : u.length = n),
        let mQ : Q →₀ ℕ := Multiset.toFinsupp (u : Multiset Q)
        K u = if ∀ q, oddQ q = true → mQ q ≤ 1 then
          (-1 : ℂ) ^ descendantOddInv oddQ u * superTransition oddI oddQ C m mQ
        else 0 := by
      intro u hu mQ
      have hmQ_card : mQ.toMultiset.card = n := by
        dsimp only [mQ]
        rw [Multiset.toFinsupp_toMultiset, Multiset.coe_card, hu]
      by_cases hadm : ∀ q, oddQ q = true → mQ q ≤ 1
      · rw [ite_eq_left_iff.mpr (fun h => (h hadm).elim)]
        let u0 := mQ.toMultiset.sort (· ≤ ·)
        have hperm : List.Perm u u0 := by
          rw [← Multiset.coe_eq_coe]
          dsimp only [u0, mQ]
          rw [Multiset.sort_eq, Multiset.toFinsupp_toMultiset]
        have hnodup : ∀ q, oddQ q = true → ([] ++ u).count q ≤ 1 := by
          intro q hq
          have hcnt : u.count q = mQ q := by
            dsimp only [mQ]
            rw [Multiset.toFinsupp_apply, Multiset.coe_count]
          simpa [hcnt] using hadm q hq
        have hsign := hK_perm_sign hperm [] (by simpa using hu) hnodup
        simp only [List.nil_append] at hsign
        have hu0Inv : descendantOddInv oddQ u0 = 0 := hoddInv_sorted u0 (Multiset.pairwise_sort _ _)
        rw [hu0Inv, pow_zero, one_mul] at hsign
        have hKeq : K u = (-1 : ℂ) ^ descendantOddInv oddQ u * K u0 := by
          calc K u = (-1 : ℂ) ^ descendantOddInv oddQ u * ((-1 : ℂ) ^ descendantOddInv oddQ u * K u) := by
                rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
                norm_num
            _ = (-1 : ℂ) ^ descendantOddInv oddQ u * K u0 := by rw [hsign]
        rw [hKeq]
        congr 1
        dsimp only [superTransition, K, Pm, letters, u0]
        split_ifs with hcond
        · rfl
        · exact (hcond ⟨hn.symm.trans hmQ_card.symm, hm, hadm⟩).elim
      · rw [ite_eq_right_iff.mpr (fun h => (hadm h).elim)]
        push Not at hadm
        obtain ⟨q, hqodd, hqgt⟩ := hadm
        have hqcnt : 2 ≤ u.count q := by
          have : mQ q = u.count q := by
            dsimp only [mQ]; rw [Multiset.toFinsupp_apply, Multiset.coe_count]
          omega
        have hmem1 : q ∈ u := List.count_pos_iff.mp (by omega)
        have hperm1 : List.Perm (q :: u.erase q) u := (List.perm_cons_erase hmem1).symm
        have hcnt1 : 1 ≤ (u.erase q).count q := by
          have h1 := hperm1.count_eq (a := q)
          rw [List.count_cons_self] at h1
          omega
        have hmem2 : q ∈ u.erase q := List.count_pos_iff.mp (by omega)
        have hperm2 : List.Perm (q :: q :: (u.erase q).erase q) u :=
          (List.Perm.cons q (List.perm_cons_erase hmem2).symm).trans hperm1
        have hK0 : K (q :: q :: (u.erase q).erase q) = 0 := by
          have hlen' : ([] : List Q).length + 2 + ((u.erase q).erase q).length = n := by
            have hl := hperm2.length_eq
            simp only [List.length_cons, hu] at hl
            simp only [List.length_nil]
            omega
          have hsw := hK_swap [] ((u.erase q).erase q) q q hlen'
          simp only [List.nil_append, hqodd, Bool.and_self, ↓reduceIte] at hsw
          have : (2 : ℂ) * K (q :: q :: (u.erase q).erase q) = 0 := by
            linear_combination hsw
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        have hiff := hK_perm_zero hperm2 [] (by rw [List.length_nil, zero_add, hperm2.length_eq, hu])
        simp only [List.nil_append] at hiff
        exact hiff.mp hK0
    have hLHS_step :
        descendantBulkCoefficient oddI m (fun w =>
          ∑ f : Fin w.length → Q, (∏ r : Fin w.length, C (w.get r) (f r)) * eval w.length f) =
        (((n.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (-1 : ℂ) ^ (O * (O - 1) / 2) *
          ∑ f : Fin n → Q, K (List.ofFn f) * eval n f := by
      unfold descendantBulkCoefficient
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h => (hforb h).elim)]
      simp only [Rat.smul_def]
      change (((n.factorial : ℚ)⁻¹ : ℚ) : ℂ) *
        ∑ w ∈ Pm,
          (((-1 : ℚ) ^ (O * (O - 1) / 2 + (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if oddI i then rest.countP (fun j => oddI j && decide (j < i)) else 0).sum) : ℚ) : ℂ) *
            ∑ f : Fin w.length → Q, (∏ r : Fin w.length, C (w.get r) (f r)) * eval w.length f = _
      rw [mul_assoc]
      congr 1
      have hbridge : ∀ (o : I → Bool) (w : List I),
      (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if o i then rest.countP (fun j => o j && decide (j < i)) else 0).sum =
        descendantOddInv o w := by
        intro o w
        induction w with
        | nil => simp [List.tails, descendantOddInv_nil]
        | cons a as ih =>
          rw [descendantOddInv_cons]
          simp [List.tails, ih]
      have hterm : ∀ w ∈ Pm,
          (((-1 : ℚ) ^ (O * (O - 1) / 2 + (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if oddI i then rest.countP (fun j => oddI j && decide (j < i)) else 0).sum) : ℚ) : ℂ) *
            (∑ f : Fin w.length → Q, (∏ r : Fin w.length, C (w.get r) (f r)) * eval w.length f) =
          (-1 : ℂ) ^ (O * (O - 1) / 2) *
            ∑ f : Fin n → Q, ((-1 : ℂ) ^ (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if oddI i then rest.countP (fun j => oddI j && decide (j < i)) else 0).sum * descendantListProdM C w (List.ofFn f)) * eval n f := by
        intro w hw
        have hwLen : w.length = n := (List.mem_permutations.mp (List.mem_toFinset.mp hw)).length_eq
        push_cast
        rw [pow_add, mul_assoc, Finset.mul_sum]
        congr 1
        have hsum_cast : ∀ {k : ℕ} (hk : w.length = k),
            (∑ f : Fin w.length → Q,
              (-1 : ℂ) ^ (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if oddI i then rest.countP (fun j => oddI j && decide (j < i)) else 0).sum * ((∏ r : Fin w.length, C (w.get r) (f r)) * eval w.length f)) =
            ∑ f : Fin k → Q, ((-1 : ℂ) ^ (w.tails.map fun tail => match tail with | [] => 0 | i :: rest => if oddI i then rest.countP (fun j => oddI j && decide (j < i)) else 0).sum * descendantListProdM C w (List.ofFn f)) * eval k f := by
          intro k hk
          subst hk
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hlistProdM_ofFn w f]
          ring
        exact hsum_cast hwLen
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_mul]
      simp only [hbridge]
      rfl
    rw [hLHS_step]
    have hmap : ∀ f ∈ (Finset.univ : Finset (Fin n → Q)),
        Multiset.toFinsupp (List.ofFn f : Multiset Q) ∈ finsetOfCard Q m.toMultiset.card := by
      intro f _
      rw [← hn]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ f)
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mQ hmQ => ?_
    have hmQ_card : mQ.toMultiset.card = n := by
      rw [← hn] at hmQ
      dsimp only [finsetOfCard] at hmQ
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hmQ
      rw [Multiset.toFinsupp_toMultiset, Multiset.coe_card, List.length_ofFn]
    have hmQ_len : mQ.toMultiset.toList.length = n := by
      rw [Multiset.length_toList, hmQ_card]
    by_cases hadmQ : ∀ q, oddQ q = true → mQ q ≤ 1
    · have hforbQ : ¬ ∃ q ∈ mQ.support, oddQ q = true ∧ 1 < mQ q := by
        rintro ⟨q, _, hq, hgt⟩
        exact not_le.mpr hgt (hadmQ q hq)
      by_cases hst0 : superTransition oddI oddQ C m mQ = 0
      · rw [hst0, zero_mul]
        have hzero : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Q =>
            Multiset.toFinsupp (List.ofFn f : Multiset Q) = mQ),
            K (List.ofFn f) * eval n f = 0 := by
          intro f hf
          have hfeq : Multiset.toFinsupp (List.ofFn f : Multiset Q) = mQ :=
            (Finset.mem_filter.mp hf).2
          have hKe := hK_eval (List.ofFn f) (List.length_ofFn ..)
          dsimp only at hKe
          rw [hfeq, ite_eq_left_iff.mpr (fun h => (h hadmQ).elim), hst0, mul_zero] at hKe
          rw [hKe, zero_mul]
        rw [Finset.sum_eq_zero hzero, mul_zero]
      · have hOeq : mQ.toMultiset.toList.countP oddQ = O := by
          dsimp only [superTransition] at hst0
          split_ifs at hst0 with hcond
          · have hex : ∃ w ∈ Pm, (-1 : ℂ) ^ descendantOddInv oddI w *
                descendantListProdM C w (mQ.toMultiset.sort (· ≤ ·)) ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hst0 (Finset.sum_eq_zero hall)
            obtain ⟨w, hw, hne⟩ := hex
            have hprodNe : descendantListProdM C w (mQ.toMultiset.sort (· ≤ ·)) ≠ 0 :=
              right_ne_zero_of_mul hne
            have hwPerm : List.Perm w letters := List.mem_permutations.mp (List.mem_toFinset.mp hw)
            have huPerm : List.Perm (mQ.toMultiset.sort (· ≤ ·)) mQ.toMultiset.toList := by
              rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_toList]
            rw [← huPerm.countP_eq, ← hlistProdM_countP w _ hprodNe, hwPerm.countP_eq]
          · exact (hcond ⟨hn.symm.trans hmQ_card.symm, hm, hadmQ⟩).elim
        unfold descendantBulkCoefficient
        dsimp only
        rw [ite_eq_right_iff.mpr (fun h => (hforbQ h).elim), hmQ_len, hOeq]
        simp only [Rat.smul_def]
        change (((n.factorial : ℚ)⁻¹ : ℚ) : ℂ) * (-1 : ℂ) ^ (O * (O - 1) / 2) *
          ∑ f ∈ Finset.univ.filter (fun f : Fin n → Q =>
            Multiset.toFinsupp (List.ofFn f : Multiset Q) = mQ), K (List.ofFn f) * eval n f =
          superTransition oddI oddQ C m mQ *
            ((((n.factorial : ℚ)⁻¹ : ℚ) : ℂ) *
              ∑ u ∈ mQ.toMultiset.toList.permutations.toFinset,
                (((-1 : ℚ) ^ (O * (O - 1) / 2 + (u.tails.map fun tail => match tail with | [] => 0 | i :: rest => if oddQ i then rest.countP (fun j => oddQ j && decide (j < i)) else 0).sum) : ℚ) : ℂ) * eval u.length u.get)
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        have heval_congr : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (g₁ : Fin n₁ → Q) (g₂ : Fin n₂ → Q),
            (∀ r : Fin n₁, g₁ r = g₂ (Fin.cast h r)) → eval n₁ g₁ = eval n₂ g₂ := by
          intro n₁ n₂ h g₁ g₂ hg
          subst h
          congr 1
          ext r
          exact hg r
        refine Finset.sum_bij (fun f _ => List.ofFn f) ?_ ?_ ?_ ?_
        · intro f hf
          rw [List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe, Multiset.coe_toList]
          exact Multiset.toFinsupp_eq_iff.mp (Finset.mem_filter.mp hf).2
        · intro f₁ _ f₂ _ heq
          exact List.ofFn_injective heq
        · intro u hu
          have huPerm : List.Perm u mQ.toMultiset.toList :=
            List.mem_permutations.mp (List.mem_toFinset.mp hu)
          have huLen : u.length = n := huPerm.length_eq.trans hmQ_len
          let f : Fin n → Q := fun r => u.get (Fin.cast huLen.symm r)
          have hofFn : List.ofFn f = u := by
            apply List.ext_get (by rw [List.length_ofFn, huLen])
            intro i hi₁ hi₂
            simp [f]
          refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hofFn⟩
          rw [hofFn, Multiset.toFinsupp_eq_iff, ← Multiset.coe_toList mQ.toMultiset,
            Multiset.coe_eq_coe]
          exact huPerm
        · intro f hf
          have hfeq : Multiset.toFinsupp (List.ofFn f : Multiset Q) = mQ :=
            (Finset.mem_filter.mp hf).2
          have hKe := hK_eval (List.ofFn f) (List.length_ofFn ..)
          dsimp only at hKe
          rw [hfeq, ite_eq_left_iff.mpr (fun h => (h hadmQ).elim)] at hKe
          rw [hKe]
          have hevalEq : eval (List.ofFn f).length (List.ofFn f).get = eval n f :=
            heval_congr (List.length_ofFn ..) (List.ofFn f).get f (fun r => by
              rw [List.get_ofFn])
          rw [hevalEq]
          have hbridge : ∀ (o : Q → Bool) (w : List Q),
              (w.tails.map fun tail =>
                match tail with
                | [] => 0
                | i :: rest => if o i then rest.countP (fun j => o j && decide (j < i)) else 0).sum =
                descendantOddInv o w := by
            intro o w
            induction w with
            | nil => simp [List.tails, descendantOddInv_nil]
            | cons a as ih =>
              rw [descendantOddInv_cons]
              simp [List.tails, ih]
          push_cast
          rw [pow_add, hbridge oddQ (List.ofFn f)]
          ring
    · have hst0 : superTransition oddI oddQ C m mQ = 0 := by
        simp [superTransition, hadmQ]
      rw [hst0, zero_mul]
      have hzero : ∀ f ∈ Finset.univ.filter (fun f : Fin n → Q =>
          Multiset.toFinsupp (List.ofFn f : Multiset Q) = mQ),
          K (List.ofFn f) * eval n f = 0 := by
        intro f hf
        have hfeq : Multiset.toFinsupp (List.ofFn f : Multiset Q) = mQ :=
          (Finset.mem_filter.mp hf).2
        have hKe := hK_eval (List.ofFn f) (List.length_ofFn ..)
        dsimp only at hKe
        rw [hfeq, ite_eq_right_iff.mpr (fun h => (hadmQ h).elim)] at hKe
        rw [hKe, zero_mul]
      rw [Finset.sum_eq_zero hzero, mul_zero]

private theorem coordinateShift_superSubst
    {A B : Type u} [Fintype A] [LinearOrder A] [Fintype B] [LinearOrder B]
    (εA : A → ZMod 2) (εB : B → ZMod 2) (M : A → B → ℂ)
    (hM : ∀ a b, M a b ≠ 0 → εB b = εA a)
    (a : A) (g : {w : B →₀ ℕ // ∀ b, εB b = 1 → w b ≤ 1} → ℂ)
    (v : {v : A →₀ ℕ // ∀ x, εA x = 1 → v x ≤ 1}) :
    coordinateShift εA a (superSubst εA εB M g) v =
      ∑ b : B, M a b * superSubst εA εB M (coordinateShift εB b g) v := by
  classical
  let oddA (x : A) : Bool := decide (εA x = 1)
  let oddB (y : B) : Bool := decide (εB y = 1)
  have hoddM : ∀ x y, M x y ≠ 0 → oddB y = oddA x := fun x y h => by
    simp [oddA, oddB, hM x y h]
  have hneg_one_pow : ∀ x y : ℕ, x % 2 = y % 2 → (-1 : ℂ) ^ x = (-1 : ℂ) ^ y := by
    intro x y h
    rw [← Nat.div_add_mod x 2, ← Nat.div_add_mod y 2, h, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  have hlistProdM_countP : ∀ (l : List A) (u : List B),
      descendantListProdM M l u ≠ 0 → l.countP oddA = u.countP oddB := by
    intro l
    induction l with
    | nil =>
      intro u hne
      cases u with
      | nil => rfl
      | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
    | cons x xs ih =>
      intro u hne
      cases u with
      | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
      | cons y ys =>
        simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
        rw [List.countP_cons, List.countP_cons, hoddM x y (left_ne_zero_of_mul hne),
          ih ys (right_ne_zero_of_mul hne)]
  have hlistProdM_take : ∀ (t : ℕ) (l : List A) (u : List B),
      descendantListProdM M l u ≠ 0 → descendantListProdM M (l.take t) (u.take t) ≠ 0 := by
    intro t
    induction t with
    | zero => intro l u _; simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
    | succ k ih =>
      intro l u hne
      cases l with
      | nil =>
        cases u with
        | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
        | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
      | cons x xs =>
        cases u with
        | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
        | cons y ys =>
          simp only [List.take_succ_cons, descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne ⊢
          exact mul_ne_zero (left_ne_zero_of_mul hne) (ih xs ys (right_ne_zero_of_mul hne))
  have hlistProdM_get : ∀ (t : ℕ) (l : List A) (u : List B) (hl : t < l.length) (hu : t < u.length),
      descendantListProdM M l u ≠ 0 → M (l.get ⟨t, hl⟩) (u.get ⟨t, hu⟩) ≠ 0 := by
    intro t
    induction t with
    | zero =>
      intro l u hl hu hne
      cases l with
      | nil => simp at hl
      | cons x xs =>
        cases u with
        | nil => simp at hu
        | cons y ys =>
          simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
          exact left_ne_zero_of_mul hne
    | succ k ih =>
      intro l u hl hu hne
      cases l with
      | nil => simp at hl
      | cons x xs =>
        cases u with
        | nil => simp at hu
        | cons y ys =>
          simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hne
          exact ih xs ys (Nat.lt_of_succ_lt_succ hl) (Nat.lt_of_succ_lt_succ hu)
            (right_ne_zero_of_mul hne)
  have hlistProdM_insertIdx : ∀ (u : List B) (l : List A) (t : ℕ) (ht : t < u.length),
      l.length + 1 = u.length →
      M a (u.get ⟨t, ht⟩) * descendantListProdM M l (u.eraseIdx t) =
        descendantListProdM M (l.insertIdx t a) u := by
    intro u
    induction u with
    | nil => intro _ _ ht _; simp at ht
    | cons b bs ih =>
      intro l t ht hlen
      cases t with
      | zero =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero,
          List.tail_cons, List.insertIdx_zero, descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
      | succ k =>
        cases l with
        | nil =>
          simp only [List.length_nil, List.length_cons] at hlen ht
          omega
        | cons x xs =>
          simp only [List.length_cons] at hlen ht
          have hk : k < bs.length := by omega
          have hlen' : xs.length + 1 = bs.length := by omega
          simp only [List.get_eq_getElem, List.getElem_cons_succ, List.eraseIdx_cons_succ,
            List.insertIdx_succ_cons, descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
          have hrec := ih xs k hk hlen'
          simp only [List.get_eq_getElem] at hrec
          rw [← hrec]
          ring
  have hcountP_sum : ∀ {α : Type u} [Fintype α] [DecidableEq α] (l : List α) (p : α → Bool),
      l.countP p = ∑ k : α, if p k then l.count k else 0 := by
    intro α _ _ l p
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.countP_cons, ih]
      have hterm : ∀ k : α,
          (if p k then (x :: xs).count k else 0) =
            (if k = x then (if p x then 1 else 0) else 0) + (if p k then xs.count k else 0) := by
        intro k
        rw [List.count_cons]
        by_cases hkx : k = x
        · subst hkx; simp; cases p k
          · simp
          · simp; omega
        · have hbeq : (x == k) = false := beq_false_of_ne (Ne.symm hkx)
          simp [hkx, hbeq]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases p x
      · simp
      · simp; omega
  have hzval : ∀ z : ZMod 2, z.val = if decide (z = 1) then 1 else 0 := by
    intro z
    fin_cases z <;> rfl
  have hexp_eq : ∀ {α : Type u} [Fintype α] [LinearOrder α] (ε : α → ZMod 2) (x : α)
      (m : α →₀ ℕ) (l : List α), List.Perm l m.toMultiset.toList →
      (ε x).val * (∑ k : α, if k < x then (ε k).val * m k else 0) =
        if decide (ε x = 1) then l.countP (fun k => decide (ε k = 1) && decide (k < x)) else 0 := by
    intro α _ _ ε x m l hperm
    rw [hzval (ε x)]
    by_cases hx : ε x = 1
    · simp only [hx, decide_true, ↓reduceIte, one_mul]
      rw [hcountP_sum l]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hcnt : l.count k = m k := by
        rw [hperm.count_eq, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
      rw [hcnt, hzval (ε k)]
      by_cases hk1 : ε k = 1 <;> by_cases hk2 : k < x <;> simp [hk1, hk2]
    · simp [hx]
  have hoddInv_insert : ∀ (p s : List A),
      descendantOddInv oddA (p ++ a :: s) = descendantOddInv oddA (p ++ s) +
        if oddA a then
          p.countP (fun x => oddA x && decide (a < x)) +
            s.countP (fun x => oddA x && decide (x < a))
        else 0 := by
    intro p s
    have hcons : ∀ (x : A) (xs : List A),
        descendantOddInv oddA (x :: xs) =
          (if oddA x then xs.countP (fun j => oddA j && decide (j < x)) else 0) +
            descendantOddInv oddA xs := fun x xs => by
      simp only [descendantOddInv_cons, List.map_cons]
    induction p with
    | nil =>
      simp only [List.nil_append, hcons, List.countP_nil, zero_add]
      omega
    | cons x xs ih =>
      simp only [List.cons_append, hcons, ih, List.countP_cons, List.countP_append]
      cases oddA x <;> cases oddA a <;> cases decide (a < x) <;> simp <;> omega
  have htake_count_eq_card : ∀ {α : Type u} [DecidableEq α] (W : List α) (x : α) (k : ℕ)
      (hk : k ≤ W.length),
      (W.take k).count x =
        (Finset.univ.filter (fun s : Fin W.length => s.val < k ∧ W.get s = x)).card := by
    intro α _ W x k
    induction k with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < W.length := Nat.lt_of_succ_le hm
      rw [List.take_succ_eq_append_getElem hm_lt, List.count_append, List.count_singleton,
        ih (Nat.le_of_lt hm_lt)]
      let S1 := Finset.univ.filter (fun s : Fin W.length => s.val < m ∧ W.get s = x)
      let S2 := Finset.univ.filter (fun s : Fin W.length => s.val < m + 1 ∧ W.get s = x)
      change S1.card + (if W[m] == x then 1 else 0) = S2.card
      by_cases hWa : W[m] = x
      · have hbeq : (W[m] == x) = true := beq_iff_eq.mpr hWa
        rw [hbeq]
        simp only [↓reduceIte]
        have hS2 : S2 = insert ⟨m, hm_lt⟩ S1 := by
          ext s
          simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, List.get_eq_getElem]
          constructor
          · rintro ⟨hlt, hget⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
            · exact Or.inr ⟨hlt', hget⟩
            · exact Or.inl heq
          · rintro (heq | ⟨hlt, hget⟩)
            · refine ⟨by omega, ?_⟩
              simp [heq, hWa]
            · exact ⟨Nat.lt_succ_of_lt hlt, hget⟩
        have hnotmem : (⟨m, hm_lt⟩ : Fin W.length) ∉ S1 := by
          simp [S1]
        rw [hS2, Finset.card_insert_of_notMem hnotmem]
      · have hbeq : (W[m] == x) = false := beq_false_of_ne hWa
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1
        ext s
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, List.get_eq_getElem]
        constructor
        · rintro ⟨hlt, hget⟩; exact ⟨Nat.lt_succ_of_lt hlt, hget⟩
        · rintro ⟨hlt, hget⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨hlt', hget⟩
          · exfalso
            have hs : s = ⟨m, hm_lt⟩ := Fin.ext heq
            subst hs
            exact hWa hget
  have hsort_eraseIdx : ∀ (w : B →₀ ℕ) (t : Fin (w.toMultiset.sort (· ≤ ·)).length),
      (w.toMultiset.sort (· ≤ ·)).eraseIdx t.val =
        (w - Finsupp.single ((w.toMultiset.sort (· ≤ ·)).get t) 1).toMultiset.sort (· ≤ ·) := by
    intro w t
    let u0 := w.toMultiset.sort (· ≤ ·)
    let b := u0.get t
    let w' := w - Finsupp.single b 1
    have hperm : List.Perm (u0.eraseIdx t.val) (w'.toMultiset.sort (· ≤ ·)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      ext y
      rw [Multiset.coe_count, Finsupp.count_toMultiset, Finsupp.tsub_apply, Finsupp.single_apply]
      have hdecomp : u0 = u0.take t.val ++ b :: u0.drop (t.val + 1) := by
        have h1 : u0.take t.val ++ u0.drop t.val = u0 := List.take_append_drop t.val u0
        have h2 : u0.drop t.val = b :: u0.drop (t.val + 1) := by
          rw [List.drop_eq_getElem_cons t.isLt]
          rfl
        rw [← h2, h1]
      have herase : u0.eraseIdx t.val = u0.take t.val ++ u0.drop (t.val + 1) :=
        List.eraseIdx_eq_take_drop_succ u0 t.val
      have hcntU0 : u0.count y = w y := by
        rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
      have hcntSplit : u0.count y = (u0.eraseIdx t.val).count y + (if b = y then 1 else 0) := by
        conv_lhs => rw [hdecomp]
        rw [herase, List.count_append, List.count_append, List.count_cons]
        by_cases hby : b = y
        · subst hby; simp; omega
        · have hbeq : (b == y) = false := beq_false_of_ne hby
          simp [hby, hbeq]
      omega
    exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
      (List.Pairwise.sublist (List.eraseIdx_sublist u0 t.val) (Multiset.pairwise_sort w.toMultiset (· ≤ ·)))
      (Multiset.pairwise_sort w'.toMultiset (· ≤ ·))
  -- Main setup
  let n := v.val.toMultiset.card
  let vplus : A →₀ ℕ := v.val + Finsupp.single a 1
  have hvplus_card : vplus.toMultiset.card = n + 1 := by
    dsimp only [vplus, n]
    rw [Finsupp.toMultiset_add, Multiset.card_add, Finsupp.toMultiset_single,
      Multiset.card_nsmul, Multiset.card_singleton, one_mul]
  let expA : ℕ := (εA a).val * ∑ k : A, if k < a then (εA k).val * v.val k else 0
  let expB (b : B) (w' : B →₀ ℕ) : ℕ :=
    (εB b).val * ∑ k : B, if k < b then (εB k).val * w' k else 0
  -- Rewrite LHS as a sum over `w ∈ finsetOfCard B (n + 1)`
  have hLHS : coordinateShift εA a (superSubst εA εB M g) v =
      ∑ w ∈ finsetOfCard B (n + 1),
        if hw : ∀ y, εB y = 1 → w y ≤ 1 then
          (if ∀ x, εA x = 1 → vplus x ≤ 1 then
            (-1 : ℂ) ^ expA * ((v.val a + 1 : ℕ) : ℂ) * superTransition oddA oddB M vplus w
          else 0) * g ⟨w, hw⟩
        else 0 := by
    rw [coordinateShift_apply]
    dsimp only
    split_ifs with hvplus_adm
    · dsimp only [superSubst]
      rw [hvplus_card, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hw
      · simp only [oddA, oddB, expA, vplus]
        ring
      · simp
    · symm
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with hw <;> simp
  -- Rewrite RHS as a sum over `w ∈ finsetOfCard B (n + 1)`
  have hmem_card : ∀ (k : ℕ) (w : B →₀ ℕ), w ∈ finsetOfCard B k ↔ w.toMultiset.card = k := by
    intro k w
    constructor
    · intro hw
      dsimp only [finsetOfCard] at hw
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hw
      rw [Multiset.toFinsupp_toMultiset, Multiset.coe_card, List.length_ofFn]
    · intro hcard
      dsimp only [finsetOfCard]
      have hlen : w.toMultiset.toList.length = k := (Multiset.length_toList _).trans hcard
      refine Finset.mem_image.mpr ⟨fun r => w.toMultiset.toList.get (Fin.cast hlen.symm r),
        Finset.mem_univ _, ?_⟩
      have hofFn : List.ofFn (fun r : Fin k => w.toMultiset.toList.get (Fin.cast hlen.symm r)) =
          w.toMultiset.toList := by
        apply List.ext_get (by rw [List.length_ofFn, hlen])
        intro i hi₁ hi₂
        rw [List.get_ofFn]
        rfl
      rw [hofFn, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
  have hRHS : (∑ b : B, M a b * superSubst εA εB M (coordinateShift εB b g) v) =
      ∑ w ∈ finsetOfCard B (n + 1),
        if hw : ∀ y, εB y = 1 → w y ≤ 1 then
          (∑ b ∈ w.support,
            M a b * superTransition oddA oddB M v.val (w - Finsupp.single b 1) *
              (-1 : ℂ) ^ expB b (w - Finsupp.single b 1) * ((w b : ℕ) : ℂ)) * g ⟨w, hw⟩
        else 0 := by
    let Pset : Finset (B × (B →₀ ℕ)) := (Finset.univ : Finset B) ×ˢ finsetOfCard B n
    have hstep1 : (∑ b : B, M a b * superSubst εA εB M (coordinateShift εB b g) v) =
        ∑ p ∈ Pset,
          M a p.1 *
            if hw' : ∀ y, εB y = 1 → p.2 y ≤ 1 then
              superTransition oddA oddB M v.val p.2 *
                if hw : ∀ y, εB y = 1 → ((p.2 + Finsupp.single p.1 (1 : ℕ) : B →₀ ℕ) y) ≤ 1 then
                  (-1 : ℂ) ^ expB p.1 p.2 * ((p.2 p.1 + 1 : ℕ) : ℂ) *
                    g ⟨p.2 + Finsupp.single p.1 (1 : ℕ), hw⟩
                else 0
            else 0 := by
      dsimp only [Pset]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [superSubst]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      by_cases hw' : ∀ y, εB y = 1 → w' y ≤ 1
      · rw [dite_eq_left_of_eq_true (eq_true hw'), dite_eq_left_of_eq_true (eq_true hw'),
          coordinateShift_apply]
      · rw [dite_eq_right_of_eq_false (eq_false hw'), dite_eq_right_of_eq_false (eq_false hw')]
    rw [hstep1]
    have hmaps : ∀ p ∈ Pset, p.2 + Finsupp.single p.1 1 ∈ finsetOfCard B (n + 1) := by
      intro p hp
      rw [hmem_card]
      have hcard : p.2.toMultiset.card = n := (hmem_card n p.2).mp (Finset.mem_product.mp hp).2
      rw [Finsupp.toMultiset_add, Multiset.card_add, Finsupp.toMultiset_single,
        Multiset.card_nsmul, Multiset.card_singleton, one_mul, hcard]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun w hwMem => ?_
    have hwCard : w.toMultiset.card = n + 1 := (hmem_card (n + 1) w).mp hwMem
    split_ifs with hw
    · rw [Finset.sum_mul]
      symm
      refine Finset.sum_bij (fun b _ => (b, w - Finsupp.single b 1)) ?_ ?_ ?_ ?_
      · intro b hb
        have hbpos : 0 < w b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
        have hadd : (w - Finsupp.single b 1) + Finsupp.single b 1 = w := by
          ext y
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hby : b = y
          · subst hby; simp; omega
          · simp [hby]
        have hcard' : (w - Finsupp.single b 1).toMultiset.card = n := by
          have h1 := congrArg (fun f : B →₀ ℕ => f.toMultiset.card) hadd
          rw [Finsupp.toMultiset_add, Multiset.card_add, Finsupp.toMultiset_single,
            Multiset.card_nsmul, Multiset.card_singleton, one_mul, hwCard] at h1
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ b,
          (hmem_card n _).mpr hcard'⟩, hadd⟩
      · intro b₁ _ b₂ _ heq
        exact congrArg Prod.fst heq
      · intro p hp
        obtain ⟨hpProd, hpAdd⟩ := Finset.mem_filter.mp hp
        have hwb : w p.1 = p.2 p.1 + 1 := by
          rw [← hpAdd, Finsupp.add_apply, Finsupp.single_eq_same]
        have hbSup : p.1 ∈ w.support := Finsupp.mem_support_iff.mpr (by omega)
        refine ⟨p.1, hbSup, ?_⟩
        exact Prod.ext rfl (by
          ext y
          rw [← hpAdd, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          omega)
      · intro b hb
        have hbpos : 0 < w b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
        let wb : B →₀ ℕ := w - Finsupp.single b 1
        have hadd : wb + Finsupp.single b 1 = w := by
          ext y
          dsimp only [wb]
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hby : b = y
          · subst hby; simp; omega
          · simp [hby]
        have hw' : ∀ y, εB y = 1 → wb y ≤ 1 := fun y hy => by
          have hle : wb y ≤ w y := by
            dsimp only [wb]; rw [Finsupp.tsub_apply]; exact Nat.sub_le _ _
          exact hle.trans (hw y hy)
        have hw_add : ∀ y, εB y = 1 → ((wb + Finsupp.single b (1 : ℕ) : B →₀ ℕ) y) ≤ 1 := by
          simpa only [hadd] using hw
        have hwb : wb b + 1 = w b := by
          dsimp only [wb]; rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        change M a b * superTransition oddA oddB M v.val wb * (-1 : ℂ) ^ expB b wb * ((w b : ℕ) : ℂ) *
            g ⟨w, hw⟩ =
          M a b * (if hw1 : ∀ y, εB y = 1 → wb y ≤ 1 then
            superTransition oddA oddB M v.val wb *
              if hw2 : ∀ y, εB y = 1 → ((wb + Finsupp.single b (1 : ℕ) : B →₀ ℕ) y) ≤ 1 then
                (-1 : ℂ) ^ expB b wb * ((wb b + 1 : ℕ) : ℂ) * g ⟨wb + Finsupp.single b (1 : ℕ), hw2⟩
              else 0
          else 0)
        rw [dite_eq_left_of_eq_true (eq_true hw'), dite_eq_left_of_eq_true (eq_true hw_add), hwb]
        have hgEq : g ⟨wb + Finsupp.single b 1, hw_add⟩ = g ⟨w, hw⟩ := by
          congr 1; exact Subtype.ext hadd
        rw [hgEq]
        ring
    · refine Finset.sum_eq_zero fun p hp => ?_
      have hpAdd : p.2 + Finsupp.single p.1 1 = w := (Finset.mem_filter.mp hp).2
      split_ifs with hw' hw_add
      · exfalso; apply hw; simpa only [hpAdd] using hw_add
      · simp
      · simp
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun w hwMem => ?_
  have hcoeff : ∀ hw : ∀ y, εB y = 1 → w y ≤ 1,
      (if ∀ x, εA x = 1 → vplus x ≤ 1 then
        (-1 : ℂ) ^ expA * ((v.val a + 1 : ℕ) : ℂ) * superTransition oddA oddB M vplus w
      else 0) =
      ∑ b ∈ w.support,
        M a b * superTransition oddA oddB M v.val (w - Finsupp.single b 1) *
          (-1 : ℂ) ^ expB b (w - Finsupp.single b 1) * ((w b : ℕ) : ℂ) := by
    intro hw
    -- Prove coefficient equality for fixed admissible `w` of card `n + 1`
    have hinsertIdx_eq : ∀ (l : List A) (t : ℕ), t ≤ l.length →
        l.insertIdx t a = l.take t ++ a :: l.drop t := by
      intro l
      induction l with
      | nil =>
        intro t ht
        have ht0 : t = 0 := by simp at ht; exact ht
        subst ht0; simp
      | cons x xs ih =>
        intro t ht
        cases t with
        | zero => simp
        | succ k =>
          simp only [List.length_cons] at ht
          simp only [List.insertIdx_succ_cons, List.take_succ_cons, List.drop_succ_cons,
            List.cons_append, ih k (by omega)]
    have hperm_vplus : List.Perm (a :: v.val.toMultiset.toList) vplus.toMultiset.toList := by
      rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
      ext x
      rw [Multiset.coe_count, List.count_cons, ← Multiset.coe_count, Multiset.coe_toList,
        Finsupp.count_toMultiset, Finsupp.count_toMultiset]
      dsimp only [vplus]
      rw [Finsupp.add_apply, Finsupp.single_apply]
      by_cases hax : a = x
      · subst hax; simp
      · have hbeq : (a == x) = false := beq_false_of_ne hax
        simp [hax, hbeq]
    have hwCard : w.toMultiset.card = n + 1 := (hmem_card (n + 1) w).mp hwMem
    let u0 := w.toMultiset.sort (· ≤ ·)
    have hu0Len : u0.length = n + 1 := by
      dsimp only [u0]
      rw [Multiset.length_sort, hwCard]
    have hu0Count : ∀ b : B, u0.count b = w b := fun b => by
      dsimp only [u0]
      rw [← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
    let Pv := v.val.toMultiset.toList.permutations.toFinset
    let Pvplus := vplus.toMultiset.toList.permutations.toFinset
    -- Rewrite RHS coefficient as a double sum over `(t : Fin u0.length, l ∈ Pv)`
    have hcoeffR_step1 :
        (∑ b ∈ w.support,
          M a b * superTransition oddA oddB M v.val (w - Finsupp.single b 1) *
            (-1 : ℂ) ^ expB b (w - Finsupp.single b 1) * ((w b : ℕ) : ℂ)) =
        ∑ p ∈ (Finset.univ : Finset (Fin u0.length)) ×ˢ Pv,
          (-1 : ℂ) ^ (descendantOddInv oddA p.2 + expB (u0.get p.1) (w - Finsupp.single (u0.get p.1) 1)) *
            descendantListProdM M (p.2.insertIdx p.1.val a) u0 := by
      have hfib : (∑ t : Fin u0.length,
            M a (u0.get t) * superTransition oddA oddB M v.val (w - Finsupp.single (u0.get t) 1) *
              (-1 : ℂ) ^ expB (u0.get t) (w - Finsupp.single (u0.get t) 1)) =
          ∑ b ∈ w.support,
            M a b * superTransition oddA oddB M v.val (w - Finsupp.single b 1) *
              (-1 : ℂ) ^ expB b (w - Finsupp.single b 1) * ((w b : ℕ) : ℂ) := by
        have hmapB : ∀ t ∈ (Finset.univ : Finset (Fin u0.length)), u0.get t ∈ w.support := by
          intro t _
          rw [Finsupp.mem_support_iff, ← hu0Count (u0.get t)]
          exact Nat.ne_of_gt (List.count_pos_iff.mpr (List.get_mem u0 t))
        rw [← Finset.sum_fiberwise_of_maps_to hmapB]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Fin u0.length => u0.get t = b),
            M a (u0.get t) * superTransition oddA oddB M v.val (w - Finsupp.single (u0.get t) 1) *
              (-1 : ℂ) ^ expB (u0.get t) (w - Finsupp.single (u0.get t) 1) =
            ∑ _t ∈ Finset.univ.filter (fun t : Fin u0.length => u0.get t = b),
              M a b * superTransition oddA oddB M v.val (w - Finsupp.single b 1) *
                (-1 : ℂ) ^ expB b (w - Finsupp.single b 1) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [(Finset.mem_filter.mp ht).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 2
        -- `(Finset.univ.filter (fun t => u0.get t = b)).card = w b`
        rw [← hu0Count b]
        have hfull := htake_count_eq_card u0 b u0.length le_rfl
        rw [List.take_length] at hfull
        rw [hfull]
        congr 1; ext s; simp
      rw [← hfib, Finset.sum_product]
      refine Finset.sum_congr rfl fun t _ => ?_
      let b := u0.get t
      let w' := w - Finsupp.single b 1
      have hw'Card : w'.toMultiset.card = n := by
        have h1 : (w'.toMultiset.sort (· ≤ ·)).length = (u0.eraseIdx t.val).length :=
          congrArg List.length (hsort_eraseIdx w t).symm
        rw [Multiset.length_sort, List.length_eraseIdx_of_lt t.isLt, hu0Len] at h1
        omega
      have hw'Adm : ∀ y, oddB y = true → w' y ≤ 1 := fun y hy => by
        have hy' : εB y = 1 := of_decide_eq_true hy
        have hle : w' y ≤ w y := by dsimp only [w']; rw [Finsupp.tsub_apply]; exact Nat.sub_le _ _
        exact hle.trans (hw y hy')
      have hvAdm : ∀ x, oddA x = true → v.val x ≤ 1 := fun x hx =>
        v.property x (of_decide_eq_true hx)
      have hst : superTransition oddA oddB M v.val w' =
          ∑ l ∈ Pv, (-1 : ℂ) ^ descendantOddInv oddA l * descendantListProdM M l (u0.eraseIdx t.val) := by
        dsimp only [superTransition]
        split_ifs with hcond
        · rw [hsort_eraseIdx w t]
        · exact (hcond ⟨hw'Card.symm, hvAdm, hw'Adm⟩).elim
      rw [hst, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hlLen : l.length + 1 = u0.length := by
        have hlPerm : List.Perm l v.val.toMultiset.toList :=
          List.mem_permutations.mp (List.mem_toFinset.mp hl)
        rw [hlPerm.length_eq, Multiset.length_toList, hu0Len]
      rw [← hlistProdM_insertIdx u0 l t.val t.isLt hlLen, pow_add]
      ring
    rw [hcoeffR_step1]
    -- Fiber over `W = l.insertIdx t.val a ∈ Pvplus`
    have hmapsW : ∀ p ∈ (Finset.univ : Finset (Fin u0.length)) ×ˢ Pv,
        p.2.insertIdx p.1.val a ∈ Pvplus := by
      intro p hp
      have hlPerm : List.Perm p.2 v.val.toMultiset.toList :=
        List.mem_permutations.mp (List.mem_toFinset.mp (Finset.mem_product.mp hp).2)
      have hlLen : p.2.length = n := hlPerm.length_eq.trans (Multiset.length_toList _)
      have hle : p.1.val ≤ p.2.length := by omega
      rw [List.mem_toFinset, List.mem_permutations]
      have h1 : List.Perm (p.2.insertIdx p.1.val a) (a :: p.2) := by
        rw [hinsertIdx_eq p.2 p.1.val hle]
        exact (List.perm_middle).trans (by rw [List.take_append_drop])
      exact h1.trans ((List.Perm.cons a hlPerm).trans hperm_vplus)
    rw [← Finset.sum_fiberwise_of_maps_to hmapsW]
    -- Evaluate each `W`-fiber
    have hfiberW : ∀ W ∈ Pvplus,
        (∑ p ∈ ((Finset.univ : Finset (Fin u0.length)) ×ˢ Pv).filter
            (fun p => p.2.insertIdx p.1.val a = W),
          (-1 : ℂ) ^ (descendantOddInv oddA p.2 + expB (u0.get p.1) (w - Finsupp.single (u0.get p.1) 1)) *
            descendantListProdM M (p.2.insertIdx p.1.val a) u0) =
        (if ∀ x, εA x = 1 → vplus x ≤ 1 then
          (-1 : ℂ) ^ expA * ((v.val a + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ descendantOddInv oddA W * descendantListProdM M W u0)
        else 0) := by
      intro W hW
      have hWPerm : List.Perm W vplus.toMultiset.toList :=
        List.mem_permutations.mp (List.mem_toFinset.mp hW)
      have hWLen : W.length = u0.length := by
        rw [hWPerm.length_eq, Multiset.length_toList, hvplus_card, hu0Len]
      have hWCount : W.count a = v.val a + 1 := by
        rw [hWPerm.count_eq, ← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
        dsimp only [vplus]
        rw [Finsupp.add_apply, Finsupp.single_eq_same]
      by_cases hprod0 : descendantListProdM M W u0 = 0
      · have hzero : ∀ p ∈ ((Finset.univ : Finset (Fin u0.length)) ×ˢ Pv).filter
            (fun p => p.2.insertIdx p.1.val a = W),
            (-1 : ℂ) ^ (descendantOddInv oddA p.2 + expB (u0.get p.1) (w - Finsupp.single (u0.get p.1) 1)) *
              descendantListProdM M (p.2.insertIdx p.1.val a) u0 = 0 := by
          intro p hp
          rw [(Finset.mem_filter.mp hp).2, hprod0, mul_zero]
        rw [Finset.sum_eq_zero hzero]
        split_ifs <;> simp [hprod0]
      · -- Biject the fiber with `TW := {t : Fin W.length | W.get t = a}`
        let TW : Finset (Fin W.length) := Finset.univ.filter (fun t : Fin W.length => W.get t = a)
        have hfib_bij :
            (∑ p ∈ ((Finset.univ : Finset (Fin u0.length)) ×ˢ Pv).filter
                (fun p => p.2.insertIdx p.1.val a = W),
              (-1 : ℂ) ^ (descendantOddInv oddA p.2 + expB (u0.get p.1) (w - Finsupp.single (u0.get p.1) 1)) *
                descendantListProdM M (p.2.insertIdx p.1.val a) u0) =
            ∑ t ∈ TW,
              ((-1 : ℂ) ^ (if oddA a then (W.take t.val).count a else 0)) *
                ((-1 : ℂ) ^ expA * ((-1 : ℂ) ^ descendantOddInv oddA W * descendantListProdM M W u0)) := by
          symm
          refine Finset.sum_bij (fun t _ => (Fin.cast hWLen t, W.eraseIdx t.val)) ?_ ?_ ?_ ?_
          · intro t ht
            have hWt : W.get t = a := (Finset.mem_filter.mp ht).2
            have hWdecomp : W = W.take t.val ++ a :: W.drop (t.val + 1) := by
              have h1 := List.take_append_drop t.val W
              have h2 : W.drop t.val = a :: W.drop (t.val + 1) := by
                rw [List.drop_eq_getElem_cons t.isLt]
                simpa [List.get_eq_getElem] using congrArg (· :: W.drop (t.val + 1)) hWt
              rw [← h2, h1]
            have herase : W.eraseIdx t.val = W.take t.val ++ W.drop (t.val + 1) :=
              List.eraseIdx_eq_take_drop_succ W t.val
            have hins : (W.eraseIdx t.val).insertIdx (Fin.cast hWLen t).val a = W := by
              have hle : t.val ≤ (W.eraseIdx t.val).length := by
                rw [List.length_eraseIdx_of_lt t.isLt]; omega
              simp only [Fin.val_cast]
              rw [hinsertIdx_eq _ t.val hle, herase, List.take_append_of_le_length
                (by rw [List.length_take]; omega), List.take_take, min_self,
                List.drop_append_of_le_length (by rw [List.length_take]; omega)]
              have hdropTake : (W.take t.val).drop t.val = [] := by
                rw [List.drop_eq_nil_iff, List.length_take]; omega
              rw [hdropTake, List.nil_append, ← hWdecomp]
            have heraseMem : W.eraseIdx t.val ∈ Pv := by
              rw [List.mem_toFinset, List.mem_permutations]
              have h1 : List.Perm (a :: W.eraseIdx t.val) W := by
                rw [herase]
                conv_rhs => rw [hWdecomp]
                exact List.perm_middle.symm
              exact (h1.trans (hWPerm.trans hperm_vplus.symm)).cons_inv
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, heraseMem⟩, hins⟩
          · intro t₁ _ t₂ _ heq
            exact Fin.cast_injective hWLen (congrArg Prod.fst heq)
          · intro p hp
            obtain ⟨hpProd, hpEq⟩ := Finset.mem_filter.mp hp
            let t : Fin W.length := Fin.cast hWLen.symm p.1
            have hlPerm : List.Perm p.2 v.val.toMultiset.toList :=
              List.mem_permutations.mp (List.mem_toFinset.mp (Finset.mem_product.mp hpProd).2)
            have hlLen : p.2.length = n := hlPerm.length_eq.trans (Multiset.length_toList _)
            have hle : p.1.val ≤ p.2.length := by omega
            have hWt : W.get t = a := by
              have hget : (p.2.insertIdx p.1.val a)[p.1.val]'(by
                  rw [hinsertIdx_eq _ _ hle, List.length_append, List.length_take, List.length_cons]
                  omega) = a := by
                have htakeLen : (p.2.take p.1.val).length = p.1.val := by
                  rw [List.length_take]; omega
                simp only [hinsertIdx_eq _ _ hle, List.getElem_append_right (le_of_eq htakeLen),
                  htakeLen, Nat.sub_self, List.getElem_cons_zero]
              simpa [t, List.get_eq_getElem, hpEq] using hget
            have hp2 : W.eraseIdx t.val = p.2 := by
              change W.eraseIdx p.1.val = p.2
              rw [← hpEq, List.eraseIdx_eq_take_drop_succ, hinsertIdx_eq _ _ hle]
              have htakeLen : (p.2.take p.1.val).length = p.1.val := by
                rw [List.length_take]; omega
              rw [List.take_append_of_le_length (le_of_eq htakeLen.symm), List.take_take, min_self,
                List.drop_append, htakeLen, Nat.add_sub_cancel_left]
              have hdrop1 : (p.2.take p.1.val).drop (p.1.val + 1) = [] :=
                List.drop_eq_nil_iff.mpr (by rw [htakeLen]; omega)
              rw [hdrop1, List.nil_append]
              exact List.take_append_drop p.1.val p.2
            refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWt⟩, ?_⟩
            exact Prod.ext (Fin.ext rfl) hp2
          · intro t ht
            have hWt : W.get t = a := (Finset.mem_filter.mp ht).2
            let tU : Fin u0.length := Fin.cast hWLen t
            have htval : tU.val = t.val := rfl
            have hWdecomp : W = W.take t.val ++ a :: W.drop (t.val + 1) := by
              have h1 := List.take_append_drop t.val W
              have h2 : W.drop t.val = a :: W.drop (t.val + 1) := by
                rw [List.drop_eq_getElem_cons t.isLt]
                simpa [List.get_eq_getElem] using congrArg (· :: W.drop (t.val + 1)) hWt
              rw [← h2, h1]
            have herase : W.eraseIdx t.val = W.take t.val ++ W.drop (t.val + 1) :=
              List.eraseIdx_eq_take_drop_succ W t.val
            have hins : (W.eraseIdx t.val).insertIdx tU.val a = W := by
              have hle : t.val ≤ (W.eraseIdx t.val).length := by
                rw [List.length_eraseIdx_of_lt t.isLt]; omega
              rw [htval, hinsertIdx_eq _ t.val hle, herase, List.take_append_of_le_length
                (by rw [List.length_take]; omega), List.take_take, min_self,
                List.drop_append_of_le_length (by rw [List.length_take]; omega)]
              have hdropTake : (W.take t.val).drop t.val = [] := by
                rw [List.drop_eq_nil_iff, List.length_take]; omega
              rw [hdropTake, List.nil_append, ← hWdecomp]
            rw [hins]
            -- Compare signs
            have hMa : M a (u0.get tU) ≠ 0 := by
              have h := hlistProdM_get t.val W u0 t.isLt tU.isLt hprod0
              have hWte : W[t.val] = a := hWt
              simpa [List.get_eq_getElem, hWte, tU] using h
            have hoddB_eq : oddB (u0.get tU) = oddA a := hoddM a (u0.get tU) hMa
            -- Compute `expB (u0.get tU) (w - Finsupp.single (u0.get tU) 1)`
            have hexpB_val :
                expB (u0.get tU) (w - Finsupp.single (u0.get tU) 1) =
                  if oddA a then (W.take t.val).countP oddA else 0 := by
              let b := u0.get tU
              let w' := w - Finsupp.single b 1
              have hpermW' : List.Perm (u0.eraseIdx tU.val) w'.toMultiset.toList := by
                rw [hsort_eraseIdx w tU, ← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_toList]
              have h1 := hexp_eq εB b w' (u0.eraseIdx tU.val) hpermW'
              change expB b w' = _ at h1
              rw [h1]
              change (if oddB b then (u0.eraseIdx tU.val).countP
                (fun k => oddB k && decide (k < b)) else 0) = _
              rw [hoddB_eq]
              cases hodd : oddA a
              · rfl
              · simp only [↓reduceIte]
                have hoddB_b : oddB b = true := hoddB_eq.trans hodd
                have hεB_b : εB b = 1 := of_decide_eq_true hoddB_b
                have hwb1 : u0.count b ≤ 1 := by rw [hu0Count b]; exact hw b hεB_b
                have hu0_sorted : u0.Pairwise (· ≤ ·) := Multiset.pairwise_sort w.toMultiset (· ≤ ·)
                have heraseU : u0.eraseIdx tU.val = u0.take tU.val ++ u0.drop (tU.val + 1) :=
                  List.eraseIdx_eq_take_drop_succ u0 tU.val
                rw [heraseU, List.countP_append]
                have hdrop0 : (u0.drop (tU.val + 1)).countP (fun k => oddB k && decide (k < b)) = 0 := by
                  rw [List.countP_eq_zero]
                  intro y hy
                  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
                  intro _
                  -- `y` is in `u0.drop (tU.val + 1)`, so `b ≤ y`
                  have hdecompU : u0 = u0.take tU.val ++ b :: u0.drop (tU.val + 1) := by
                    have h1 := List.take_append_drop tU.val u0
                    have h2 : u0.drop tU.val = b :: u0.drop (tU.val + 1) := by
                      rw [List.drop_eq_getElem_cons tU.isLt]; rfl
                    rw [← h2, h1]
                  rw [hdecompU, List.pairwise_append, List.pairwise_cons] at hu0_sorted
                  exact not_lt.mpr (hu0_sorted.2.1.1 y hy)
                have htakeEq : (u0.take tU.val).countP (fun k => oddB k && decide (k < b)) =
                    (u0.take tU.val).countP oddB := by
                  refine List.countP_congr fun y hy => ?_
                  have hdecompU : u0 = u0.take tU.val ++ b :: u0.drop (tU.val + 1) := by
                    have h1 := List.take_append_drop tU.val u0
                    have h2 : u0.drop tU.val = b :: u0.drop (tU.val + 1) := by
                      rw [List.drop_eq_getElem_cons tU.isLt]; rfl
                    rw [← h2, h1]
                  have hle : y ≤ b := by
                    rw [hdecompU, List.pairwise_append] at hu0_sorted
                    exact hu0_sorted.2.2 y hy b List.mem_cons_self
                  have hne : y ≠ b := by
                    intro heq
                    rw [heq] at hy
                    have hcnt2 : 2 ≤ u0.count b := by
                      conv_rhs => rw [hdecompU]
                      rw [List.count_append, List.count_cons_self]
                      have hpos := List.count_pos_iff.mpr hy
                      omega
                    omega
                  have hlt : y < b := lt_of_le_of_ne hle hne
                  simp [hlt]
                rw [hdrop0, add_zero, htakeEq]
                have htakeProd := hlistProdM_take t.val W u0 hprod0
                exact (hlistProdM_countP _ _ htakeProd).symm
            -- Compute `expA` in terms of `W.eraseIdx t.val = W.take t.val ++ W.drop (t.val + 1)`
            have herasePerm : List.Perm (W.eraseIdx t.val) v.val.toMultiset.toList := by
              have h1 : List.Perm (a :: W.eraseIdx t.val) W := by
                rw [herase]
                conv_rhs => rw [hWdecomp]
                exact List.perm_middle.symm
              exact (h1.trans (hWPerm.trans hperm_vplus.symm)).cons_inv
            have hexpA_val : expA = if oddA a then
                (W.take t.val).countP (fun x => oddA x && decide (x < a)) +
                  (W.drop (t.val + 1)).countP (fun x => oddA x && decide (x < a)) else 0 := by
              have h1 := hexp_eq εA a v.val (W.eraseIdx t.val) herasePerm
              change expA = if oddA a then (W.eraseIdx t.val).countP
                (fun k => oddA k && decide (k < a)) else 0 at h1
              rw [h1, herase, List.countP_append]
            -- Compute `descendantOddInv oddA W` vs `descendantOddInv oddA (W.eraseIdx t.val)`
            have hoddInvW : descendantOddInv oddA W = descendantOddInv oddA (W.eraseIdx t.val) +
                if oddA a then
                  (W.take t.val).countP (fun x => oddA x && decide (a < x)) +
                    (W.drop (t.val + 1)).countP (fun x => oddA x && decide (x < a))
                else 0 := by
              conv_lhs => rw [hWdecomp]
              rw [herase, hoddInv_insert]
            -- Split `(W.take t.val).countP oddA` into `< a`, `= a`, `> a`
            have htrich : ∀ (L : List A), oddA a = true →
                L.countP oddA =
                  L.countP (fun x => oddA x && decide (x < a)) +
                  L.count a +
                  L.countP (fun x => oddA x && decide (a < x)) := by
              intro L hoddA
              induction L with
              | nil => simp
              | cons x xs ih =>
                rw [List.countP_cons, List.countP_cons, List.countP_cons, List.count_cons, ih]
                rcases lt_trichotomy x a with hlt | rfl | hgt
                · have hne : (x == a) = false := beq_false_of_ne (ne_of_lt hlt)
                  have hgt' : ¬ a < x := not_lt.mpr (le_of_lt hlt)
                  cases oddA x
                  · simp [hlt, hne, hgt']
                  · simp [hlt, hne, hgt']; omega
                · simp [hoddA]; omega
                · have hne : (x == a) = false := beq_false_of_ne (ne_of_gt hgt)
                  have hlt' : ¬ x < a := not_lt.mpr (le_of_lt hgt)
                  cases oddA x
                  · simp [hgt, hne, hlt']
                  · simp [hgt, hne, hlt']; omega
            have hsignEq :
                (-1 : ℂ) ^ (descendantOddInv oddA (W.eraseIdx t.val) +
                    expB (u0.get tU) (w - Finsupp.single (u0.get tU) 1)) =
                (-1 : ℂ) ^ (if oddA a then (W.take t.val).count a else 0) *
                  ((-1 : ℂ) ^ expA * (-1 : ℂ) ^ descendantOddInv oddA W) := by
              rw [← pow_add, ← pow_add]
              apply hneg_one_pow
              rw [hexpB_val, hexpA_val, hoddInvW]
              cases hodd : oddA a
              · simp
              · simp only [↓reduceIte]
                have htr := htrich (W.take t.val) hodd
                omega
            calc (-1 : ℂ) ^ (if oddA a then (W.take t.val).count a else 0) *
                  ((-1 : ℂ) ^ expA * ((-1 : ℂ) ^ descendantOddInv oddA W * descendantListProdM M W u0))
                = ((-1 : ℂ) ^ (if oddA a then (W.take t.val).count a else 0) *
                    ((-1 : ℂ) ^ expA * (-1 : ℂ) ^ descendantOddInv oddA W)) * descendantListProdM M W u0 := by ring
              _ = (-1 : ℂ) ^ (descendantOddInv oddA (W.eraseIdx t.val) +
                    expB (u0.get tU) (w - Finsupp.single (u0.get tU) 1)) * descendantListProdM M W u0 := by
                  rw [← hsignEq]
        rw [hfib_bij, ← Finset.sum_mul]
        have hTW_card : TW.card = v.val a + 1 := by
          have h1 := htake_count_eq_card W a W.length le_rfl
          rw [List.take_length, hWCount] at h1
          rw [h1]
          congr 1; ext s; simp [TW]
        by_cases hvplus_adm : ∀ x, εA x = 1 → vplus x ≤ 1
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hvplus_adm)]
          have hsum_ones : (∑ t ∈ TW, (-1 : ℂ) ^ (if oddA a then (W.take t.val).count a else 0)) =
              ((v.val a + 1 : ℕ) : ℂ) := by
            have hall0 : ∀ t ∈ TW,
                (-1 : ℂ) ^ (if oddA a then (W.take t.val).count a else 0) = 1 := by
              intro t ht
              cases hodd : oddA a
              · simp
              · simp only [↓reduceIte]
                have hεA : εA a = 1 := of_decide_eq_true hodd
                have hle1 : vplus a ≤ 1 := hvplus_adm a hεA
                have hva0 : v.val a = 0 := by
                  dsimp only [vplus] at hle1; rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle1; omega
                have hcnt0 : (W.take t.val).count a = 0 := by
                  have hle := htake_count_eq_card W a t.val (Nat.le_of_lt t.isLt)
                  rw [hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro s _ ⟨hlt, hWs⟩
                  have hcard1 : TW.card = 1 := by omega
                  have hsMem : s ∈ TW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWs⟩
                  have hEq : s = t := Finset.card_le_one.mp (le_of_eq hcard1) s hsMem t ht
                  omega
                simp [hcnt0]
            rw [Finset.sum_congr rfl hall0, Finset.sum_const, hTW_card, nsmul_eq_mul, mul_one]
          rw [hsum_ones]
          ring
        · simp only [hvplus_adm, ↓reduceIte]
          have hεA : εA a = 1 := by
            by_contra hne
            apply hvplus_adm
            intro x hx
            have hxa : x ≠ a := fun h => hne (h ▸ hx)
            dsimp only [vplus]
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxa, add_zero]
            exact v.property x hx
          have hoddA_a : oddA a = true := decide_eq_true hεA
          have hva1 : v.val a = 1 := by
            have hle := v.property a hεA
            have hgt : ¬ vplus a ≤ 1 := by
              intro hle'
              apply hvplus_adm
              intro x hx
              by_cases hxa : x = a
              · subst hxa; exact hle'
              · dsimp only [vplus]
                rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hxa, add_zero]
                exact v.property x hx
            dsimp only [vplus] at hgt
            rw [Finsupp.add_apply, Finsupp.single_eq_same] at hgt
            omega
          have hcard2 : TW.card = 2 := by omega
          obtain ⟨t₁, t₂, hne, hTW_eq⟩ := Finset.card_eq_two.mp hcard2
          have hsum0 : (∑ t ∈ TW, (-1 : ℂ) ^ (if oddA a then (W.take t.val).count a else 0)) = 0 := by
            rw [hTW_eq, Finset.sum_pair hne]
            simp only [hoddA_a, ↓reduceIte]
            have hcnt_lt : ∀ t : Fin W.length,
                (W.take t.val).count a = (TW.filter (fun s => s < t)).card := by
              intro t
              rw [htake_count_eq_card W a t.val (Nat.le_of_lt t.isLt)]
              congr 1; ext s
              simp only [TW, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
              tauto
            rw [hcnt_lt t₁, hcnt_lt t₂, hTW_eq]
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hf1 : ({t₁, t₂} : Finset (Fin W.length)).filter (fun s => s < t₁) = ∅ := by
                ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false, not_and]
                rintro (rfl | rfl)
                · exact lt_irrefl _
                · exact not_lt.mpr (le_of_lt hlt)
              have hf2 : ({t₁, t₂} : Finset (Fin W.length)).filter (fun s => s < t₂) = {t₁} := by
                ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hs⟩
                  · rfl
                  · exact (lt_irrefl _ hs).elim
                · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
              rw [hf1, hf2]; norm_num
            · have hf1 : ({t₁, t₂} : Finset (Fin W.length)).filter (fun s => s < t₁) = {t₂} := by
                ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hs⟩
                  · exact (lt_irrefl _ hs).elim
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
              have hf2 : ({t₁, t₂} : Finset (Fin W.length)).filter (fun s => s < t₂) = ∅ := by
                ext s; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                  Finset.notMem_empty, iff_false, not_and]
                rintro (rfl | rfl)
                · exact not_lt.mpr (le_of_lt hgt)
                · exact lt_irrefl _
              rw [hf1, hf2]; norm_num
          rw [hsum0, zero_mul]
    rw [Finset.sum_congr rfl hfiberW]
    by_cases hvplus_adm : ∀ x, εA x = 1 → vplus x ≤ 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hvplus_adm)]
      have hsum_eq : ∑ W ∈ Pvplus,
          (if ∀ x, εA x = 1 → vplus x ≤ 1 then
            (-1 : ℂ) ^ expA * ((v.val a + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ descendantOddInv oddA W * descendantListProdM M W u0)
          else 0) =
          ∑ W ∈ Pvplus,
            (-1 : ℂ) ^ expA * ((v.val a + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ descendantOddInv oddA W * descendantListProdM M W u0) :=
        Finset.sum_congr rfl fun W _ => ite_eq_left_of_eq_true _ _ (eq_true hvplus_adm)
      rw [hsum_eq, ← Finset.mul_sum]
      congr 1
      dsimp only [superTransition]
      split_ifs with hcond
      · rfl
      · exfalso
        exact hcond ⟨hvplus_card.trans hwCard.symm,
          fun x hx => hvplus_adm x (of_decide_eq_true hx),
          fun y hy => hw y (of_decide_eq_true hy)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hvplus_adm)]
      symm
      exact Finset.sum_eq_zero fun W _ => ite_eq_right_of_eq_false _ _ (eq_false hvplus_adm)
  by_cases hw : ∀ y, εB y = 1 → w y ≤ 1
  · rw [dite_eq_left_of_eq_true (eq_true hw), dite_eq_left_of_eq_true (eq_true hw), hcoeff hw]
  · rw [dite_eq_right_of_eq_false (eq_false hw), dite_eq_right_of_eq_false (eq_false hw)]

open scoped Classical in
/-- Primary Hessian columns compute the complex fundamental solution pairing.

The potential is Iritani's `Σ Q^d/n! ⟨t(-ψ), …, t(-ψ)⟩`, so its `(k, b)`
left shift carries `(-1)^k` from `(-ψ)^k` (the other insertions in the
two-shift word are primary). The explicit `(-1)^k` on the right cancels
that sign and gives the positive `ψ^k` coefficient in the expansion of
`b/(z - ψ)` used by `genusZeroFundamentalSolution`. -/
@[blueprint "complex_descendant_hessian_pairing"]
theorem complexDescendantHessianPairing (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) [SmoothOfRelativeDimension N Y.over.hom]
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {I : Type} [Fintype I] [LinearOrder I]
    (basis : Module.Basis I ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (oneIndex : I) (_one : basis oneIndex = 1)
    (degree : I → ℕ) (_homogeneous : ∀ i, ∃ c, basis i = DirectSum.of _ (degree i) c) :
    let X := ComplexPoint Y.over
    let H := OrdinaryCohomologyRing X ℂ
    let Δ := effectiveNumericalCurveClasses Y.structureMap
    let odd (a : I) := decide (degree a % 2 = 1)
    let J := ℕ ×ₗ I
    let F := complexOrdinaryNovikovPotential Y (fun j : J => basis j.2)
      Prod.fst (fun j => odd j.2) N A hA (fun j => degree j.2) (fun j => _homogeneous j.2)
    ∃ (dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)) (B : H ≃ₗ[ℂ] Module.Dual ℂ H)
        (cor : Δ → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor ∧
      (∀ a b, (∑ c, B (basis b) (basis c) * dual (Pi.single a 1) c) =
        if b = a then 1 else 0) ∧
      (∀ (d : Δ) (m : I →₀ ℕ) (a b : I) (k : ℕ),
        let L := Fin (k + 1) ×ₗ I
        let primary (i : I) : L := (0, i)
        let parity (j : L) : ZMod 2 := degree j.2
        let includeJet (j : L) : J := (j.1.val, j.2)
        let jet (v : {v : L →₀ ℕ // ∀ j, parity j = 1 → v j ≤ 1}) :=
          (F (Finsupp.mapDomain includeJet v.val)).val.coeff d
        let index := Finsupp.mapDomain primary m
        B (genusZeroFundamentalSolution B basis odd cor (basis a) (odd a) d m (k+1)) (basis b) =
          if h : ∀ j, parity j = 1 → index j ≤ 1 then
            (-1 : ℂ) ^ k * coordinateShift parity (primary a)
              (coordinateShift parity (Fin.last k, b) jet) ⟨index, h⟩ else 0) := by
  intro X H Δ odd J F
  obtain ⟨M, qbasis, qdeg, C, hqhomog, hCdeg, hCsum⟩ :=
    exists_homogeneous_rational_basis_expansion Y N basis degree _homogeneous
  let change : OrdinaryCohomologyRing X ℚ →+ H :=
    DirectSum.map (rationalToComplexCohomology (TopCat.of X))
  let qodd (q : Fin M) := decide (qdeg q % 2 = 1)
  obtain ⟨B, cor, hInputs, hHessQ⟩ :=
    ordinaryPrimaryHessianColumns Y qbasis qdeg hqhomog
  -- Construct `dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)` as inverse of the Gram matrix of `B` in `basis`.
  let G : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun v b => B (basis b) (basis.equivFun.symm v)
      map_add' := fun v w => by ext b; simp [map_add]
      map_smul' := fun r v => by ext b; simp [map_smul] }
  have hG_inj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hB0 : ∀ x : H, B x (basis.equivFun.symm v) = 0 := by
      intro x
      rw [← basis.sum_repr x, map_sum]
      simp only [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [map_smul, LinearMap.smul_apply]
      have hb : G v b = 0 := congrFun hv b
      simp [G] at hb
      simp [hb]
    ext i
    have hi : basis.coord i (basis.equivFun.symm v) = 0 := by
      have h := hB0 (B.symm (basis.coord i))
      rwa [B.apply_symm_apply] at h
    rw [Module.Basis.coord_apply, ← Module.Basis.equivFun_apply, basis.equivFun.apply_symm_apply]
      at hi
    exact hi
  let eG : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) :=
    LinearEquiv.ofBijective G ⟨hG_inj, LinearMap.injective_iff_surjective.mp hG_inj⟩
  let dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ) := eG.symm
  refine ⟨dual, B, cor, hInputs, ?_, ?_⟩
  · intro a b
    have hGdual : G (dual (Pi.single a (1 : ℂ))) b = (Pi.single a (1 : ℂ) : I → ℂ) b :=
      congrFun (eG.apply_symm_apply (Pi.single a (1 : ℂ))) b
    have hsum : G (dual (Pi.single a (1 : ℂ))) b =
        ∑ c, B (basis b) (basis c) * dual (Pi.single a (1 : ℂ)) c := by
      change B (basis b) (basis.equivFun.symm (dual (Pi.single a (1 : ℂ)))) = _
      rw [Module.Basis.equivFun_symm_apply, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [← hsum, hGdual, Pi.single_apply]
  · intro d m a b k L primary parity includeJet jet index
    -- Basic parity helpers
    have hzmod2_odd : ∀ n : ℕ, decide ((n : ZMod 2) = 1) = decide (n % 2 = 1) := by
      intro n
      have hiff : ((n : ZMod 2) = 1) ↔ (n % 2 = 1) := by
        rw [← ZMod.natCast_mod n 2]
        rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
        · simp [h0]
        · simp [h1]
      exact decide_eq_decide.mpr hiff
    have hmapDomain_apply_inj : ∀ {α β : Type} (f : α → β), Function.Injective f →
        ∀ (v : α →₀ ℕ) (x : α), Finsupp.mapDomain f v (f x) = v x := by
      intro α β f hf v x
      rw [Finsupp.mapDomain_apply, Finsupp.sum]
      by_cases hx : x ∈ v.support
      · rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hne
          exact Finsupp.single_eq_of_ne (fun h => hne (hf h.symm))
        · intro h; exact (h hx).elim
      · rw [Finsupp.notMem_support_iff.mp hx]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : y ≠ x := fun h => hx (h ▸ hy)
        exact Finsupp.single_eq_of_ne (fun h => hne (hf h.symm))
    have hparity_odd : ∀ j : L, decide (parity j = 1) = odd j.2 := fun j => hzmod2_odd (degree j.2)
    have hprimary_strict : StrictMono primary := fun i₁ i₂ h =>
      Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩)
    have hprimary_inj : Function.Injective primary := hprimary_strict.injective
    have hinclude_strict : StrictMono includeJet := fun j₁ j₂ h => by
      rcases Prod.Lex.lt_iff.mp h with h1 | ⟨h1, h2⟩
      · exact Prod.Lex.lt_iff.mpr (Or.inl h1)
      · exact Prod.Lex.lt_iff.mpr (Or.inr ⟨congrArg Fin.val h1, h2⟩)
    -- Split on admissibility of `index`
    split_ifs with h
    · -- Setup rational jet spaces and transition matrix `CL`
      let JQ := Fin (k + 1) ×ₗ Fin M
      let primaryQ (q : Fin M) : JQ := (0, q)
      let parityQ (j : JQ) : ZMod 2 := qdeg j.2
      have hparityQ_odd : ∀ j : JQ, decide (parityQ j = 1) = qodd j.2 := fun j =>
        hzmod2_odd (qdeg j.2)
      have hprimaryQ_strict : StrictMono primaryQ := fun q₁ q₂ hlt =>
        Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hlt⟩)
      have hprimaryQ_inj : Function.Injective primaryQ := hprimaryQ_strict.injective
      let CL : L → JQ → ℂ := fun j jQ => if j.1 = jQ.1 then C j.2 jQ.2 else 0
      have hCL_parity : ∀ j jQ, CL j jQ ≠ 0 → parityQ jQ = parity j := by
        intro j jQ hne
        dsimp only [CL] at hne
        split_ifs at hne with h1
        · dsimp only [parityQ, parity]
          rw [hCdeg j.2 jQ.2 hne]
        · exact (hne rfl).elim
      have hCL_odd : ∀ j jQ, CL j jQ ≠ 0 → qodd jQ.2 = odd j.2 := fun j jQ hne => by
        rw [← hparityQ_odd jQ, ← hparity_odd j, hCL_parity j jQ hne]
      let hqcompat : ∀ (j : JQ) (r : ℕ), qbasis j.2 r ≠ 0 → qodd j.2 = decide (r % 2 = 1) := by
        intro j r hr
        obtain ⟨c, hc⟩ := hqhomog j.2
        have hreq : r = qdeg j.2 := by
          by_contra hne
          apply hr
          rw [hc]
          exact DirectSum.of_eq_of_ne _ _ _ hne
        rw [hreq]
      let FQ (u : {v : JQ →₀ ℕ // ∀ j, parityQ j = 1 → v j ≤ 1}) : ℚ :=
        ordinaryRationalDescendantPotentialCoefficient Y (fun j : JQ => qbasis j.2)
          (fun j => j.1.val) (fun j => qodd j.2) hqcompat d u.val
      let jetQ (u : {v : JQ →₀ ℕ // ∀ j, parityQ j = 1 → v j ≤ 1}) : ℂ := ((FQ u : ℚ) : ℂ)
      -- Helper: `basis j.2 = ∑ jQ : JQ, CL j jQ • change (qbasis jQ.2)`
      have hbasis_CL : ∀ j : L, basis j.2 = ∑ jQ : JQ, CL j jQ • change (qbasis jQ.2) := by
        intro j
        rw [hCsum j.2]
        symm
        rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type]
        have hinner : ∀ r : Fin (k + 1),
            (∑ q : Fin M, CL j (toLex (r, q)) • change (qbasis (toLex (r, q)).2)) =
              if r = j.1 then ∑ q : Fin M, C j.2 q • change (qbasis q) else 0 := by
          intro r
          change (∑ q : Fin M, (if j.1 = r then C j.2 q else 0) • change (qbasis q)) = _
          by_cases hr : r = j.1
          · subst hr; simp
          · have hr' : j.1 ≠ r := Ne.symm hr
            simp [hr, hr']
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      -- Step 1: `jet = superSubst parity parityQ CL jetQ`
      have hjet_eq : jet = superSubst parity parityQ CL jetQ := by
        funext v
        have hcor_len : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (p₁ : Fin n₁ → ℕ) (p₂ : Fin n₂ → ℕ)
            (x₁ : Fin n₁ → H) (x₂ : Fin n₂ → H),
            (∀ r : Fin n₁, p₁ r = p₂ (Fin.cast h r)) →
            (∀ r : Fin n₁, x₁ r = x₂ (Fin.cast h r)) →
            complexDescendantCorrelator Y n₁ p₁ d x₁ = complexDescendantCorrelator Y n₂ p₂ d x₂ := by
          intro n₁ n₂ h p₁ p₂ x₁ x₂ hp hx
          subst h
          have hp' : p₁ = p₂ := funext hp
          have hx' : x₁ = x₂ := funext hx
          rw [hp', hx']
        have hjet1 : jet v =
            descendantBulkCoefficient (fun j : L => odd j.2) v.val fun w =>
              if d = 0 ∧ w.length < 3 then 0 else
                (-1 : ℂ) ^ (w.map (fun j => j.1.val)).sum *
                  complexDescendantCorrelator Y w.length (fun r => (w.get r).1.val) d
                    (fun r => basis (w.get r).2) := by
          have hcoeff := complexOrdinaryNovikovPotential_coeff Y (fun j : J => basis j.2)
            Prod.fst (fun j => odd j.2) N A hA (fun j => degree j.2) (fun j => _homogeneous j.2)
            (Finsupp.mapDomain includeJet v.val) d
          dsimp only [jet, F]
          rw [hcoeff, descendantBulkCoefficient_mapDomain_strictMono includeJet hinclude_strict]
          congr 1
          funext w
          simp only [List.length_map]
          split_ifs with h0
          · rfl
          · congr 1
            · congr 1
              congr 1
              clear h0
              induction w with
              | nil => rfl
              | cons x xs ih =>
                change x.1.val :: (xs.map includeJet).map Prod.fst =
                  x.1.val :: xs.map (fun j => j.1.val)
                exact congrArg (x.1.val :: ·) ih
            · have hget_map : ∀ r : Fin (w.map includeJet).length,
                  (w.map includeJet).get r = includeJet (w.get (Fin.cast (List.length_map ..) r)) :=
                fun r => by simp [List.get_eq_getElem]
              exact hcor_len (List.length_map ..) _ _ _ _
                (fun r => by rw [hget_map r])
                (fun r => by rw [hget_map r])
        let evalQ : ∀ n : ℕ, (Fin n → JQ) → ℂ := fun n f =>
          if d = 0 ∧ n < 3 then 0 else
            (-1 : ℂ) ^ (∑ r : Fin n, (f r).1.val) *
              (((descendantCorrelators Y n (fun r => (f r).1.val)).2 d
                (fun r => qbasis (f r).2) : ℚ) : ℂ)
        have hword_expand : ∀ w : List L,
            (if d = 0 ∧ w.length < 3 then 0 else
              (-1 : ℂ) ^ (w.map (fun j => j.1.val)).sum *
                complexDescendantCorrelator Y w.length (fun r => (w.get r).1.val) d
                  (fun r => basis (w.get r).2)) =
            ∑ f : Fin w.length → JQ, (∏ r : Fin w.length, CL (w.get r) (f r)) * evalQ w.length f := by
          intro w
          by_cases h0 : d = 0 ∧ w.length < 3
          · simp [evalQ, h0]
          · simp only [h0, ↓reduceIte]
            have harg : (fun r : Fin w.length => basis (w.get r).2) =
                fun r : Fin w.length => ∑ jQ : JQ, CL (w.get r) jQ • change (qbasis jQ.2) := by
              funext r; exact hbasis_CL (w.get r)
            rw [harg, MultilinearMap.map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [MultilinearMap.map_smul_univ]
            simp only [RingHom.id_apply, smul_eq_mul]
            by_cases hprod0 : (∏ r : Fin w.length, CL (w.get r) (f r)) = 0
            · simp only [List.get_eq_getElem] at hprod0
              simp [hprod0]
            · have hf1 : ∀ r : Fin w.length, (w.get r).1 = (f r).1 := by
                intro r
                have hne : CL (w.get r) (f r) ≠ 0 := by
                  intro hzero
                  apply hprod0
                  exact Finset.prod_eq_zero (Finset.mem_univ r) hzero
                dsimp only [CL] at hne
                split_ifs at hne with h1
                · exact h1
                · exact (hne rfl).elim
              have hpow_eq : (fun r : Fin w.length => (w.get r).1.val) =
                  (fun r : Fin w.length => (f r).1.val) := by
                funext r; rw [hf1 r]
              have hsum_pow : (w.map (fun j => j.1.val)).sum = ∑ r : Fin w.length, (f r).1.val := by
                rw [← List.sum_ofFn]
                congr 1
                apply List.ext_get (by simp)
                intro i hi₁ hi₂
                simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
                exact congrArg Fin.val (hf1 ⟨i, by simp at hi₁; exact hi₁⟩)
              rw [hpow_eq]
              have hrat := complexDescendantCorrelator_rational Y w.length
                (fun r => (f r).1.val) d (fun r => qbasis (f r).2)
              change (-1 : ℂ) ^ (w.map (fun j => j.1.val)).sum *
                ((∏ r : Fin w.length, CL (w.get r) (f r)) *
                  complexDescendantCorrelator Y w.length (fun r => (f r).1.val) d
                    (change ∘ fun r => qbasis (f r).2)) = _
              rw [hrat]
              dsimp only [evalQ]
              simp only [h0, ↓reduceIte, hsum_pow]
              ring
        rw [hjet1]
        have hfun_eq : (fun w : List L =>
              if d = 0 ∧ w.length < 3 then 0 else
                (-1 : ℂ) ^ (w.map (fun j => j.1.val)).sum *
                  complexDescendantCorrelator Y w.length (fun r => (w.get r).1.val) d
                    (fun r => basis (w.get r).2)) =
            fun w : List L => ∑ f : Fin w.length → JQ,
              (∏ r : Fin w.length, CL (w.get r) (f r)) * evalQ w.length f :=
          funext hword_expand
        rw [hfun_eq, descendantBulkCoefficient_linearChange _ _ CL hCL_odd v.val evalQ]
        dsimp only [superSubst]
        refine Finset.sum_congr rfl fun mQ _ => ?_
        have hodd_funL : (fun j : L => decide (parity j = 1)) = (fun j : L => odd j.2) :=
          funext hparity_odd
        have hodd_funQ : (fun jQ : JQ => decide (parityQ jQ = 1)) = (fun jQ : JQ => qodd jQ.2) :=
          funext hparityQ_odd
        rw [hodd_funL, hodd_funQ]
        split_ifs with hmQ
        · congr 1
          dsimp only [jetQ, FQ, ordinaryRationalDescendantPotentialCoefficient]
          -- Commute `Rat.cast` with `descendantBulkCoefficient`
          unfold descendantBulkCoefficient
          split_ifs with hforb
          · simp
          · simp only [Rat.smul_def, Rat.cast_mul, Rat.cast_sum, Rat.cast_pow,
              Rat.cast_neg, Rat.cast_one]
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            congr 1
            dsimp only [evalQ]
            split_ifs with h0
            · simp
            · push_cast
              congr 1
              congr 1
              have hsum_list : (u.map (fun j => j.1.val)).sum =
                  ∑ r : Fin u.length, (u.get r).1.val := by
                rw [← List.sum_ofFn]
                congr 1
                apply List.ext_get (by simp)
                intro i hi₁ hi₂
                simp
              exact hsum_list.symm
        · have hnot : ¬ (∀ jQ, qodd jQ.2 = true → mQ jQ ≤ 1) := by
            intro hall; apply hmQ; intro jQ hjQ
            exact hall jQ (by rw [← hparityQ_odd jQ]; exact decide_eq_true hjQ)
          simp [superTransition, hnot]
      -- Step 2: Apply `coordinateShift_superSubst` twice
      have hshift1 : coordinateShift parity (Fin.last k, b) jet =
          ∑ qb : Fin M, C b qb •
            superSubst parity parityQ CL (coordinateShift parityQ (Fin.last k, qb) jetQ) := by
        funext v
        rw [hjet_eq, coordinateShift_superSubst parity parityQ CL hCL_parity (Fin.last k, b) jetQ v]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type]
        have hinner : ∀ r : Fin (k + 1),
            (∑ qb : Fin M,
              CL (Fin.last k, b) (toLex (r, qb)) *
                superSubst parity parityQ CL (coordinateShift parityQ (toLex (r, qb)) jetQ) v) =
            if r = Fin.last k then
              ∑ qb : Fin M, C b qb *
                superSubst parity parityQ CL (coordinateShift parityQ (Fin.last k, qb) jetQ) v
            else 0 := by
          intro r
          change (∑ qb : Fin M,
              (if Fin.last k = r then C b qb else 0) *
                superSubst parity parityQ CL (coordinateShift parityQ (r, qb) jetQ) v) = _
          by_cases hr : r = Fin.last k
          · subst hr; simp
          · have hr' : Fin.last k ≠ r := Ne.symm hr
            simp [hr, hr']
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hshift2 :
          coordinateShift parity (primary a) (coordinateShift parity (Fin.last k, b) jet) ⟨index, h⟩ =
            ∑ qb : Fin M, C b qb * ∑ qa : Fin M, C a qa *
              superSubst parity parityQ CL
                (coordinateShift parityQ (primaryQ qa) (coordinateShift parityQ (Fin.last k, qb) jetQ))
                ⟨index, h⟩ := by
        rw [hshift1, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun qb _ => ?_
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        congr 1
        rw [coordinateShift_superSubst parity parityQ CL hCL_parity (primary a) _ ⟨index, h⟩]
        rw [← Equiv.sum_comp toLex, Fintype.sum_prod_type]
        have hinner : ∀ r : Fin (k + 1),
            (∑ qa : Fin M,
              CL (primary a) (toLex (r, qa)) *
                superSubst parity parityQ CL
                  (coordinateShift parityQ (toLex (r, qa))
                    (coordinateShift parityQ (Fin.last k, qb) jetQ)) ⟨index, h⟩) =
            if r = 0 then
              ∑ qa : Fin M, C a qa *
                superSubst parity parityQ CL
                  (coordinateShift parityQ (primaryQ qa)
                    (coordinateShift parityQ (Fin.last k, qb) jetQ)) ⟨index, h⟩
            else 0 := by
          intro r
          change (∑ qa : Fin M,
              (if (0 : Fin (k + 1)) = r then C a qa else 0) *
                superSubst parity parityQ CL
                  (coordinateShift parityQ (r, qa)
                    (coordinateShift parityQ (Fin.last k, qb) jetQ)) ⟨index, h⟩) = _
          by_cases hr : r = 0
          · subst hr; simp [primaryQ]
          · have hr' : (0 : Fin (k + 1)) ≠ r := Ne.symm hr
            simp [hr, hr']
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      -- Step 3: Collapse `superSubst` on `index = Finsupp.mapDomain primary m`
      have hsuperSubst_primary : ∀ (G : {w : JQ →₀ ℕ // ∀ j, parityQ j = 1 → w j ≤ 1} → ℂ),
          superSubst parity parityQ CL G ⟨index, h⟩ =
            ∑ mQ ∈ finsetOfCard (Fin M) m.toMultiset.card,
              superTransition odd qodd C m mQ *
                if hQ : ∀ jQ, parityQ jQ = 1 → (Finsupp.mapDomain primaryQ mQ) jQ ≤ 1 then
                  G ⟨Finsupp.mapDomain primaryQ mQ, hQ⟩
                else 0 := by
        intro G
        have hindex_card : index.toMultiset.card = m.toMultiset.card := by
          dsimp only [index]
          rw [← Finsupp.toMultiset_map, Multiset.card_map]
        have hmem_cardQ : ∀ (wQ : JQ →₀ ℕ),
            wQ ∈ finsetOfCard JQ m.toMultiset.card ↔ wQ.toMultiset.card = m.toMultiset.card := by
          intro wQ
          constructor
          · intro hwQ
            dsimp only [finsetOfCard] at hwQ
            obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hwQ
            rw [Multiset.toFinsupp_toMultiset, Multiset.coe_card, List.length_ofFn]
          · intro hcard
            dsimp only [finsetOfCard]
            have hlen : wQ.toMultiset.toList.length = m.toMultiset.card :=
              (Multiset.length_toList _).trans hcard
            refine Finset.mem_image.mpr ⟨fun r => wQ.toMultiset.toList.get (Fin.cast hlen.symm r),
              Finset.mem_univ _, ?_⟩
            have hofFn : List.ofFn (fun r : Fin m.toMultiset.card =>
                wQ.toMultiset.toList.get (Fin.cast hlen.symm r)) = wQ.toMultiset.toList := by
              apply List.ext_get (by rw [List.length_ofFn, hlen])
              intro i hi₁ hi₂
              rw [List.get_ofFn]
              rfl
            rw [hofFn, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
        have hmem_cardM : ∀ (mQ : Fin M →₀ ℕ),
            mQ ∈ finsetOfCard (Fin M) m.toMultiset.card ↔
              mQ.toMultiset.card = m.toMultiset.card := by
          intro mQ
          constructor
          · intro hmQ
            dsimp only [finsetOfCard] at hmQ
            obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hmQ
            rw [Multiset.toFinsupp_toMultiset, Multiset.coe_card, List.length_ofFn]
          · intro hcard
            dsimp only [finsetOfCard]
            have hlen : mQ.toMultiset.toList.length = m.toMultiset.card :=
              (Multiset.length_toList _).trans hcard
            refine Finset.mem_image.mpr ⟨fun r => mQ.toMultiset.toList.get (Fin.cast hlen.symm r),
              Finset.mem_univ _, ?_⟩
            have hofFn : List.ofFn (fun r : Fin m.toMultiset.card =>
                mQ.toMultiset.toList.get (Fin.cast hlen.symm r)) = mQ.toMultiset.toList := by
              apply List.ext_get (by rw [List.length_ofFn, hlen])
              intro i hi₁ hi₂
              rw [List.get_ofFn]
              rfl
            rw [hofFn, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]
        dsimp only [superSubst]
        rw [hindex_card]
        have hodd_funL : (fun j : L => decide (parity j = 1)) = (fun j : L => odd j.2) :=
          funext hparity_odd
        have hodd_funQ : (fun jQ : JQ => decide (parityQ jQ = 1)) = (fun jQ : JQ => qodd jQ.2) :=
          funext hparityQ_odd
        rw [hodd_funL, hodd_funQ]
        -- Filter `finsetOfCard JQ _` to those supported on level 0
        rw [← Finset.sum_filter_add_sum_filter_not (finsetOfCard JQ m.toMultiset.card)
          (fun wQ : JQ →₀ ℕ => ∀ jQ ∈ wQ.support, jQ.1 = 0)]
        have hnonzero_level : ∑ wQ ∈ (finsetOfCard JQ m.toMultiset.card).filter
            (fun wQ : JQ →₀ ℕ => ¬ ∀ jQ ∈ wQ.support, jQ.1 = 0),
            (if hw : ∀ jQ, parityQ jQ = 1 → wQ jQ ≤ 1 then
              superTransition (fun j => odd j.2) (fun jQ => qodd jQ.2) CL index wQ * G ⟨wQ, hw⟩
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun wQ hwQ => ?_
          have hnot0 : ¬ ∀ jQ ∈ wQ.support, jQ.1 = 0 := (Finset.mem_filter.mp hwQ).2
          push Not at hnot0
          obtain ⟨jQ0, hjQ0_sup, hjQ0_ne⟩ := hnot0
          split_ifs with hw
          · have hst0 : superTransition (fun j => odd j.2) (fun jQ => qodd jQ.2) CL index wQ = 0 := by
              dsimp only [superTransition]
              split_ifs with hcond
              · refine Finset.sum_eq_zero fun l hl => ?_
                have hprod0 : descendantListProdM CL l (wQ.toMultiset.sort (· ≤ ·)) = 0 := by
                  have hl_level0 : ∀ x ∈ l, x.1 = 0 := by
                    intro x hx
                    have hlPerm : List.Perm l index.toMultiset.toList :=
                      List.mem_permutations.mp (List.mem_toFinset.mp hl)
                    have hx_in : x ∈ index.toMultiset :=
                      Multiset.mem_toList.mp (hlPerm.subset hx)
                    rw [Finsupp.mem_toMultiset] at hx_in
                    have hne : index x ≠ 0 := Finsupp.mem_support_iff.mp hx_in
                    have hmemR : x ∈ Set.range primary := by
                      by_contra hnr
                      exact hne (Finsupp.mapDomain_of_notMem_range m x hnr)
                    obtain ⟨i, rfl⟩ := hmemR
                    rfl
                  have hu0_mem : jQ0 ∈ wQ.toMultiset.sort (· ≤ ·) := by
                    have h1 : jQ0 ∈ wQ.toMultiset := by rwa [Finsupp.mem_toMultiset]
                    rwa [← Multiset.mem_coe, Multiset.sort_eq]
                  have hzero_gen : ∀ (l₁ : List L) (u₁ : List JQ),
                      (∀ x ∈ l₁, x.1 = 0) → (∃ y ∈ u₁, y.1 ≠ 0) → descendantListProdM CL l₁ u₁ = 0 := by
                    intro l₁
                    induction l₁ with
                    | nil =>
                      intro u₁ _ ⟨y, hy, _⟩
                      cases u₁ with
                      | nil => simp at hy
                      | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
                    | cons x xs ih =>
                      intro u₁ hl₁ ⟨y, hy, hyne⟩
                      cases u₁ with
                      | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
                      | cons z zs =>
                        simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
                        rcases List.mem_cons.mp hy with rfl | hmem
                        · have hx0 : x.1 = 0 := hl₁ x List.mem_cons_self
                          have hne : x.1 ≠ y.1 := by rw [hx0]; exact Ne.symm hyne
                          simp [CL, hne]
                        · rw [ih zs (fun t ht => hl₁ t (List.mem_cons_of_mem _ ht)) ⟨y, hmem, hyne⟩,
                            mul_zero]
                  exact hzero_gen l _ hl_level0 ⟨jQ0, hu0_mem, hjQ0_ne⟩
                rw [hprod0, mul_zero]
              · rfl
            rw [hst0, zero_mul]
          · rfl
        rw [hnonzero_level, add_zero]
        -- Biject level-0 `wQ` with `mQ ∈ finsetOfCard (Fin M) m.toMultiset.card` via `mapDomain primaryQ`
        symm
        refine Finset.sum_bij (fun mQ _ => Finsupp.mapDomain primaryQ mQ) ?_ ?_ ?_ ?_
        · intro mQ hmQ
          have hcard : mQ.toMultiset.card = m.toMultiset.card := (hmem_cardM mQ).mp hmQ
          refine Finset.mem_filter.mpr ⟨(hmem_cardQ _).mpr ?_, ?_⟩
          · rw [← Finsupp.toMultiset_map, Multiset.card_map, hcard]
          · intro jQ hjQ
            have hne : Finsupp.mapDomain primaryQ mQ jQ ≠ 0 := Finsupp.mem_support_iff.mp hjQ
            have hmemR : jQ ∈ Set.range primaryQ := by
              by_contra hnr
              exact hne (Finsupp.mapDomain_of_notMem_range mQ jQ hnr)
            obtain ⟨q, rfl⟩ := hmemR
            rfl
        · intro mQ₁ _ mQ₂ _ heq
          ext q
          have h1 := congrArg (fun f : JQ →₀ ℕ => f (primaryQ q)) heq
          rwa [hmapDomain_apply_inj primaryQ hprimaryQ_inj,
            hmapDomain_apply_inj primaryQ hprimaryQ_inj] at h1
        · intro wQ hwQ
          obtain ⟨hwQcard, hwQ0⟩ := Finset.mem_filter.mp hwQ
          let mQ : Fin M →₀ ℕ := Finsupp.comapDomain primaryQ wQ (Set.injOn_of_injective hprimaryQ_inj)
          have hmap : Finsupp.mapDomain primaryQ mQ = wQ := by
            ext jQ
            by_cases hjQ0 : jQ.1 = 0
            · have hjQeq : jQ = primaryQ jQ.2 := Prod.ext hjQ0 rfl
              rw [hjQeq, hmapDomain_apply_inj primaryQ hprimaryQ_inj]
              exact Finsupp.comapDomain_apply primaryQ wQ _ jQ.2
            · have hnr : jQ ∉ Set.range primaryQ := by
                rintro ⟨q, hq⟩; exact hjQ0 (by rw [← hq])
              rw [Finsupp.mapDomain_of_notMem_range mQ jQ hnr]
              symm
              by_contra hne
              exact hjQ0 (hwQ0 jQ (Finsupp.mem_support_iff.mpr hne))
          have hmQcard : mQ.toMultiset.card = m.toMultiset.card := by
            have h1 := (hmem_cardQ wQ).mp hwQcard
            rw [← hmap, ← Finsupp.toMultiset_map, Multiset.card_map] at h1
            exact h1
          exact ⟨mQ, (hmem_cardM mQ).mpr hmQcard, hmap⟩
        · intro mQ hmQ
          split_ifs with hQ
          · congr 1
            -- Show `superTransition odd qodd C m mQ = superTransition ... CL index (mapDomain primaryQ mQ)`
            have hcardM : mQ.toMultiset.card = m.toMultiset.card := (hmem_cardM mQ).mp hmQ
            have hcardQ : (Finsupp.mapDomain primaryQ mQ).toMultiset.card = m.toMultiset.card := by
              rw [← Finsupp.toMultiset_map, Multiset.card_map, hcardM]
            have hadmM : ∀ i, odd i = true → m i ≤ 1 := fun i hi => by
              have hpar : parity (primary i) = 1 :=
                of_decide_eq_true ((hparity_odd (primary i)).trans hi)
              have hle := h (primary i) hpar
              dsimp only [index] at hle
              rwa [hmapDomain_apply_inj primary hprimary_inj] at hle
            have hadmQ_M : ∀ q, qodd q = true → mQ q ≤ 1 := fun q hq => by
              have hpar : parityQ (primaryQ q) = 1 :=
                of_decide_eq_true ((hparityQ_odd (primaryQ q)).trans hq)
              have hle := hQ (primaryQ q) hpar
              rwa [hmapDomain_apply_inj primaryQ hprimaryQ_inj] at hle
            have hadmL : ∀ j, odd j.2 = true → index j ≤ 1 := fun j hj =>
              h j (of_decide_eq_true ((hparity_odd j).trans hj))
            have hadmJQ : ∀ jQ, qodd jQ.2 = true → (Finsupp.mapDomain primaryQ mQ) jQ ≤ 1 :=
              fun jQ hjQ => hQ jQ (of_decide_eq_true ((hparityQ_odd jQ).trans hjQ))
            dsimp only [superTransition]
            split_ifs with hcond1 hcond2
            · -- Compare sorted list `(mapDomain primaryQ mQ).toMultiset.sort = (mQ.toMultiset.sort).map primaryQ`
              have hsort_map : (Finsupp.mapDomain primaryQ mQ).toMultiset.sort (· ≤ ·) =
                  (mQ.toMultiset.sort (· ≤ ·)).map primaryQ := by
                have hperm : List.Perm ((Finsupp.mapDomain primaryQ mQ).toMultiset.sort (· ≤ ·))
                    ((mQ.toMultiset.sort (· ≤ ·)).map primaryQ) := by
                  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Finsupp.toMultiset_map]
                  change mQ.toMultiset.map primaryQ =
                    ((mQ.toMultiset.sort (· ≤ ·) : List (Fin M)) : Multiset (Fin M)).map primaryQ
                  rw [Multiset.sort_eq]
                exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
                  (Multiset.pairwise_sort _ _)
                  ((Multiset.pairwise_sort mQ.toMultiset (· ≤ ·)).map primaryQ
                    (fun _ _ hle => hprimaryQ_strict.monotone hle))
              rw [hsort_map]
              -- Permutations of `index.toMultiset.toList` biject with permutations of `m.toMultiset.toList` via `map primary`
              have hperm_index : List.Perm (m.toMultiset.toList.map primary) index.toMultiset.toList := by
                rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
                change (m.toMultiset.toList : Multiset I).map primary = index.toMultiset
                rw [Multiset.coe_toList]
                dsimp only [index]
                rw [← Finsupp.toMultiset_map]
              refine Finset.sum_bij (fun l _ => l.map primary) ?_ ?_ ?_ ?_
              · intro l hl
                rw [List.mem_toFinset, List.mem_permutations] at hl ⊢
                exact (hl.map primary).trans hperm_index
              · intro l₁ _ l₂ _ heq
                exact List.map_injective_iff.mpr hprimary_inj heq
              · intro l' hl'
                rw [List.mem_toFinset, List.mem_permutations] at hl'
                have hl'Perm : List.Perm l' (m.toMultiset.toList.map primary) :=
                  hl'.trans hperm_index.symm
                have hsub : ∀ x ∈ l', x ∈ Set.range primary := fun x hx => by
                  obtain ⟨i, _, rfl⟩ := List.mem_map.mp (hl'Perm.subset hx)
                  exact ⟨i, rfl⟩
                have hl_ex : ∀ l'' : List L, (∀ x ∈ l'', x ∈ Set.range primary) →
                    ∃ l : List I, l.map primary = l'' := by
                  intro l''
                  induction l'' with
                  | nil => intro _; exact ⟨[], rfl⟩
                  | cons y ys ih =>
                    intro hsub'
                    obtain ⟨i, rfl⟩ := hsub' y List.mem_cons_self
                    obtain ⟨ls, hls⟩ := ih (fun x hx => hsub' x (List.mem_cons_of_mem _ hx))
                    exact ⟨i :: ls, by simp [hls]⟩
                obtain ⟨l, hlEq⟩ := hl_ex l' hsub
                refine ⟨l, ?_, hlEq⟩
                rw [List.mem_toFinset, List.mem_permutations]
                have hmP : List.Perm (l.map primary) (m.toMultiset.toList.map primary) :=
                  hlEq ▸ hl'Perm
                rw [List.perm_iff_count]
                intro i
                have hc := hmP.count_eq (a := primary i)
                rwa [List.count_map_of_injective _ primary hprimary_inj,
                  List.count_map_of_injective _ primary hprimary_inj] at hc
              · intro l _
                have hoddInv_map : ∀ l₁ : List I,
                    descendantOddInv (fun j : L => odd j.2) (l₁.map primary) = descendantOddInv odd l₁ := by
                  intro l₁
                  induction l₁ with
                  | nil => simp only [List.map_nil, descendantOddInv_nil]
                  | cons x xs ih =>
                    have hc1 : descendantOddInv (fun j : L => odd j.2) (primary x :: xs.map primary) =
                        (if odd x then (xs.map primary).countP
                          (fun j => odd j.2 && decide (j < primary x)) else 0) +
                        descendantOddInv (fun j : L => odd j.2) (xs.map primary) := by
                      simp only [descendantOddInv_cons, List.map_cons]
                      rfl
                    have hc2 : descendantOddInv odd (x :: xs) =
                        (if odd x then xs.countP (fun j => odd j && decide (j < x)) else 0) +
                        descendantOddInv odd xs := by
                      simp only [descendantOddInv_cons, List.map_cons]
                    rw [List.map_cons, hc1, hc2, ih, List.countP_map]
                    cases odd x
                    · rfl
                    · simp only [↓reduceIte]
                      exact congrArg (· + descendantOddInv odd xs)
                        (List.countP_congr fun y _ => by
                          change (odd y && decide (primary y < primary x)) = true ↔
                            (odd y && decide (y < x)) = true
                          simp only [Bool.and_eq_true, decide_eq_true_eq,
                            hprimary_strict.lt_iff_lt])
                have hprod_map : ∀ (l₁ : List I) (u₁ : List (Fin M)),
                    descendantListProdM CL (l₁.map primary) (u₁.map primaryQ) = descendantListProdM C l₁ u₁ := by
                  intro l₁
                  induction l₁ with
                  | nil =>
                    intro u₁; cases u₁ <;> simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
                  | cons x xs ih =>
                    intro u₁
                    cases u₁ with
                    | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
                    | cons y ys =>
                      simp only [List.map_cons, descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil]
                      rw [ih ys]
                      change (if (0 : Fin (k + 1)) = 0 then C x y else 0) * descendantListProdM C xs ys = _
                      simp
                rw [hoddInv_map l, hprod_map]
            · exfalso; exact hcond2 ⟨hindex_card.trans hcardQ.symm, hadmL, hadmJQ⟩
            · exfalso; exact hcond1 ⟨hcardM.symm, hadmM, hadmQ_M⟩
            · rfl
          · simp
      -- Step 4: Commute `coordinateShift` with `Rat.cast : ℚ → ℂ` and rewrite via `hHessQ`
      have hshift_ratCast : ∀ (jQ : JQ) (f : {w : JQ →₀ ℕ // ∀ j, parityQ j = 1 → w j ≤ 1} → ℚ)
          (u : {w : JQ →₀ ℕ // ∀ j, parityQ j = 1 → w j ≤ 1}),
          coordinateShift parityQ jQ (fun w => ((f w : ℚ) : ℂ)) u =
            ((coordinateShift parityQ jQ f u : ℚ) : ℂ) := by
        intro jQ f u
        rw [coordinateShift_apply, coordinateShift_apply]
        dsimp only
        split_ifs with hplus
        · push_cast; rfl
        · simp
      have hRHS_final :
          (-1 : ℂ) ^ k * coordinateShift parity (primary a)
            (coordinateShift parity (Fin.last k, b) jet) ⟨index, h⟩ =
          ∑ qb : Fin M, C b qb * ∑ qa : Fin M, C a qa *
            ∑ mQ ∈ finsetOfCard (Fin M) m.toMultiset.card,
              superTransition odd qodd C m mQ *
                B (genusZeroFundamentalSolution B (fun q => change (qbasis q)) qodd cor
                  (change (qbasis qa)) (qodd qa) d mQ (k + 1)) (change (qbasis qb)) := by
        rw [hshift2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun qb _ => ?_
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun qa _ => ?_
        rw [mul_left_comm, hsuperSubst_primary, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun mQ _ => ?_
        have hQ_eq := hHessQ d mQ qa qb k
        dsimp only at hQ_eq
        rw [hQ_eq]
        split_ifs with hQ
        · have hcast :
              coordinateShift parityQ (primaryQ qa)
                (coordinateShift parityQ (Fin.last k, qb) jetQ) ⟨Finsupp.mapDomain primaryQ mQ, hQ⟩ =
              ((coordinateShift parityQ (primaryQ qa)
                (coordinateShift parityQ (Fin.last k, qb) FQ) ⟨Finsupp.mapDomain primaryQ mQ, hQ⟩ : ℚ) : ℂ) := by
            have h1 : coordinateShift parityQ (Fin.last k, qb) jetQ =
                fun u => ((coordinateShift parityQ (Fin.last k, qb) FQ u : ℚ) : ℂ) := by
              funext u; exact hshift_ratCast (Fin.last k, qb) FQ u
            rw [h1]
            exact hshift_ratCast (primaryQ qa) (coordinateShift parityQ (Fin.last k, qb) FQ)
              ⟨Finsupp.mapDomain primaryQ mQ, hQ⟩
          rw [hcast]
          ring
        · simp
      -- Step 5: Expand LHS and match `hRHS_final`
      rw [hRHS_final]
      by_cases hdm0 : d = 0 ∧ m = 0
      · -- Both sides are 0 when `d = 0 ∧ m = 0`
        have hLHS0 : B (genusZeroFundamentalSolution B basis odd cor (basis a) (odd a) d m (k + 1))
            (basis b) = 0 := by
          simp [genusZeroFundamentalSolution, hdm0]
        rw [hLHS0]
        symm
        refine Finset.sum_eq_zero fun qb _ => ?_
        have hinner0 : ∑ qa : Fin M, C a qa *
            ∑ mQ ∈ finsetOfCard (Fin M) m.toMultiset.card,
              superTransition odd qodd C m mQ *
                B (genusZeroFundamentalSolution B (fun q => change (qbasis q)) qodd cor
                  (change (qbasis qa)) (qodd qa) d mQ (k + 1)) (change (qbasis qb)) = 0 := by
          refine Finset.sum_eq_zero fun qa _ => ?_
          have hmQ0 : ∑ mQ ∈ finsetOfCard (Fin M) m.toMultiset.card,
              superTransition odd qodd C m mQ *
                B (genusZeroFundamentalSolution B (fun q => change (qbasis q)) qodd cor
                  (change (qbasis qa)) (qodd qa) d mQ (k + 1)) (change (qbasis qb)) = 0 := by
            refine Finset.sum_eq_zero fun mQ hmQ => ?_
            have hmQ_zero : mQ = 0 := by
              dsimp only [finsetOfCard] at hmQ
              obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hmQ
              have hc : m.toMultiset.card = 0 := by rw [hdm0.2]; simp
              have hlen : (List.ofFn f).length = 0 := by rw [List.length_ofFn, hc]
              have hnil : List.ofFn f = [] := List.eq_nil_of_length_eq_zero hlen
              rw [hnil]; simp
            have hdmQ0 : d = 0 ∧ mQ = 0 := ⟨hdm0.1, hmQ_zero⟩
            simp [genusZeroFundamentalSolution, hdmQ0]
          rw [hmQ0, mul_zero]
        rw [hinner0, mul_zero]
      · -- Main case `¬ (d = 0 ∧ m = 0)`
        have heval_bulk : ∀ {α : Type} [LinearOrder α] (oddα : α → Bool) (mα : α →₀ ℕ)
            (ev : List α → Module.Dual ℂ H) (x : H),
            descendantBulkCoefficient oddα mα ev x =
              descendantBulkCoefficient oddα mα (fun w => ev w x) := by
          intro α _ oddα mα ev x
          unfold descendantBulkCoefficient
          split_ifs with hforb
          · simp
          · simp only [LinearMap.smul_apply, LinearMap.sum_apply, Rat.smul_def]
        have hLHS1 :
            B (genusZeroFundamentalSolution B basis odd cor (basis a) (odd a) d m (k + 1)) (basis b) =
              (-1 : ℂ) ^ (if odd a then m.toMultiset.toList.countP odd else 0) *
                descendantBulkCoefficient odd m (fun w => cor d k (basis a :: w.map basis) (basis b)) := by
          dsimp only [genusZeroFundamentalSolution]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hdm0), map_smul, B.apply_symm_apply,
            LinearMap.smul_apply, smul_eq_mul, heval_bulk]
        rw [hLHS1]
        -- Expand `cor d k (basis a :: w.map basis) (basis b)` multilinearly
        have hcor_expand : ∀ w : List I,
            cor d k (basis a :: w.map basis) (basis b) =
              ∑ qb : Fin M, C b qb * ∑ qa : Fin M, C a qa *
                ∑ f : Fin w.length → Fin M,
                  (∏ r : Fin w.length, C (w.get r) (f r)) *
                    cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                      (change (qbasis qb)) := by
          intro w
          obtain ⟨Bcor, hBcor⟩ := hInputs.2.1 d k (w.length + 1)
          have hlist : basis a :: w.map basis =
              List.ofFn (fun r : Fin (w.length + 1) =>
                ∑ q : Fin M, C ((a :: w).get r) q • change (qbasis q)) := by
            apply List.ext_get (by simp)
            intro i hi₁ hi₂
            rw [List.get_ofFn]
            cases i with
            | zero =>
              simpa using hCsum a
            | succ j =>
              simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map]
              exact hCsum (w[j]'(by simp at hi₁; omega))
          rw [hlist, ← hBcor, MultilinearMap.map_sum, LinearMap.sum_apply]
          -- Reindex `g : Fin (w.length + 1) → Fin M` as `(qa, f) : Fin M × (Fin w.length → Fin M)`
          let eSplit : (Fin M × (Fin w.length → Fin M)) ≃ (Fin (w.length + 1) → Fin M) :=
            { toFun := fun p => Fin.cons (α := fun _ => Fin M) p.1 p.2
              invFun := fun g => (g 0, fun r => g r.succ)
              left_inv := fun ⟨qa, f⟩ => by ext <;> simp
              right_inv := fun g => by funext r; refine Fin.cases ?_ ?_ r <;> simp }
          rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
          have hterm : ∀ (qa : Fin M) (f : Fin w.length → Fin M),
              Bcor (fun r : Fin (w.length + 1) =>
                C ((a :: w).get r) (Fin.cons (α := fun _ => Fin M) qa f r) •
                  change (qbasis (Fin.cons (α := fun _ => Fin M) qa f r))) (basis b) =
              C a qa * ((∏ r : Fin w.length, C (w.get r) (f r)) *
                ∑ qb : Fin M, C b qb *
                  cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                    (change (qbasis qb))) := by
            intro qa f
            rw [MultilinearMap.map_smul_univ]
            simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, hBcor]
            rw [Fin.prod_univ_succ]
            have hofFn : List.ofFn (fun r : Fin (w.length + 1) =>
                change (qbasis (Fin.cons (α := fun _ => Fin M) qa f r))) =
                change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)) := by
              apply List.ext_get (by simp)
              intro i hi₁ hi₂
              rw [List.get_ofFn]
              cases i with
              | zero => simp
              | succ j =>
                simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map,
                  List.getElem_ofFn]
                change change (qbasis (Fin.cons (α := fun _ => Fin M) qa f
                  (Fin.succ ⟨j, by simp at hi₁; exact hi₁⟩))) = _
                rw [Fin.cons_succ]
            rw [hofFn, hCsum b, map_sum]
            have hsum_qb : (∑ qb : Fin M,
                cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                  (C b qb • change (qbasis qb))) =
              ∑ qb : Fin M, C b qb *
                cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                  (change (qbasis qb)) := by
              refine Finset.sum_congr rfl fun qb _ => by rw [map_smul, smul_eq_mul]
            rw [hsum_qb]
            simp only [List.get_eq_getElem, Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
              Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, mul_assoc]
          simp only [eSplit, Equiv.coe_fn_mk, hterm]
          -- Commute `∑ qa` and `∑ qb`
          have hswap : ∀ qa : Fin M,
              (∑ f : Fin w.length → Fin M,
                C a qa * ((∏ r : Fin w.length, C (w.get r) (f r)) *
                  ∑ qb : Fin M, C b qb *
                    cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                      (change (qbasis qb)))) =
              ∑ qb : Fin M, C b qb * (C a qa *
                ∑ f : Fin w.length → Fin M,
                  (∏ r : Fin w.length, C (w.get r) (f r)) *
                    cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                      (change (qbasis qb))) := by
            intro qa
            calc (∑ f : Fin w.length → Fin M,
                    C a qa * ((∏ r : Fin w.length, C (w.get r) (f r)) *
                      ∑ qb : Fin M, C b qb *
                        cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                          (change (qbasis qb))))
                = ∑ f : Fin w.length → Fin M, ∑ qb : Fin M,
                    C b qb * (C a qa * ((∏ r : Fin w.length, C (w.get r) (f r)) *
                      cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                        (change (qbasis qb)))) := by
                  refine Finset.sum_congr rfl fun f _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun qb _ => by ring
              _ = ∑ qb : Fin M, ∑ f : Fin w.length → Fin M,
                    C b qb * (C a qa * ((∏ r : Fin w.length, C (w.get r) (f r)) *
                      cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                        (change (qbasis qb)))) := Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun qb _ => ?_
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
          simp only [hswap]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun qb _ => by rw [← Finset.mul_sum]
        -- Linearity of `descendantBulkCoefficient` over `∑ qb, C b qb * ∑ qa, C a qa * _`
        have hbulk_sum : ∀ {α : Type} [Fintype α] (c : α → ℂ) (ev : α → List I → ℂ),
            descendantBulkCoefficient odd m (fun w => ∑ x : α, c x * ev x w) =
              ∑ x : α, c x * descendantBulkCoefficient odd m (ev x) := by
          intro α _ c ev
          unfold descendantBulkCoefficient
          split_ifs with hforb
          · simp
          · simp only [Rat.smul_def, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            refine Finset.sum_congr rfl fun w _ => by ring
        have hC_odd : ∀ i q, C i q ≠ 0 → qodd q = odd i := fun i q hne => by
          dsimp only [qodd, odd]; rw [hCdeg i q hne]
        rw [show (fun w : List I => cor d k (basis a :: w.map basis) (basis b)) =
            (fun w : List I => ∑ qb : Fin M, C b qb * ∑ qa : Fin M, C a qa *
              ∑ f : Fin w.length → Fin M,
                (∏ r : Fin w.length, C (w.get r) (f r)) *
                  cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
                    (change (qbasis qb))) from funext hcor_expand]
        rw [hbulk_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun qb _ => ?_
        rw [mul_left_comm, hbulk_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun qa _ => ?_
        by_cases hCqa : C a qa = 0
        · simp [hCqa]
        · rw [mul_left_comm]
          congr 1
          rw [descendantBulkCoefficient_linearChange odd qodd C hC_odd m
            (fun _ f => cor d k (change (qbasis qa) :: (List.ofFn f).map (fun q => change (qbasis q)))
              (change (qbasis qb)))]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun mQ hmQ => ?_
          have hmQ_card : mQ.toMultiset.card = m.toMultiset.card := by
            dsimp only [finsetOfCard] at hmQ
            obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hmQ
            rw [Multiset.toFinsupp_toMultiset, Multiset.coe_card, List.length_ofFn]
          have hdmQ0 : ¬ (d = 0 ∧ mQ = 0) := by
            rintro ⟨hd0, hmQ0⟩
            apply hdm0
            refine ⟨hd0, ?_⟩
            have hc0 : m.toMultiset.card = 0 := by rw [← hmQ_card, hmQ0]; simp
            have hms0 : m.toMultiset = 0 := Multiset.card_eq_zero.mp hc0
            ext i
            have hcnt := congrArg (Multiset.count i) hms0
            rwa [Finsupp.count_toMultiset, Multiset.count_zero] at hcnt
          by_cases hst0 : superTransition odd qodd C m mQ = 0
          · simp [hst0]
          · -- Show `mQ.toMultiset.toList.countP qodd = m.toMultiset.toList.countP odd`
            have hoddCnt_eq : mQ.toMultiset.toList.countP qodd = m.toMultiset.toList.countP odd := by
              dsimp only [superTransition] at hst0
              split_ifs at hst0 with hcond
              · have hex : ∃ l ∈ m.toMultiset.toList.permutations.toFinset,
                    (-1 : ℂ) ^ descendantOddInv odd l * descendantListProdM C l (mQ.toMultiset.sort (· ≤ ·)) ≠ 0 := by
                  by_contra hall; push Not at hall
                  exact hst0 (Finset.sum_eq_zero hall)
                obtain ⟨l, hl, hne⟩ := hex
                have hprodNe : descendantListProdM C l (mQ.toMultiset.sort (· ≤ ·)) ≠ 0 :=
                  right_ne_zero_of_mul hne
                have hlPerm : List.Perm l m.toMultiset.toList :=
                  List.mem_permutations.mp (List.mem_toFinset.mp hl)
                have huPerm : List.Perm (mQ.toMultiset.sort (· ≤ ·)) mQ.toMultiset.toList := by
                  rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Multiset.coe_toList]
                have hcp : ∀ (l₁ : List I) (u₁ : List (Fin M)),
                    descendantListProdM C l₁ u₁ ≠ 0 → l₁.countP odd = u₁.countP qodd := by
                  intro l₁
                  induction l₁ with
                  | nil =>
                    intro u₁ hp; cases u₁ with
                    | nil => rfl
                    | cons _ _ => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hp
                  | cons x xs ih =>
                    intro u₁ hp; cases u₁ with
                    | nil => simp [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hp
                    | cons y ys =>
                      simp only [descendantListProdM_cons_cons, descendantListProdM_nil_cons, descendantListProdM_cons_nil, descendantListProdM_nil_nil] at hp
                      rw [List.countP_cons, List.countP_cons,
                        hC_odd x y (left_ne_zero_of_mul hp), ih ys (right_ne_zero_of_mul hp)]
                rw [← huPerm.countP_eq, ← hcp l _ hprodNe, hlPerm.countP_eq]
              · exact (hst0 rfl).elim
            have hqodd_a : qodd qa = odd a := hC_odd a qa hCqa
            have hRHS_term :
                B (genusZeroFundamentalSolution B (fun q => change (qbasis q)) qodd cor
                  (change (qbasis qa)) (qodd qa) d mQ (k + 1)) (change (qbasis qb)) =
                (-1 : ℂ) ^ (if odd a then m.toMultiset.toList.countP odd else 0) *
                  descendantBulkCoefficient qodd mQ (fun u =>
                    cor d k (change (qbasis qa) :: (List.ofFn u.get).map (fun q => change (qbasis q)))
                      (change (qbasis qb))) := by
              dsimp only [genusZeroFundamentalSolution]
              rw [ite_eq_right_of_eq_false _ _ (eq_false hdmQ0), map_smul, B.apply_symm_apply,
                LinearMap.smul_apply, smul_eq_mul, heval_bulk, hqodd_a, hoddCnt_eq]
              congr 2
              funext u
              have hofFn_get : List.ofFn u.get = u := List.ofFn_get u
              rw [hofFn_get]
            rw [hRHS_term]
            ring
    · -- Inadmissible `index`: both sides are 0
      push Not at h
      obtain ⟨j, hjpar, hjgt⟩ := h
      have hne : index j ≠ 0 := by omega
      have hmemR : j ∈ Set.range primary := by
        by_contra hnr
        exact hne (Finsupp.mapDomain_of_notMem_range m j hnr)
      obtain ⟨i, rfl⟩ := hmemR
      have hmi : m i = index (primary i) := by
        dsimp only [index]; rw [hmapDomain_apply_inj primary hprimary_inj]
      have hforb : ∃ i ∈ m.support, odd i = true ∧ 1 < m i :=
        ⟨i, Finsupp.mem_support_iff.mpr (by omega),
          (hparity_odd (primary i)).symm.trans (decide_eq_true hjpar), by omega⟩
      dsimp only [genusZeroFundamentalSolution]
      by_cases hdm0 : d = 0 ∧ m = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hdm0)]
        simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hdm0)]
        have hbulk0 : descendantBulkCoefficient odd m (fun word =>
            cor d k (basis a :: word.map basis)) = 0 := by
          unfold descendantBulkCoefficient
          exact ite_eq_left_iff.mpr (fun hf => (hf hforb).elim)
        rw [hbulk0, map_zero, smul_zero, map_zero]
        rfl

end HodgeAtoms

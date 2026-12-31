module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.polarized_degree
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.Module.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import HodgeAtoms.Nodes.«def».concept.polarized_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.finrank_cohomologyOverField_eq_finrank_cohomology
import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial.api
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator
import TauCeti.AlgebraicGeometry.LineBundle.Power
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EulerPolynomialProper
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.EulerCharacteristic
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.SmoothBandSplitting
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleCompare
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.SchemeCoherentDerivedHom
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.Topology.Dimension.NowhereDense
public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- For a bivariate rational polynomial whose monomials have first exponent at most two and
which, for all large natural `m` and `n`, takes the value `R m` at `(m, n)`, the second
difference of `R` at any large `m` is twice the coefficient of `u^2`. -/
private theorem mvPolynomial_eval_second_sub_eq_two_mul_coeff
    {P : MvPolynomial (Fin 2) ℚ} (hsupp : ∀ m ∈ P.support, m 0 ≤ 2)
    {R : ℕ → ℚ} {N : ℕ}
    (hR : ∀ m n : ℕ, N ≤ m → N ≤ n → P.eval ![(m : ℚ), (n : ℚ)] = R m)
    {m : ℕ} (hm : N ≤ m) :
    R (m + 2) - 2 * R (m + 1) + R m = 2 * P.coeff (Finsupp.single 0 2) := by
  classical
  have hexp : ∀ x y : ℚ, P.eval ![x, y] =
      ∑ s ∈ P.support, P.coeff s * x ^ (s 0) * y ^ (s 1) := by
    intro x y
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro s _
    rw [Fin.prod_univ_two]
    simp [mul_assoc]
  have hinf : ∀ (q : Polynomial ℚ) (c : ℚ),
      (∀ n : ℕ, N ≤ n → q.eval (n : ℚ) = c) → q = Polynomial.C c := by
    intro q c hq
    apply Polynomial.eq_of_infinite_eval_eq
    have hsub : (fun n : ℕ => (n : ℚ)) '' Set.Ici N ⊆
        {x | q.eval x = (Polynomial.C c).eval x} := by
      intro x hx
      obtain ⟨n, hn, rfl⟩ := hx
      simp only [Set.mem_setOf_eq, Polynomial.eval_C]
      exact hq n hn
    exact Set.Infinite.mono hsub ((Set.Ici_infinite N).image Nat.cast_injective.injOn)
  have hzero : ∀ s : Fin 2 →₀ ℕ, s 1 ≠ 0 → P.coeff s = 0 := by
    intro s hb
    by_contra hc
    have hs : s ∈ P.support := MvPolynomial.mem_support_iff.2 hc
    have hqm : ∀ mm : ℕ, N ≤ mm →
        (∑ t ∈ P.support.filter (fun t => t 1 = s 1), P.coeff t * (mm : ℚ) ^ (t 0)) = 0 := by
      intro mm hmm
      let q : Polynomial ℚ :=
        ∑ t ∈ P.support, Polynomial.monomial (t 1) (P.coeff t * (mm : ℚ) ^ (t 0))
      have hqeval : ∀ n : ℕ, N ≤ n → q.eval (n : ℚ) = R mm := by
        intro n hn
        have h1 : q.eval (n : ℚ) =
            ∑ t ∈ P.support, P.coeff t * (mm : ℚ) ^ (t 0) * (n : ℚ) ^ (t 1) := by
          rw [Polynomial.eval_finsetSum]
          apply Finset.sum_congr rfl
          intro t _
          rw [Polynomial.eval_monomial]
        rw [h1, ← hexp, hR mm n hmm hn]
      have hq : q = Polynomial.C (R mm) := hinf q _ hqeval
      have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff (s 1)) hq
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finsupp.single_apply, Polynomial.coeff_C] at hcoeff
      rw [if_neg hb] at hcoeff
      rw [Finset.sum_filter]
      exact hcoeff
    let r : Polynomial ℚ := ∑ t ∈ P.support.filter (fun t => t 1 = s 1),
      Polynomial.monomial (t 0) (P.coeff t)
    have hreval : ∀ mm : ℕ, N ≤ mm → r.eval (mm : ℚ) = 0 := by
      intro mm hmm
      have h1 : r.eval (mm : ℚ) =
          ∑ t ∈ P.support.filter (fun t => t 1 = s 1), P.coeff t * (mm : ℚ) ^ (t 0) := by
        rw [Polynomial.eval_finsetSum]
        apply Finset.sum_congr rfl
        intro t _
        rw [Polynomial.eval_monomial]
      rw [h1]
      exact hqm mm hmm
    have hr : r = 0 := by
      have h := hinf r 0 hreval
      simpa using h
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff (s 0)) hr
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Finsupp.single_apply, Polynomial.coeff_zero] at hcoeff
    have hsingle := Finset.sum_eq_single_of_mem s (Finset.mem_filter.2 ⟨hs, rfl⟩)
      (s := P.support.filter (fun t => t 1 = s 1))
      (f := fun t => if t 0 = s 0 then P.coeff t else 0) (by
        intro t ht hts
        have ht1 : t 1 = s 1 := (Finset.mem_filter.1 ht).2
        by_cases h0 : t 0 = s 0
        · exfalso
          exact hts (Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, ht1⟩))
        · simp [h0])
    rw [if_pos rfl] at hsingle
    rw [hsingle] at hcoeff
    exact hc hcoeff
  have hRexp : ∀ t : ℕ, N ≤ t → R t =
      ∑ s ∈ P.support, P.coeff s * (t : ℚ) ^ (s 0) * (N : ℚ) ^ (s 1) := by
    intro t ht
    rw [← hR t N ht le_rfl, hexp]
  have hterm : ∀ s ∈ P.support,
      P.coeff s *
        (((m + 2 : ℕ) : ℚ) ^ (s 0) - 2 * ((m + 1 : ℕ) : ℚ) ^ (s 0) + (m : ℚ) ^ (s 0)) *
        (N : ℚ) ^ (s 1) =
        if s = Finsupp.single 0 2 then 2 * P.coeff s else 0 := by
    intro s hs
    by_cases hb : s 1 = 0
    · have hle := hsupp s hs
      by_cases ha : s 0 = 2
      · have hs_eq : s = Finsupp.single 0 2 :=
          Finsupp.ext (Fin.forall_fin_two.2 ⟨by simp [ha], by simp [hb]⟩)
        rw [if_pos hs_eq, hs_eq]
        simp only [Finsupp.single_eq_same]
        have h1 : (Finsupp.single (0 : Fin 2) 2) 1 = 0 :=
          Finsupp.single_eq_of_ne (by decide)
        rw [h1]
        simp only [pow_zero, mul_one]
        push_cast
        ring
      · have hsne : s ≠ Finsupp.single 0 2 := by
          intro he
          apply ha
          rw [he]
          simp
        rw [if_neg hsne]
        have h0 : s 0 = 0 ∨ s 0 = 1 := by omega
        rcases h0 with h | h <;> rw [h, hb] <;>
          simp only [pow_one, pow_zero, mul_one] <;>
          push_cast <;> ring
    · rw [hzero s hb]
      simp
  calc R (m + 2) - 2 * R (m + 1) + R m
      = ∑ s ∈ P.support, P.coeff s *
          (((m + 2 : ℕ) : ℚ) ^ (s 0) - 2 * ((m + 1 : ℕ) : ℚ) ^ (s 0) +
            (m : ℚ) ^ (s 0)) * (N : ℚ) ^ (s 1) := by
        rw [hRexp (m + 2) (by omega), hRexp (m + 1) (by omega), hRexp m hm,
          Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = ∑ s ∈ P.support, (if s = Finsupp.single 0 2 then 2 * P.coeff s else 0) :=
        Finset.sum_congr rfl hterm
    _ = 2 * P.coeff (Finsupp.single 0 2) := by
        by_cases hmem : Finsupp.single 0 2 ∈ P.support
        · have hsingle := Finset.sum_eq_single_of_mem (Finsupp.single 0 2) hmem
            (s := P.support)
            (f := fun s => if s = Finsupp.single 0 2 then 2 * P.coeff s else 0) (by
              intro t _ htne
              simp [htne])
          rwa [if_pos rfl] at hsingle
        · have hc0 : P.coeff (Finsupp.single 0 2) = 0 :=
            MvPolynomial.notMem_support_iff.1 hmem
          rw [hc0, mul_zero]
          apply Finset.sum_eq_zero
          intro t ht
          have htne : t ≠ Finsupp.single 0 2 := fun he => hmem (he ▸ ht)
          simp [htne]

/-- The one-variable twists of the structure sheaf agree with ordinary tensor powers
at nonnegative exponents, and with the dual and its tensor square at −1 and −2. -/
private theorem singleTwist_tensorPowers.{u}
    {X : Scheme.{u}} (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    [∀ i : Fin 1, Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property (![L.obj] i)] :
    let T (z : ℤ) := Stacks.AlgebraicGeometry.twistedSheaf
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj ![L.obj] (fun _ => z)
    (∀ m : ℕ, Nonempty (T m ≅ (TauCeti.tensorPow L m).obj)) ∧
    Nonempty (T (-1) ≅ L.dual.obj) ∧
    Nonempty (T (-2) ≅ (L.dual.tensorProduct L.dual).obj) := by
  have hbridgeT : ∀ A B : X.Modules, Nonempty
      ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
          X.ringCatSheaf.property⟩).obj A).obj B ≅
        TauCeti.SheafOfModules.tensorProduct X.sheaf A B)) := by
    intro A B
    refine ⟨?_⟩
    exact (eqToIso (by
      change (Stacks.SheafOfModules.Tensor.sheafification _).obj
        (Stacks.PresheafOfModules.tensorObj A.val B.val) = _
      rw [Stacks.SheafOfModules.Tensor.sheafification_def]
      rfl)) ≪≫ (TauCeti.SheafOfModules.tensorProductIso X.sheaf A B).symm
  let Osheaf := TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X
  let T (z : ℤ) : X.Modules :=
    Stacks.AlgebraicGeometry.twistedSheaf Osheaf.obj ![L.obj] (fun _ => z)
  have hupd (z : ℤ) :
      Function.update (fun _ : Fin 1 => z) 0 (z + 1) = fun _ => z + 1 := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  let step (z : ℤ) : T (z + 1) ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf (T z) L.obj :=
    eqToIso (congrArg (Stacks.AlgebraicGeometry.twistedSheaf Osheaf.obj ![L.obj]) (hupd z).symm) ≪≫
      Stacks.AlgebraicGeometry.twistedSheafUpdateIso Osheaf.obj ![L.obj] (fun _ : Fin 1 => z) 0 ≪≫
      (hbridgeT (T z) (![L.obj] 0)).some ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
        (eqToIso (show (![L.obj] (0 : Fin 1)) = L.obj from rfl))
  have hOeq : Osheaf.obj =
      SheafOfModules.free (R := X.ringCatSheaf) PUnit :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj X

  have hTnat : ∀ m : ℕ, Nonempty (T m ≅ (TauCeti.tensorPow L m).obj) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.cast_zero, TauCeti.tensorPow_zero]
      exact ⟨Stacks.AlgebraicGeometry.twistedSheafZeroIso Osheaf.obj ![L.obj] ≪≫
        (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialIsoTensorUnit X)⟩
    | succ m ih =>
      rw [Nat.cast_succ]
      refine ⟨step m ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf ih.some ≪≫
        TauCeti.SheafOfModules.tensorProductComm X.sheaf _ _ ≪≫ ?_⟩
      exact eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L
          (TauCeti.tensorPow L m)).symm ≪≫
          (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProductIsoTensor L
              (TauCeti.tensorPow L m) ≪≫ eqToIso (TauCeti.tensorPow_succ L m).symm)
  let back (z : ℤ) : T z ≅
      TauCeti.SheafOfModules.tensorProduct X.sheaf (T (z + 1)) L.dual.obj :=
    (TauCeti.SheafOfModules.tensorProductFreePUnitIsoRight X.sheaf (T z)).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf (eqToIso hOeq.symm) ≪≫
      TauCeti.SheafOfModules.tensorProductCongrRight X.sheaf
        (L.tensorDualIsoSheaf.symm ≪≫
          eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L L.dual)) ≪≫
      (TauCeti.SheafOfModules.tensorProductAssoc X.sheaf (T z) L.obj L.dual.obj).symm ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (step z).symm
  have hTm1 : Nonempty (Stacks.AlgebraicGeometry.twistedSheaf
      Osheaf.obj ![L.obj] (fun _ => (-1 : ℤ)) ≅ L.dual.obj) := by
    have hsum : (-1 : ℤ) + 1 = 0 := by norm_num
    exact ⟨back (-1) ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
        (eqToIso (congrArg T hsum) ≪≫
          Stacks.AlgebraicGeometry.twistedSheafZeroIso Osheaf.obj ![L.obj] ≪≫
          eqToIso hOeq) ≪≫
      TauCeti.SheafOfModules.tensorProductFreePUnitIsoLeft X.sheaf L.dual.obj⟩
  have hTm2 : Nonempty (Stacks.AlgebraicGeometry.twistedSheaf
      Osheaf.obj ![L.obj] (fun _ => (-2 : ℤ)) ≅ (L.dual.tensorProduct L.dual).obj) := by
    have hsum : (-2 : ℤ) + 1 = -1 := by norm_num
    exact ⟨back (-2) ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf (eqToIso (congrArg T hsum)) ≪≫
      TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf hTm1.some ≪≫
      eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct_obj L.dual L.dual).symm⟩
  exact ⟨hTnat, hTm1, hTm2⟩

/-- For an integral projective scheme of Krull dimension at most two over a field, the polarized
degree in dimension 2 with respect to an invertible sheaf equals the self-intersection
number of that sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class.cup_degree.polarized_degree_intersection"]
theorem cupDegreePolarizedDegreeIntersection
    (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [AlgebraicGeometry.IsGrothendieckProjective (X ↘ Spec (.of k))]
    [AlgebraicGeometry.IsIntegral X]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (e : ℤ)
    (h : IsPolarizedDegree k X L 2 e)
    (hdim : TopologicalSpace.dim X ≤ 2) :
    TauCeti.AlgebraicGeometry.Chow.intersectionNumber k X L L = e := by
  have : AlgebraicGeometry.IsProper (X ↘ Spec (.of k)) :=
    AlgebraicGeometry.IsGrothendieckProjective.isProper _
  have hdimTop : topologicalKrullDim X ≤ 2 := by
    have : AlgebraicGeometry.LocallyOfFiniteType (X ↘ Spec (.of k)) := inferInstance
    have : CompactSpace X :=
      AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
    have hne : Nonempty X := inferInstance
    obtain ⟨n, hn⟩ := Stacks.AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType
      k (X ↘ Spec (.of k)) hne
    have hdimn : TopologicalSpace.dim X = n := by
      show ((topologicalKrullDim X).unbotD 0).toNat = n
      rw [hn]
      simp
    have hn2 : n ≤ 2 := hdimn ▸ hdim
    rw [hn]
    exact_mod_cast hn2
  obtain ⟨P, hP, hsupp, he⟩ := h.exists_polynomial k X L 2 e
  have he2 : (e : ℚ) = 2 * P.coeff (Finsupp.single 0 2) := by
    have hfact : ((Nat.factorial 2 : ℕ) : ℚ) = 2 := by norm_num
    rwa [hfact] at he
  obtain ⟨N, hGrid⟩ :=
    hasBihomogeneousHilbertPolynomial_trivialTwist_tensorPow_euler k X L P hP
  have hgrid : ∀ m n : ℕ, N ≤ m → N ≤ n →
      P.eval ![(m : ℚ), (n : ℚ)] =
        (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X
          (TauCeti.tensorPow L m).obj 3 : ℚ) := by
    intro m n hm hn
    obtain ⟨c, _, hvan, heval⟩ := hGrid m n hm hn
    let A := TauCeti.tensorPow L m
    have hfin0 : ∀ i : ℕ, c ≤ i →
        Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology A.obj i) = 0 := by
      intro i hi
      have : Subsingleton
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology A.obj i) := hvan i hi
      exact Module.finrank_zero_of_subsingleton
    have hfin3 : ∀ i : ℕ, 3 ≤ i →
        Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology A.obj i) = 0 := by
      intro i hi
      have hdim2 : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast hdimTop
      have hz := Stacks.AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le
        k (X ↘ Spec (.of k)) A.obj hdim2 (by omega : 2 < i)
      have : Subsingleton
          (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) A.obj i) :=
        (ModuleCat.isZero_iff_subsingleton).mp hz
      rw [← finrank_cohomologyOverField_eq_finrank_cohomology A.obj i]
      exact Module.finrank_zero_of_subsingleton
    have hcut : AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X A.obj c =
        AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X A.obj 3 := by
      rw [AlgebraicGeometry.Scheme.Modules.eulerCharBelow_def,
        AlgebraicGeometry.Scheme.Modules.eulerCharBelow_def]
      have hsum_c : (∑ i ∈ Finset.range c,
            (-1 : ℤ) ^ i * (Module.finrank k
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology A.obj i) : ℤ)) =
          ∑ i ∈ Finset.range (max c 3),
            (-1 : ℤ) ^ i * (Module.finrank k
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology A.obj i) : ℤ) := by
        apply Finset.sum_subset (Finset.range_mono (le_max_left c 3))
        intro i hi hnot
        have hci : c ≤ i := by
          by_contra hlt
          push Not at hlt
          exact hnot (Finset.mem_range.mpr hlt)
        rw [hfin0 i hci]
        simp
      have hsum_3 : (∑ i ∈ Finset.range 3,
            (-1 : ℤ) ^ i * (Module.finrank k
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology A.obj i) : ℤ)) =
          ∑ i ∈ Finset.range (max c 3),
            (-1 : ℤ) ^ i * (Module.finrank k
              (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology A.obj i) : ℤ) := by
        apply Finset.sum_subset (Finset.range_mono (le_max_right c 3))
        intro i hi hnot
        have h3i : 3 ≤ i := by
          by_contra hlt
          push Not at hlt
          exact hnot (Finset.mem_range.mpr hlt)
        rw [hfin3 i h3i]
        simp
      rw [hsum_c, hsum_3]
    rw [heval, hcut]
  have hdiffR : (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X
        (TauCeti.tensorPow L (N + 2)).obj 3 : ℚ) -
      2 * (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X
        (TauCeti.tensorPow L (N + 1)).obj 3 : ℚ) +
      (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X
        (TauCeti.tensorPow L N).obj 3 : ℚ) = (e : ℚ) := by
    have hmv := mvPolynomial_eval_second_sub_eq_two_mul_coeff hsupp
      (R := fun m => (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X
        (TauCeti.tensorPow L m).obj 3 : ℚ)) (N := N) hgrid le_rfl
    rw [← he2] at hmv
    exact hmv
  have hLinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property L.obj := by
    rw [← Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf
      X.ringCatSheaf.property L.obj,
      Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X L.obj]
    obtain ⟨q, hq⟩ := L.property.exists_isInvertible
    refine ⟨q, hq.isLocallyFreeData, fun i => ⟨?_⟩⟩
    have : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    exact { toFun := fun _ => 0
            invFun := fun _ => (hq.basisNonempty i).some
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _ }
  have hOroot : Stacks.Root.SheafOfModules.IsCoherent
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj :=
    Stacks.AlgebraicGeometry.isCoherent_of_modulesIso
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit X).symm
      (Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k (X ↘ Spec (.of k)))
  have : Stacks.Root.SheafOfModules.IsCoherent
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj := hOroot
  have : ∀ i : Fin 1, Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property (![L.obj] i) := by
    intro i
    fin_cases i
    simpa using hLinv
  obtain ⟨Q, hQdeg, hQval⟩ := Stacks.AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_isProper
    k (X ↘ Spec (.of k)) ![L.obj]
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj hOroot
  have hχ : ∀ (M : X.Modules) [(Stacks.Root.SheafOfModules.IsCoherent M)],
      (Stacks.AlgebraicGeometry.eulerCharacteristic k (X ↘ Spec (.of k)) M : ℚ) =
        (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X M 3 : ℚ) := by
    intro M hMcoh
    have hvan3 : ∀ i : ℕ, 3 ≤ i →
        Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M i) = 0 := by
      intro i hi
      have hdim2 : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast hdimTop
      have hz := Stacks.AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le
        k (X ↘ Spec (.of k)) M hdim2 (by omega : 2 < i)
      have : Subsingleton (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M i) :=
        (ModuleCat.isZero_iff_subsingleton).mp hz
      exact Module.finrank_zero_of_subsingleton
    have hfinsupp : Function.HasFiniteSupport
        (fun i => (-1 : ℤ) ^ i * (Module.finrank k
          (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M i) : ℤ)) := by
      apply Set.Finite.subset (Finset.finite_toSet (Finset.range 3))
      intro i hi
      simp only [Function.mem_support, ne_eq] at hi
      by_contra hnot
      have h3i : 3 ≤ i := by
        by_contra hlt
        push Not at hlt
        exact hnot (Finset.mem_range.mpr hlt)
      rw [hvan3 i h3i] at hi
      simp at hi
    rw [Stacks.AlgebraicGeometry.eulerCharacteristic_eq_finsum, finsum_eq_sum _ hfinsupp,
      AlgebraicGeometry.Scheme.Modules.eulerCharBelow_def]
    push_cast
    have hsubset : hfinsupp.toFinset ⊆ Finset.range 3 := by
      intro i hi
      have hi' : i ∈ Function.support
          (fun i => (-1 : ℤ) ^ i * (Module.finrank k
            (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M i) : ℤ)) := by
        simpa using hi
      by_contra hnot
      have h3i : 3 ≤ i := by
        by_contra hlt
        push Not at hlt
        exact hnot (Finset.mem_range.mpr hlt)
      exact hi' (by simp [hvan3 i h3i])
    have hconv : (∑ i ∈ hfinsupp.toFinset, (-1 : ℚ) ^ i * (Module.finrank k
          (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M i) : ℚ)) =
        ∑ i ∈ Finset.range 3, (-1 : ℚ) ^ i * (Module.finrank k
          (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i) : ℚ) := by
      rw [← Finset.sum_subset hsubset (f := fun i => (-1 : ℚ) ^ i * (Module.finrank k
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i) : ℚ)) ?_]
      · apply Finset.sum_congr rfl
        intro i _
        rw [finrank_cohomologyOverField_eq_finrank_cohomology]
      · intro i _ hi
        have htz : (-1 : ℤ) ^ i * (Module.finrank k
            (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M i) : ℤ) = 0 := by
          by_contra hne
          apply hi
          have hsupp : i ∈ Function.support
              (fun i => (-1 : ℤ) ^ i * (Module.finrank k
                (Stacks.AlgebraicGeometry.cohomologyOverField k (X ↘ Spec (.of k)) M i) : ℤ)) := hne
          simpa using hsupp
        have hfin0 : Module.finrank k
            (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M i) = 0 := by
          rw [← finrank_cohomologyOverField_eq_finrank_cohomology]
          have hcast := (mul_eq_zero.mp htz).resolve_left (pow_ne_zero _ (by norm_num))
          exact_mod_cast hcast
        simp [hfin0]
    exact hconv
  obtain ⟨hTnat, hTm1, hTm2⟩ := singleTwist_tensorPowers L
  have hQnat : ∀ m : ℕ, Q.eval (fun _ => ((m : ℕ) : ℚ)) =
      (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X
        (TauCeti.tensorPow L m).obj 3 : ℚ) := by
    intro m
    have := Stacks.AlgebraicGeometry.twistedSheaf_isCoherent
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj ![L.obj]
      (fun _ => ((m : ℕ) : ℤ))
    have hv := hQval (fun _ => ((m : ℕ) : ℤ))
    have hfun : (fun _j : Fin 1 => (((m : ℤ)) : ℚ)) = (fun _ => ((m : ℕ) : ℚ)) := by
      funext j
      norm_num
    rw [hfun] at hv
    rw [hv, hχ, AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr k (hTnat m).some 3]
  have hQm1 : Q.eval (fun _ => (-1 : ℚ)) =
      (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X L.dual.obj 3 : ℚ) := by
    have := Stacks.AlgebraicGeometry.twistedSheaf_isCoherent
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj ![L.obj]
      (fun _ => (-1 : ℤ))
    have hv := hQval (fun _ => (-1 : ℤ))
    have hfun : (fun _j : Fin 1 => (((-1 : ℤ)) : ℚ)) = (fun _ => (-1 : ℚ)) := by
      funext j
      norm_num
    rw [hfun] at hv
    rw [hv, hχ, AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr k hTm1.some 3]
  have hQm2 : Q.eval (fun _ => (-2 : ℚ)) =
      (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X
        (L.dual.tensorProduct L.dual).obj 3 : ℚ) := by
    have := Stacks.AlgebraicGeometry.twistedSheaf_isCoherent
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj ![L.obj]
      (fun _ => (-2 : ℤ))
    have hv := hQval (fun _ => (-2 : ℤ))
    have hfun : (fun _j : Fin 1 => (((-2 : ℤ)) : ℚ)) = (fun _ => (-2 : ℚ)) := by
      funext j
      norm_num
    rw [hfun] at hv
    rw [hv, hχ, AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr k hTm2.some 3]
  have hQ0 : Q.eval (fun _ => (0 : ℚ)) =
      (AlgebraicGeometry.Scheme.Modules.eulerCharBelow k X
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj 3 : ℚ) := by
    have := Stacks.AlgebraicGeometry.twistedSheaf_isCoherent
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj ![L.obj]
      (fun _ => (0 : ℤ))
    have hv := hQval (fun _ => (0 : ℤ))
    have hfun : (fun _j : Fin 1 => (((0 : ℤ)) : ℚ)) = (fun _ => (0 : ℚ)) := by
      funext j
      norm_num
    rw [hfun] at hv
    have hT0iso : Stacks.AlgebraicGeometry.twistedSheaf
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj ![L.obj]
        (fun _ => (0 : ℤ)) ≅
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj :=
      Stacks.AlgebraicGeometry.twistedSheafZeroIso _ _
    rw [hv, hχ, AlgebraicGeometry.Scheme.Modules.eulerCharBelow_congr k hT0iso 3]
  have hQsecond : ∀ a : ℚ, Q.eval (fun _ => a + 2) - 2 * Q.eval (fun _ => a + 1) +
      Q.eval (fun _ => a) = 2 * Q.coeff (Finsupp.single 0 2) := by
    have hsuppQ : ∀ s ∈ Q.support, s 0 ≤ 2 := by
      rcases hQdeg with hQ0eq | hdeg
      · intro s hs
        rw [hQ0eq] at hs
        simp at hs
      · intro s hs
        have hle := MvPolynomial.le_totalDegree hs
        have hsupple : topologicalKrullDim
            (Stacks.SheafOfModules.supp (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj) ≤
            2 := by
          calc topologicalKrullDim
                (Stacks.SheafOfModules.supp (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial X).obj)
              ≤ topologicalKrullDim (Set.univ : Set X) :=
                Stacks.topologicalKrullDim_le_of_subset (Set.subset_univ _)
            _ = topologicalKrullDim X := Stacks.topologicalKrullDim_univ
            _ ≤ 2 := hdimTop
        have hdeg2 : Q.totalDegree ≤ 2 := by
          have hle2 : (Q.totalDegree : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) := by
            exact_mod_cast le_trans hdeg hsupple
          exact_mod_cast hle2
        have hsum : s.sum (fun _ e => e) = s 0 := by
          simp [Finsupp.sum_fintype]
        omega
    have hexp : ∀ x : ℚ, Q.eval (fun _ => x) =
        ∑ s ∈ Q.support, Q.coeff s * x ^ (s 0) := by
      intro x
      rw [MvPolynomial.eval_eq']
      apply Finset.sum_congr rfl
      intro s _
      simp
    intro a
    have hterm : ∀ s ∈ Q.support,
        Q.coeff s * ((a + 2) ^ (s 0) - 2 * (a + 1) ^ (s 0) + a ^ (s 0)) =
          if s = Finsupp.single 0 2 then 2 * Q.coeff s else 0 := by
      intro s hs
      have hle := hsuppQ s hs
      by_cases ha : s 0 = 2
      · have hs_eq : s = Finsupp.single 0 2 :=
          Finsupp.ext (Fin.forall_fin_one.mpr (by simp [ha]))
        rw [ite_eq_left hs_eq, hs_eq]
        simp only [Finsupp.single_eq_same]
        ring
      · have hsne : s ≠ Finsupp.single 0 2 := by
          intro he
          apply ha
          rw [he]
          simp
        rw [ite_eq_right hsne]
        have h0 : s 0 = 0 ∨ s 0 = 1 := by omega
        rcases h0 with h | h <;> rw [h] <;> simp only [pow_zero, pow_one] <;> ring
    calc Q.eval (fun _ => a + 2) - 2 * Q.eval (fun _ => a + 1) + Q.eval (fun _ => a)
        = ∑ s ∈ Q.support, Q.coeff s *
            ((a + 2) ^ (s 0) - 2 * (a + 1) ^ (s 0) + a ^ (s 0)) := by
          rw [hexp (a + 2), hexp (a + 1), hexp a, Finset.mul_sum, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro s _
          ring
      _ = ∑ s ∈ Q.support, (if s = Finsupp.single 0 2 then 2 * Q.coeff s else 0) :=
          Finset.sum_congr rfl hterm
      _ = 2 * Q.coeff (Finsupp.single 0 2) := by
          by_cases hmem : Finsupp.single 0 2 ∈ Q.support
          · have hsingle := Finset.sum_eq_single_of_mem (Finsupp.single 0 2) hmem
              (s := Q.support)
              (f := fun s => if s = Finsupp.single 0 2 then 2 * Q.coeff s else 0) (by
                intro t _ htne
                simp [htne])
            rwa [ite_eq_left rfl] at hsingle
          · have hc0 : Q.coeff (Finsupp.single 0 2) = 0 :=
              MvPolynomial.notMem_support_iff.mp hmem
            rw [hc0, mul_zero]
            apply Finset.sum_eq_zero
            intro t ht
            have htne : t ≠ Finsupp.single 0 2 := fun he => hmem (he ▸ ht)
            simp [htne]
  have keyQ : Q.eval (fun _ => (0 : ℚ)) - 2 * Q.eval (fun _ => (-1 : ℚ)) +
      Q.eval (fun _ => (-2 : ℚ)) = (e : ℚ) := by
    have h1 := hQsecond (-2)
    have h2 := hQsecond (N : ℚ)
    have e2 : ((N + 2 : ℕ) : ℚ) = (N : ℚ) + 2 := by push_cast; ring
    have e1 : ((N + 1 : ℕ) : ℚ) = (N : ℚ) + 1 := by push_cast; ring
    rw [← e2, ← e1, hQnat (N + 2), hQnat (N + 1), hQnat N] at h2
    have hz : (-2 : ℚ) + 2 = 0 := by norm_num
    have hm1 : (-2 : ℚ) + 1 = -1 := by norm_num
    rw [hz, hm1] at h1
    linarith [hdiffR, h1, h2]
  have hcast : ((TauCeti.AlgebraicGeometry.Chow.intersectionNumber k X L L : ℤ) : ℚ) =
      (e : ℚ) := by
    rw [TauCeti.AlgebraicGeometry.Chow.intersectionNumber_def]
    push_cast
    rw [← hQ0, ← hQm1, ← hQm2]
    linarith [keyQ]
  exact_mod_cast hcast

end HodgeAtoms

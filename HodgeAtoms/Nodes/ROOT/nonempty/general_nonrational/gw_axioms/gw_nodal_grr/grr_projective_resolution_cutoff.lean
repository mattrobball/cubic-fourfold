module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Oka.Algebra.Category.ModuleCat.ProjectiveDimension
public import Oka.RingTheory.Polynomial.ProjectiveDimension
public import StacksFrontier.CategoryTheory.FilteredDerived.Perfectness.HomologyTrace

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u

/-- Cut-off for finite projective resolutions over a commutative ring: if an `R`-module `M`
has a resolution of length `d` by finite projective modules, then in every resolution of `M`
by finite projective modules the syzygy `ker (Q_{i+1} → Q_i)` is finite projective once
`i ≥ d`. -/
theorem grrProjectiveResolution_cutoff_kernel
    {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (d : ℕ)
    (P : ℕ → ModuleCat.{u} R)
    (δP : ∀ i : ℕ, ↥(P (i + 1)) →ₗ[R] ↥(P i))
    (εP : ↥(P 0) →ₗ[R] M)
    (Q : ℕ → ModuleCat.{u} R)
    (δQ : ∀ i : ℕ, ↥(Q (i + 1)) →ₗ[R] ↥(Q i))
    (εQ : ↥(Q 0) →ₗ[R] M)
    (hPfin : ∀ i : ℕ, Module.Finite R ↥(P i))
    (hPproj : ∀ i : ℕ, Module.Projective R ↥(P i))
    (hPzero : ∀ i : ℕ, d < i → Subsingleton ↥(P i))
    (hPexact0 : Function.Exact (δP 0) εP)
    (hPexact : ∀ i : ℕ, Function.Exact (δP (i + 1)) (δP i))
    (hPsurj : Function.Surjective εP)
    (hQfin : ∀ i : ℕ, Module.Finite R ↥(Q i))
    (hQproj : ∀ i : ℕ, Module.Projective R ↥(Q i))
    (hQexact0 : Function.Exact (δQ 0) εQ)
    (hQexact : ∀ i : ℕ, Function.Exact (δQ (i + 1)) (δQ i))
    (hQsurj : Function.Surjective εQ)
    (i : ℕ) (hi : d ≤ i) :
    Module.Finite R (LinearMap.ker (δQ i)) ∧
      Module.Projective R (LinearMap.ker (δQ i)) := by
  classical
  have finite_projective_ker_codRestrict :
      ∀ {A B : Type u} [AddCommGroup A] [AddCommGroup B]
        [Module R A] [Module R B]
        (p : Submodule R B) (f : A →ₗ[R] B) (hp : ∀ x, f x ∈ p),
        Module.Finite R A → Module.Projective R A → Module.Projective R ↥p →
        Function.Surjective (LinearMap.codRestrict p f hp) →
        Module.Finite R (LinearMap.ker f) ∧
          Module.Projective R (LinearMap.ker f) := by
    intro A B _ _ _ _ p f hp hAfin hAproj hPproj hsurj
    haveI : Module.Finite R A := hAfin
    haveI : Module.Projective R A := hAproj
    haveI : Module.Projective R ↥p := hPproj
    have h := Stacks.CategoryTheory.FilteredDerived.finite_projective_ker_of_surjective
      (R := R) (c := LinearMap.codRestrict p f hp) hsurj
    have hker : LinearMap.ker (LinearMap.codRestrict p f hp) = LinearMap.ker f :=
      LinearMap.ker_codRestrict p f hp
    rw [hker] at h
    exact h
  have hpd_aux : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N]
      (P : ℕ → ModuleCat.{u} R)
      (δP : ∀ i : ℕ, ↥(P (i + 1)) →ₗ[R] ↥(P i))
      (εP : ↥(P 0) →ₗ[R] N),
      (∀ i : ℕ, Module.Projective R ↥(P i)) →
      (∀ i : ℕ, n < i → Subsingleton ↥(P i)) →
      Function.Exact (δP 0) εP →
      (∀ i : ℕ, Function.Exact (δP (i + 1)) (δP i)) →
      Function.Surjective εP →
      HasProjectiveDimensionLE (ModuleCat.of R N) n := by
    intro n
    induction n with
    | zero =>
      intro N _ _ P δP εP hproj hzero hex0 _hex hsurj
      have hP1 : Subsingleton ↥(P 1) := hzero 1 (Nat.succ_pos 0)
      have hδP0 : δP 0 = 0 := by
        ext x
        change δP 0 x = (0 : ↥(P 0))
        rw [Subsingleton.elim x 0, map_zero]
      have hinj : Function.Injective εP := by
        intro x y hxy
        have hmem : εP (x - y) = 0 := by
          rw [map_sub, hxy, sub_self]
        obtain ⟨z, hz⟩ := (hex0 (x - y)).mp hmem
        have hz0 : δP 0 z = 0 := by
          rw [hδP0]
          rfl
        have hsub : x - y = 0 := by
          rw [← hz, hz0]
        exact sub_eq_zero.mp hsub
      have e : ↥(P 0) ≃ₗ[R] N := LinearEquiv.ofBijective εP ⟨hinj, hsurj⟩
      haveI : Module.Projective R N := Module.Projective.of_equiv e
      exact (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero
        (ModuleCat.of R N)).1 inferInstance
    | succ n ih =>
      intro N _ _ P δP εP hproj hzero hex0 hex hsurj
      let K := LinearMap.ker εP
      let εK : ↥(P 1) →ₗ[R] ↥K :=
        LinearMap.codRestrict K (δP 0) fun x => (hex0 (δP 0 x)).2 ⟨x, rfl⟩
      have hsurjK : Function.Surjective εK := by
        intro y
        have hy : εP (y : ↥(P 0)) = 0 := y.property
        obtain ⟨x, hx⟩ := (hex0 (y : ↥(P 0))).mp hy
        refine ⟨x, ?_⟩
        apply Subtype.ext
        exact hx
      have hexK0 : Function.Exact (δP 1) εK := by
        intro y
        constructor
        · intro hy
          have hy0 : δP 0 y = 0 := by
            have hval := congrArg Subtype.val hy
            change δP 0 y = 0 at hval
            exact hval
          exact (hex 0 y).mp hy0
        · intro hy
          obtain ⟨z, hz⟩ := hy
          apply Subtype.ext
          have hz0 : δP 0 (δP 1 z) = 0 := (hex 0 (δP 1 z)).mpr ⟨z, rfl⟩
          rw [← hz]
          exact hz0
      let P' : ℕ → ModuleCat.{u} R := fun i => P (i + 1)
      let δP' : ∀ i : ℕ, ↥(P' (i + 1)) →ₗ[R] ↥(P' i) := fun i => δP (i + 1)
      have hzeroP' : ∀ i : ℕ, n < i → Subsingleton ↥(P' i) := by
        intro i hi'
        exact hzero (i + 1) (Nat.succ_lt_succ hi')
      have hKpd : HasProjectiveDimensionLE (ModuleCat.of R ↥K) n :=
        ih ↥K P' δP' εK (fun i => hproj (i + 1)) hzeroP'
          hexK0 (fun i => hex (i + 1)) hsurjK
      have hexSub : Function.Exact (Submodule.subtype K) εP := by
        simpa [K] using LinearMap.exact_subtype_ker_map εP
      haveI : Module.Projective R ↥(P 0) := hproj 0
      haveI : HasProjectiveDimensionLE (ModuleCat.of R ↥K) n := hKpd
      exact ModuleCat.hasProjectiveDimensionLE_succ_of_exact
        (K := ↥K) (P := ↥(P 0)) (N := N)
        (Submodule.subtype K) εP hexSub
        (fun _ _ h => Subtype.ext h) hsurj n
  have hcut_aux : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module R N]
      (Q : ℕ → ModuleCat.{u} R)
      (δQ : ∀ i : ℕ, ↥(Q (i + 1)) →ₗ[R] ↥(Q i))
      (εQ : ↥(Q 0) →ₗ[R] N),
      (∀ i : ℕ, Module.Finite R ↥(Q i)) →
      (∀ i : ℕ, Module.Projective R ↥(Q i)) →
      Function.Exact (δQ 0) εQ →
      (∀ i : ℕ, Function.Exact (δQ (i + 1)) (δQ i)) →
      Function.Surjective εQ →
      HasProjectiveDimensionLE (ModuleCat.of R N) n →
      ∀ i : ℕ, n ≤ i →
        Module.Finite R (LinearMap.ker (δQ i)) ∧
          Module.Projective R (LinearMap.ker (δQ i)) := by
    intro n
    induction n with
    | zero =>
      intro N _ _ Q δQ εQ hfin hproj hex0 hex hsurj hpd i hi0
      haveI : Module.Projective R N :=
        ModuleCat.projective_of_hasProjectiveDimensionLE_zero N
      let K0 := LinearMap.ker εQ
      have hK0 : Module.Finite R ↥K0 ∧ Module.Projective R ↥K0 := by
        haveI : Module.Finite R ↥(Q 0) := hfin 0
        haveI : Module.Projective R ↥(Q 0) := hproj 0
        exact Stacks.CategoryTheory.FilteredDerived.finite_projective_ker_of_surjective
          (R := R) (C := ↥(Q 0)) (D := N) (c := εQ) hsurj
      clear hi0
      induction i with
      | zero =>
        let f0 : ↥(Q 1) →ₗ[R] ↥K0 :=
          LinearMap.codRestrict K0 (δQ 0) fun x => (hex0 (δQ 0 x)).2 ⟨x, rfl⟩
        have hsurj0 : Function.Surjective f0 := by
          intro y
          have hy : εQ (y : ↥(Q 0)) = 0 := y.property
          obtain ⟨x, hx⟩ := (hex0 (y : ↥(Q 0))).mp hy
          refine ⟨x, ?_⟩
          apply Subtype.ext
          exact hx
        exact finite_projective_ker_codRestrict
          (A := ↥(Q 1)) (B := ↥(Q 0))
          K0 (δQ 0) (fun x => (hex0 (δQ 0 x)).2 ⟨x, rfl⟩)
          (hfin 1) (hproj 1) hK0.2 hsurj0
      | succ i ihZ =>
        let f : ↥(Q (i + 2)) →ₗ[R] ↥(LinearMap.ker (δQ i)) :=
          LinearMap.codRestrict (LinearMap.ker (δQ i)) (δQ (i + 1))
            fun x => (hex i (δQ (i + 1) x)).2 ⟨x, rfl⟩
        have hsurjf : Function.Surjective f := by
          intro y
          have hy : δQ i (y : ↥(Q (i + 1))) = 0 := y.property
          obtain ⟨x, hx⟩ := (hex i (y : ↥(Q (i + 1)))).mp hy
          refine ⟨x, ?_⟩
          apply Subtype.ext
          exact hx
        exact finite_projective_ker_codRestrict
          (A := ↥(Q (i + 2))) (B := ↥(Q (i + 1)))
          (LinearMap.ker (δQ i)) (δQ (i + 1))
          (fun x => (hex i (δQ (i + 1) x)).2 ⟨x, rfl⟩)
          (hfin (i + 2)) (hproj (i + 2)) ihZ.2 hsurjf
    | succ n ih =>
      intro N _ _ Q δQ εQ hfin hproj hex0 hex hsurj hpd i hi
      cases i with
      | zero =>
        have hcontra : n + 1 ≤ 0 := hi
        exact (Nat.not_succ_le_zero n hcontra).elim
      | succ j =>
        have hnj : n ≤ j := Nat.le_of_succ_le_succ hi
        let K := LinearMap.ker εQ
        have hexSub : Function.Exact (Submodule.subtype K) εQ := by
          simpa [K] using LinearMap.exact_subtype_ker_map εQ
        haveI : Module.Projective R ↥(Q 0) := hproj 0
        haveI : HasProjectiveDimensionLE (ModuleCat.of R N) (n + 1) := hpd
        have hKpd : HasProjectiveDimensionLE (ModuleCat.of R ↥K) n :=
          ModuleCat.hasProjectiveDimensionLE_of_exact
            (K := ↥K) (P := ↥(Q 0)) (N := N)
            (Submodule.subtype K) εQ hexSub
            (fun _ _ h => Subtype.ext h) hsurj n
        let Q' : ℕ → ModuleCat.{u} R := fun k => Q (k + 1)
        let δQ' : ∀ k : ℕ, ↥(Q' (k + 1)) →ₗ[R] ↥(Q' k) := fun k => δQ (k + 1)
        let εK : ↥(Q' 0) →ₗ[R] ↥K :=
          LinearMap.codRestrict K (δQ 0) fun x => (hex0 (δQ 0 x)).2 ⟨x, rfl⟩
        have hsurjK : Function.Surjective εK := by
          intro y
          have hy : εQ (y : ↥(Q 0)) = 0 := y.property
          obtain ⟨x, hx⟩ := (hex0 (y : ↥(Q 0))).mp hy
          refine ⟨x, ?_⟩
          apply Subtype.ext
          exact hx
        have hexK0 : Function.Exact (δQ' 0) εK := by
          intro y
          constructor
          · intro hy
            have hy0 : δQ 0 y = 0 := by
              have hval := congrArg Subtype.val hy
              change δQ 0 y = 0 at hval
              exact hval
            exact (hex 0 y).mp hy0
          · intro hy
            obtain ⟨z, hz⟩ := hy
            apply Subtype.ext
            have hz0 : δQ 0 (δQ 1 z) = 0 := (hex 0 (δQ 1 z)).mpr ⟨z, rfl⟩
            rw [← hz]
            exact hz0
        have hshifted := ih ↥K Q' δQ' εK
          (fun k => hfin (k + 1)) (fun k => hproj (k + 1))
          hexK0 (fun k => hex (k + 1)) hsurjK hKpd
        exact hshifted j hnj
  have hpd : HasProjectiveDimensionLE (ModuleCat.of R M) d :=
    hpd_aux d M P δP εP hPproj hPzero hPexact0 hPexact hPsurj
  exact hcut_aux d M Q δQ εQ hQfin hQproj hQexact0 hQexact hQsurj hpd i hi

end HodgeAtoms.Stack

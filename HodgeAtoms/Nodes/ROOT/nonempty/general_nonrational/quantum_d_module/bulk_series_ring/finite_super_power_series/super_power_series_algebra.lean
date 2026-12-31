module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.signed_coefficient_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.coefficient_ring
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Algebra.Algebra.TransferInstance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra.graded_completion_identification.completion_isomorphism.child2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial
public section
open scoped TensorProduct
universe u_R u_J
/-- Truncation is a graded `R`-algebra isomorphism onto the direct sum of the inverse
limits of `A_w / (F^N A ∩ A_w)`, with its natural addition and quotient product.
The canonical scalar map sends every homogeneous `r ∈ 𝒜 n` to
`DirectSum.of n (unit n r)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.super_power_series_algebra"]
theorem HodgeAtoms.superPowerSeriesAlgebra
    {R : Type u_R} [CommRing R] [Algebra ℂ R]
    (𝒜 : ℤ → Submodule ℂ R) [GradedAlgebra 𝒜]
    {J : Type u_J} [Fintype J] [LinearOrder J]
    (d : J → ℤ) (ε : J → ZMod 2)
    (oddPieceZero : ∀ n : ℤ, Odd n → 𝒜 n = ⊥)
    (degreeParity : ∀ j : J, (d j : ZMod 2) = ε j) :
    let F := HodgeAtoms.signedCoefficientFamily 𝒜 d ε oddPieceZero degreeParity
    let unit : ∀ n : ℤ, 𝒜 n →
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (n - Finsupp.weight d I.1) :=
      fun n r I => if h : I.1 = 0 then ⟨r.1, by rw [h, map_zero, sub_zero]; exact r.2⟩ else 0
    let e : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} →
        MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ) :=
      fun I => MvPolynomial.monomial (I.1.subtypeDomain fun j => ε j = 0) (1 : ℂ) ⊗ₜ
        (Finsupp.basisSingleOne (R := ℂ) (ι := {j : J // ε j = 1})).ExteriorAlgebra
          (Finset.univ.filter fun j : {j : J // ε j = 1} => I.1 j.1 = 1)
    letI : AddCommGroup (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) := inferInstance
    letI : Module ℂ (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) := inferInstance
    let Aw : ℤ → Submodule ℂ (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) := fun w =>
      Submodule.span ℂ {x | ∃ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
        ∃ r ∈ 𝒜 (w - Finsupp.weight d I.1), x = r ⊗ₜ e I}
    let FN : ℕ → Submodule ℂ (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) := fun N =>
      Submodule.span ℂ {x | ∃ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
        N ≤ I.1.degree ∧ ∃ r : R, x = r ⊗ₜ e I}
    let Φ : ∀ w : ℤ, (∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) → ∀ N : ℕ, (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) ⧸ FN N :=
      fun w a N => Submodule.Quotient.mk (∑ I ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm
          fun _ : J => N)).filter (fun I => I.degree < N),
          if h : ∀ j, ε j = 1 → I j ≤ 1 then ((a ⟨I, h⟩ : R) ⊗ₜ e ⟨I, h⟩) else 0)
    (∀ K : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
      {p : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} × {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} | p.1.1 + p.2.1 = K.1}.Finite) ∧
    (∃ g : DirectSum.GRing (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)),
      letI := g
      (∀ w v (a : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w) (b : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v),
        GradedMonoid.GMul.mul (A := (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1))) a b = F.2.2.2.2.2 w v a b) ∧
      (∀ w v (a : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w) (b : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v),
        DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a * DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v b =
          if Odd w ∧ Odd v then -(DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v b * DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a)
          else DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v b * DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a) ∧
      (∀ w (a : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w) I, (a I : R) ≠ 0 →
        (w : ZMod 2) = ∑ j, ε j * (I.1 j : ZMod 2)) ∧
      ∃ ι : R →+* DirectSum ℤ (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)),
        (∀ n (r : 𝒜 n), ι r = DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) n (unit n r)) ∧
        ∃ hcentral : ∀ r x, ι r * x = x * ι r,
        letI := ι.toAlgebra' hcentral
        let hFN : Antitone FN := by
          intro N M h
          apply Submodule.span_mono
          rintro x ⟨I, hi, r, rfl⟩
          exact ⟨I, h.trans hi, r, rfl⟩
        let T : ∀ w : ℤ, ℕ → Submodule ℂ (Aw w) :=
          fun w N => (FN N).comap (Aw w).subtype
        let L : ∀ w : ℤ, Submodule ℂ (∀ N : ℕ, (↥(Aw w) ⧸ T w N)) :=
          fun w => (⨅ N, ⨅ M, ⨅ h : N ≤ M,
          LinearMap.ker ((Submodule.factor
            (Submodule.comap_mono (f := (Aw w).subtype) (hFN h))).comp
              (LinearMap.proj (R := ℂ) (φ := fun N => (↥(Aw w) ⧸ T w N)) M) -
                LinearMap.proj (R := ℂ) (φ := fun N => (↥(Aw w) ⧸ T w N)) N) :
          Submodule ℂ (∀ N, (↥(Aw w) ⧸ T w N)))
        ∃ E : ∀ w, (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w ≃+ L w,
          (∀ w (a : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w) N,
            (T w N).mapQ (FN N) (Aw w).subtype le_rfl ((E w a).1 N) = Φ w a N) ∧
          (let U := DirectSum.congrAddEquiv E
           let Ue := U.toEquiv
           let oldAdd : Add (DirectSum ℤ (fun w => L w)) := inferInstance
           ∃ ringT : Ring (DirectSum ℤ (fun w => L w)),
             (∀ x y, @Add.add _ ringT.toAdd x y = @Add.add _ oldAdd x y) ∧
           letI := ringT
           ∃ algebraT : Algebra R (DirectSum ℤ (fun w => L w)),
           letI := algebraT
        (∀ n (r : 𝒜 n),
          algebraT.algebraMap (r : R) =
            DirectSum.of (fun w => L w) n (E n (unit n r))) ∧
           ∃ Ψ : DirectSum ℤ (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) ≃ₐ[R] DirectSum ℤ (fun w => L w),
             (∀ x, Ψ x = Ue x) ∧
             (∀ w (a : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w), Ψ (DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a) =
               DirectSum.of (fun w => L w) w (E w a)) ∧
             (∀ w v (a : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w) (b : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v),
               DirectSum.of (fun w => L w) w (E w a) *
                 DirectSum.of (fun w => L w) v (E v b) =
               DirectSum.of (fun w => L w) (w + v) (E (w + v) (F.2.2.2.2.2 w v a b))) ∧
             (∀ w v (a : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w) (b : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) v) N (x : Aw w) (y : Aw v),
               (Submodule.Quotient.mk x.1 : _ ⧸ FN N) =
                 (T w N).mapQ (FN N) (Aw w).subtype le_rfl ((E w a).1 N) →
               (Submodule.Quotient.mk y.1 : _ ⧸ FN N) =
                 (T v N).mapQ (FN N) (Aw v).subtype le_rfl ((E v b).1 N) →
               (Submodule.Quotient.mk (x.1 * y.1) : _ ⧸ FN N) =
                 (T (w + v) N).mapQ (FN N) (Aw (w + v)).subtype le_rfl
                   ((E (w + v) (F.2.2.2.2.2 w v a b)).1 N)) ∧
             (∀ n (r : 𝒜 n) N,
               (T n N).mapQ (FN N) (Aw n).subtype le_rfl ((E n (unit n r)).1 N) =
                 Submodule.Quotient.mk ((r : R) ⊗ₜ (1 : _))))) := by
  classical
  intro F unit e
  let _ : AddCommGroup (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) := inferInstance
  let _ : Module ℂ (R ⊗[ℂ] (MvPolynomial {j : J // ε j = 0} ℂ ⊗[ℂ] ExteriorAlgebra ℂ ({j : J // ε j = 1} →₀ ℂ))) := inferInstance
  intro Aw FN Φ
  have finiteCoeff : ∀ K : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
      {p : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} ×
        {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} | p.1.1 + p.2.1 = K.1}.Finite := by
    intro K
    refine (((Finset.antidiagonal K.1).finite_toSet.preimage
      (f := fun p : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} ×
        {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} => (p.1.1, p.2.1)) ?_)).subset ?_
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    · intro p hp
      simpa using hp
  have facts := HodgeAtoms.gradedCompletionIdentification_coefficientRing 𝒜 d ε oddPieceZero degreeParity
  let g := facts.choose
  have hmul := facts.choose_spec.1
  let ι := facts.choose_spec.2.1.choose
  have hι := facts.choose_spec.2.1.choose_spec.1
  have hιOld : ∀ (n : ℤ) (r : 𝒜 n),
      ι r = DirectSum.of (fun w : ℤ =>
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
          𝒜 (w - Finsupp.weight d I.1)) n (unit n r) := by
    intro n r
    have hι' : ι r = DirectSum.of (fun w : ℤ =>
        ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
          𝒜 (w - Finsupp.weight d I.1)) n
          (Pi.single ⟨0, by intro _ _; simp⟩ ⟨r.1, by simp⟩) := by
      simpa only [ι] using hι n r
    rw [hι']
    congr 1
    funext I
    by_cases h : I.1 = 0
    · have hI : I = ⟨0, by intro _ _; simp⟩ := Subtype.ext h
      subst I
      simp [unit]
    · let zeroIndex : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1} :=
        ⟨0, by intro _ _; simp⟩
      have hne : I ≠ zeroIndex := by
        intro hI
        apply h
        exact congrArg Subtype.val hI
      simp [unit, zeroIndex, hne, h]
  have hcentral := facts.choose_spec.2.1.choose_spec.2
  have hsuper := facts.choose_spec.2.2.1
  have hparity := facts.choose_spec.2.2.2
  let _ := g
  refine ⟨finiteCoeff, g, hmul, hsuper, hparity, ι, hιOld, hcentral, ?_⟩
  let _ := ι.toAlgebra' hcentral
  intro hFN T L
  let _ : ∀ w N, AddCommGroup (↥(Aw w) ⧸ T w N) := fun w N => Submodule.Quotient.addCommGroup (T w N)
  let _ : ∀ w, AddCommGroup (L w) := fun w => Submodule.addCommGroup (L w)
  have compFacts := HodgeAtoms.gradedCompletionIdentification_completionIsomorphism_components
    𝒜 d ε oddPieceZero degreeParity
  have hrep := compFacts.1
  have hcompat := compFacts.2.1
  have hadd := compFacts.2.2.1
  have hunique := compFacts.2.2.2.1
  have hprod := compFacts.2.2.2.2.1
  have hunit := compFacts.2.2.2.2.2
  have hzero (w : ℤ) : Φ w 0 = 0 := by
    have h : Φ w 0 + Φ w 0 = Φ w 0 := by
      simpa only [add_zero] using (hadd w 0 0).symm
    exact add_left_cancel (h.trans (add_zero _).symm)
  let φ (w : ℤ) : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w →+ ∀ N, _ ⧸ FN N := { toFun := Φ w, map_zero' := hzero w, map_add' := hadd w }
  have quotientCompletionComparison
      {M C : Type (max u_R u_J)} [AddCommGroup M] [Module ℂ M] [AddCommGroup C]
      (P : Submodule ℂ M) (Q : ℕ → Submodule ℂ M) (hQ : Antitone Q)
      (φ : C →+ ∀ N, M ⧸ Q N)
      (hrep : ∀ a N, ∃ y ∈ P, (Submodule.Quotient.mk y : M ⧸ Q N) = φ a N)
      (hcompat : ∀ a N K, N ≤ K → ∀ y : M,
        (Submodule.Quotient.mk y : M ⧸ Q K) = φ a K →
        (Submodule.Quotient.mk y : M ⧸ Q N) = φ a N)
      (hunique : ∀ x : ∀ N, M ⧸ Q N,
        (∀ N, ∃ y ∈ P, (Submodule.Quotient.mk y : M ⧸ Q N) = x N) →
        (∀ N K, N ≤ K → ∀ y : M,
          (Submodule.Quotient.mk y : M ⧸ Q K) = x K →
          (Submodule.Quotient.mk y : M ⧸ Q N) = x N) → ∃! a, φ a = x) :
      let T := fun N => (Q N).comap P.subtype
      let L : Submodule ℂ (∀ N, P ⧸ T N) :=
        ⨅ N, ⨅ K, ⨅ h : N ≤ K,
          LinearMap.ker ((Submodule.factor (Submodule.comap_mono (f := P.subtype) (hQ h))).comp
            (LinearMap.proj (R := ℂ) (φ := fun N => P ⧸ T N) K) -
            LinearMap.proj (R := ℂ) (φ := fun N => P ⧸ T N) N)
      ∃ E : C ≃+ L, ∀ a N,
        (T N).mapQ (Q N) P.subtype le_rfl ((E a).1 N) = φ a N := by
    classical
    intro T L
    let embed (N : ℕ) : P ⧸ T N →ₗ[ℂ] M ⧸ Q N :=
      (T N).mapQ (Q N) P.subtype le_rfl
    have hinj (N : ℕ) : Function.Injective (embed N) := by
      intro x y h
      induction x using Submodule.Quotient.induction_on with | _ x =>
        induction y using Submodule.Quotient.induction_on with | _ y =>
          apply (Submodule.Quotient.eq _).mpr
          change (x : M) - (y : M) ∈ Q N
          exact (Submodule.Quotient.eq (Q N)).mp h
    have mem_iff (x : ∀ N, P ⧸ T N) : x ∈ L ↔
        ∀ N K (h : N ≤ K),
          Submodule.factor (Submodule.comap_mono (f := P.subtype) (hQ h)) (x K) = x N := by
      simp only [L, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, sub_eq_zero]
    have comm (N K : ℕ) (h : N ≤ K) (x : P ⧸ T K) :
        embed N (Submodule.factor (Submodule.comap_mono (f := P.subtype) (hQ h)) x) =
          Submodule.factor (hQ h) (embed K x) := by
      induction x using Submodule.Quotient.induction_on with | _ x => rfl
    have lift_exists (a : C) : ∃ x : L, ∀ N, embed N (x.1 N) = φ a N := by
      choose y hy he using hrep a
      let x : ∀ N, P ⧸ T N := fun N => Submodule.Quotient.mk ⟨y N, hy N⟩
      refine ⟨⟨x, (mem_iff x).mpr ?_⟩, fun N => he N⟩
      intro N K h
      apply hinj N
      rw [comm N K h]
      change Submodule.Quotient.mk (y K) = Submodule.Quotient.mk (y N)
      exact (hcompat a N K h (y K) (he K)).trans (he N).symm
    choose f hf using lift_exists
    have f_inj : Function.Injective f := by
      intro a b h
      have he : φ b = φ a := by
        funext N
        rw [← hf b N, ← hf a N, h]
      exact (((hunique (φ a) (hrep a) (hcompat a)).choose_spec.2 b he).trans
        ((hunique (φ a) (hrep a) (hcompat a)).choose_spec.2 a rfl).symm).symm
    have f_surj : Function.Surjective f := by
      intro x
      let z : ∀ N, M ⧸ Q N := fun N => embed N (x.1 N)
      have hzrep : ∀ N, ∃ y ∈ P, (Submodule.Quotient.mk y : M ⧸ Q N) = z N := by
        intro N
        dsimp only [z]
        induction x.1 N using Submodule.Quotient.induction_on with | _ y =>
          exact ⟨y.1, y.2, rfl⟩
      have hzcompat : ∀ N K, N ≤ K → ∀ y : M,
          (Submodule.Quotient.mk y : M ⧸ Q K) = z K →
          (Submodule.Quotient.mk y : M ⧸ Q N) = z N := by
        intro N K h y hy
        calc
          Submodule.Quotient.mk y = Submodule.factor (hQ h) (Submodule.Quotient.mk y) := rfl
          _ = Submodule.factor (hQ h) (z K) := congrArg _ hy
          _ = z N := by
            rw [← comm N K h]
            exact congrArg (embed N) ((mem_iff x.1).mp x.2 N K h)
      obtain ⟨a, ha, _⟩ := hunique z hzrep hzcompat
      refine ⟨a, Subtype.ext (funext fun N => hinj N ?_)⟩
      rw [hf, congrFun ha N]
    let fhom : C →+ L :=
      { toFun := f
        map_zero' := by
          apply Subtype.ext
          funext N
          apply hinj N
          simp only [hf, map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
        map_add' := by
          intro a b
          apply Subtype.ext
          funext N
          apply hinj N
          simp only [hf, map_add, AddMemClass.coe_add, Pi.add_apply] }
    exact ⟨AddEquiv.ofBijective fhom ⟨f_inj, f_surj⟩, hf⟩
  have comparison := fun w => quotientCompletionComparison (Aw w) FN hFN (φ w)
    (hrep w) (hcompat w) (hunique w)
  let E := fun w => (comparison w).choose
  have hE := fun w => (comparison w).choose_spec
  refine ⟨E, hE, ?_⟩
  intro U Ue oldAdd
  let ringT := Ue.symm.ring
  let _ := ringT
  have hRingAdd : ∀ x y, @Add.add _ ringT.toAdd x y = @Add.add _ oldAdd x y := by
    intro x y
    change U (U.symm x + U.symm y) = x + y
    simp only [map_add, U.apply_symm_apply]
  let algebraT := Ue.symm.algebra R
  let _ := algebraT
  let Ψ : DirectSum ℤ
      (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) ≃ₐ[R]
      DirectSum ℤ (fun w => L w) :=
    { toEquiv := Ue
      map_mul' := fun x y => by
        change Ue (x * y) = Ue (Ue.symm (Ue x) * Ue.symm (Ue y))
        simp
      map_add' := U.map_add
      map_smul' := fun r x => by
        change Ue (r • x) = Ue (r • Ue.symm (Ue x))
        simp }
  have hΨ : ∀ x, Ψ x = Ue x := fun _ => rfl
  refine ⟨ringT, hRingAdd, algebraT, ?_⟩
  let _ := ringT
  let _ := algebraT
  have hof (w : ℤ) (a : (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w) : Ψ (DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a) =
      DirectSum.of (fun w => L w) w (E w a) := by
    exact (hΨ (DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) w a)).trans (DirectSum.map_of (fun i => (E i).toAddMonoidHom) w a)
  have htargetScalar (n : ℤ) (r : 𝒜 n) :
      algebraT.algebraMap (r : R) =
        DirectSum.of (fun w => L w) n (E n (unit n r)) := by
    calc
      algebraT.algebraMap (r : R) = Ψ (algebraMap R (DirectSum ℤ
          (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
            𝒜 (w - Finsupp.weight d I.1))) (r : R)) := rfl
      _ = Ψ (DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
          𝒜 (w - Finsupp.weight d I.1)) n (unit n r)) := by
        congr 1
        change ι (r : R) = DirectSum.of
          (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1},
            𝒜 (w - Finsupp.weight d I.1)) n (unit n r)
        exact hιOld n r
      _ = DirectSum.of (fun w => L w) n (E n (unit n r)) := hof n (unit n r)
  refine ⟨htargetScalar, Ψ, hΨ, hof, ?_, ?_, ?_⟩
  · intro w v a b
    have hs := (DirectSum.of_mul_of (A := (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1))) a b).trans
      (congrArg (DirectSum.of (fun w : ℤ => ∀ I : {I : J →₀ ℕ // ∀ j, ε j = 1 → I j ≤ 1}, 𝒜 (w - Finsupp.weight d I.1)) (w + v)) (hmul w v a b))
    exact (congrArg₂ (fun x y => x * y) (hof w a).symm (hof v b).symm).trans
      ((map_mul Ψ _ _).symm.trans ((congrArg Ψ hs).trans
        (hof (w + v) (F.2.2.2.2.2 w v a b))))
  · intro w v a b N x y hx hy
    exact (hprod w v a b N x y x.2 y.2
      (hx.trans (hE w a N)) (hy.trans (hE v b N))).trans
        (hE (w + v) (F.2.2.2.2.2 w v a b) N).symm
  · intro n r N
    exact (hE n (unit n r) N).trans (hunit n r N).symm

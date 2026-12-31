module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.MvPolynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition_public.projectiveComplexPoints

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section



/-- Projective Nullstellensatz for closed subschemes of `ℙⁿ_ℂ`: if `i : Y ⟶ ℙⁿ_ℂ` is a closed
immersion and `[v] ∈ Y(ℂ)` for a nonzero vector `v`, then some point `y` of `Y` maps to the
homogeneous prime of forms vanishing at `v` (for every `d` and every `f` of degree `d`, `f` lies in
the homogeneous prime of `i y` iff `f(v) = 0`). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition.exists_point_of_complex_point"]
theorem exists_point_of_mem_projectiveComplexPoints (n : ℕ) {Y : Scheme.{0}}
    (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) [IsClosedImmersion i]
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (h : Projectivization.mk ℂ v hv ∈ projectiveComplexPoints n i) :
    ∃ y : Y, ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
        (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d),
    f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          from i y).asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0 := open HomogeneousLocalization ProjectiveSpectrum Proj in by
    classical
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
    obtain ⟨j, hj⟩ : ∃ j : Fin (n + 1), v j ≠ 0 := by
      by_contra hzero
      push Not at hzero
      exact hv (funext fun j => hzero j)
    let xj : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X j
    have hxj : xj ∈ A 1 := by
      simpa [A, xj, MvPolynomial.mem_homogeneousSubmodule] using
        MvPolynomial.isHomogeneous_X ℂ j
    let ev : MvPolynomial (Fin (n + 1)) ℂ →+* ℂ := MvPolynomial.eval v
    have hevj : ev xj = v j := by simp [ev, xj]
    let evAway : HomogeneousLocalization.Away A xj →+* ℂ :=
      (IsLocalization.Away.lift (S := Localization.Away xj) xj
        (show IsUnit (ev xj) by rw [hevj]; exact isUnit_iff_ne_zero.mpr hj)).comp
        (algebraMap (HomogeneousLocalization.Away A xj) (Localization.Away xj))
    let q := PrimeSpectrum.mk (RingHom.ker evAway) (RingHom.ker_isPrime evAway)
    let pChart := ProjIsoSpecTopComponent.FromSpec.toFun hxj Nat.one_pos q
    let p : ProjectiveSpectrum A := pChart.1
    have hpEval : ∀ d (f : MvPolynomial (Fin (n + 1)) ℂ)
        (hf : f ∈ A d), f ∈ p.asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0 := by
      intro d f hf
      change f ∈ ProjIsoSpecTopComponent.FromSpec.carrier hxj q ↔ _
      rw [ProjIsoSpecTopComponent.FromSpec.mem_carrier_iff_of_mem hxj Nat.one_pos q f hf]
      change _ ∈ RingHom.ker evAway ↔ _
      simp only [RingHom.mem_ker]
      simp only [evAway, RingHom.coe_comp, Function.comp_apply,
        HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mk]
      rw [Localization.awayLift_mk ev xj (f ^ 1) (v j)⁻¹
        (by rw [hevj]; exact mul_inv_cancel₀ hj) d]
      simp only [pow_one]
      constructor
      · intro hzero
        exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ (inv_ne_zero hj))
      · intro hzero
        rw [show ev f = 0 by simpa [ev] using hzero]
        simp
    have hclosed : IsClosed (Set.range i) :=
      (IsClosedImmersion.isClosedEmbedding i).isClosed_range
    have hpRange : p ∈ Set.range i := by
      by_contra hpnot
      have hopen : IsOpen ((Set.range i)ᶜ) := hclosed.isOpen_compl
      have hpmem : p ∈ ((Set.range i)ᶜ) := (Set.mem_compl_iff (Set.range i) p).2 hpnot
      obtain ⟨_, ⟨a, rfl⟩, hpa, hsub⟩ :=
        (ProjectiveSpectrum.isTopologicalBasis_basic_opens A).exists_subset_of_mem_open
          hpmem hopen
      have hxjp : xj ∉ p.asHomogeneousIdeal := by
        intro hxjp
        have := (hpEval 1 xj hxj).mp hxjp
        exact hj (by simpa [ev, xj] using this)
      have hprod : p ∈ ProjectiveSpectrum.basicOpen A (a * xj) := by
        rw [ProjectiveSpectrum.basicOpen_mul]
        exact ⟨hpa, hxjp⟩
      have hprod_sub :
          (ProjectiveSpectrum.basicOpen A (a * xj) : Set (ProjectiveSpectrum A)) ⊆
            (Set.range i)ᶜ := by
        apply Set.Subset.trans ?_ hsub
        rw [ProjectiveSpectrum.basicOpen_mul]
        exact Set.inter_subset_left
      rw [ProjectiveSpectrum.basicOpen_eq_union_of_projection A (a * xj)] at hprod
      obtain ⟨d, hpf⟩ := (TopologicalSpace.Opens.mem_iSup).mp hprod
      let f : MvPolynomial (Fin (n + 1)) ℂ := GradedRing.proj A d (a * xj)
      have hf : f ∈ A d := by
        change (DirectSum.decompose A (a * xj) d : MvPolynomial (Fin (n + 1)) ℂ) ∈ A d
        exact (DirectSum.decompose A (a * xj) d).property
      have hpf' : p ∈ ProjectiveSpectrum.basicOpen A f := by
        simpa [f] using hpf
      have hfnot : f ∉ p.asHomogeneousIdeal :=
        (ProjectiveSpectrum.mem_basicOpen A f p).mp hpf'
      have hfbasic :
          (ProjectiveSpectrum.basicOpen A f : Set (ProjectiveSpectrum A)) ⊆
            (Set.range i)ᶜ := by
        intro z hz
        have hzd : z ∈ ProjectiveSpectrum.basicOpen A (GradedRing.proj A d (a * xj)) := by
          simpa [f] using hz
        have hzprod : z ∈ ProjectiveSpectrum.basicOpen A (a * xj) := by
          rw [ProjectiveSpectrum.basicOpen_eq_union_of_projection A (a * xj)]
          exact (TopologicalSpace.Opens.mem_iSup).2 ⟨d, hzd⟩
        exact hprod_sub hzprod
      have hfzeroOnRange (y : Y) : f ∈ (i y).asHomogeneousIdeal := by
        by_contra hfnoty
        have hyopen : (i y) ∈ ProjectiveSpectrum.basicOpen A f :=
          (ProjectiveSpectrum.mem_basicOpen A f (i y)).mpr hfnoty
        have hyrange : (i y) ∈ Set.range i := ⟨y, rfl⟩
        have : (i y) ∈ (Set.range i)ᶜ := hfbasic hyopen
        exact (Set.mem_compl_iff (Set.range i) (i y)).1 this hyrange
      have hdisj : i ⁻¹ᵁ Proj.basicOpen A f = ⊥ := by
        ext y
        constructor
        · intro hy
          change i y ∈ Proj.basicOpen A f at hy
          exact False.elim ((Proj.mem_basicOpen A f (i y)).mp hy (hfzeroOnRange y))
        · intro hy
          exact False.elim hy
      have hproj0 : GradedRing.proj A 0 (a * xj) = 0 := by
        rw [← DirectSum.sum_support_decompose A a, Finset.sum_mul, map_sum]
        apply Finset.sum_eq_zero
        intro k hk
        have hmem :
            (DirectSum.decompose A a k : MvPolynomial (Fin (n + 1)) ℂ) * xj ∈ A (k + 1) := by
          simpa using SetLike.GradedMul.mul_mem (DirectSum.decompose A a k).property hxj
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne A hmem (by omega)]
      have hfdpos : 0 < d := by
        by_contra hd
        have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
        have hzero : f = 0 := by
          unfold f
          rw [hd0]
          exact hproj0
        exact hfnot (by rw [hzero]; exact zero_mem _)
      have hnil (k : Fin (n + 1)) :
          IsNilpotent ((pullback.snd i
            (Proj.awayι A (MvPolynomial.X k)
              (by simpa [A, MvPolynomial.mem_homogeneousSubmodule] using
                MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos)).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away A
              (MvPolynomial.X k)))).inv
              (HomogeneousLocalization.Away.mk A
                (by simpa [A, MvPolynomial.mem_homogeneousSubmodule] using
                  MvPolynomial.isHomogeneous_X ℂ k) d f (by simpa using hf)))) := by
        let xk : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X k
        have hxk : xk ∈ A 1 := by
          simpa [A, xk, MvPolynomial.mem_homogeneousSubmodule] using
            MvPolynomial.isHomogeneous_X ℂ k
        let uk := Proj.awayι A xk hxk Nat.one_pos
        let Zk := pullback i uk
        let gk := pullback.snd i uk
        let bk : HomogeneousLocalization.Away A xk :=
          HomogeneousLocalization.Away.mk A hxk d f (by simpa using hf)
        let rk : Γ(Spec (CommRingCat.of (HomogeneousLocalization.Away A xk)), ⊤) :=
          (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away A xk))).inv bk
        have haway : uk ⁻¹ᵁ Proj.basicOpen A f =
            (Spec (CommRingCat.of (HomogeneousLocalization.Away A xk))).basicOpen rk := by
          rw [basicOpen_eq_of_affine]
          simpa [uk, bk, rk, HomogeneousLocalization.Away.isLocalizationElem,
            HomogeneousLocalization.Away.mk, HomogeneousLocalization.mk, pow_one] using
            (Proj.awayι_preimage_basicOpen (𝒜 := A) (f := xk) (g := f)
              hxk Nat.one_pos hf hfdpos)
        have hpre : gk ⁻¹ᵁ (Spec (CommRingCat.of
            (HomogeneousLocalization.Away A xk))).basicOpen rk = ⊥ := by
          rw [← haway, ← Scheme.Hom.comp_preimage, ← pullback.condition,
            Scheme.Hom.comp_preimage, hdisj]
          simp
        have hbas : Zk.basicOpen (gk.appTop rk) = ⊥ := by
          rw [← Scheme.Hom.preimage_basicOpen_top]
          exact hpre
        have : IsClosedImmersion gk := by infer_instance
        have : QuasiCompact gk := inferInstance
        have : CompactSpace (Spec (CommRingCat.of (HomogeneousLocalization.Away A xk))) :=
          inferInstance
        have : CompactSpace Zk := QuasiCompact.compactSpace_of_compactSpace gk
        exact (Scheme.isNilpotent_iff_basicOpen_eq_bot (X := Zk) (gk.appTop rk)).mpr hbas
      choose e he using hnil
      let N : ℕ := max (Finset.univ.sup e) 1
      have hNpos : 0 < N := Nat.le_max_right _ _
      have hle (k : Fin (n + 1)) : e k ≤ N :=
        (Finset.le_sup (Finset.mem_univ k)).trans (Nat.le_max_left _ _)
      have hpower (k : Fin (n + 1)) :
          ((pullback.snd i
            (Proj.awayι A (MvPolynomial.X k)
              (by simpa [A, MvPolynomial.mem_homogeneousSubmodule] using
                MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos)).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away A
              (MvPolynomial.X k)))).inv
              (HomogeneousLocalization.Away.mk A
              (by simpa [A, MvPolynomial.mem_homogeneousSubmodule] using
                  MvPolynomial.isHomogeneous_X ℂ k) d f (by simpa using hf)))) ^ N = 0 := by
        exact pow_eq_zero_of_le (hle k) (he k)
      have hfPow : f ^ N ∈ A (N • d) := SetLike.pow_mem_graded N hf
      have hzero : ∀ k : Fin (n + 1),
          Scheme.Γ.map (pullback.snd i
            (Proj.awayι A (MvPolynomial.X k)
              (by simpa [A, MvPolynomial.mem_homogeneousSubmodule] using
                MvPolynomial.isHomogeneous_X ℂ k) Nat.one_pos)).op
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away A
              (MvPolynomial.X k)))).inv
              (HomogeneousLocalization.Away.mk A
                (by simpa [A, MvPolynomial.mem_homogeneousSubmodule] using
                  MvPolynomial.isHomogeneous_X ℂ k) (N • d) (f ^ N)
                (by simpa using hfPow))) = 0 := by
        intro k
        rw [Scheme.Γ_map_op]
        let xk : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X k
        have hxk : xk ∈ A 1 := by
          simpa [A, xk, MvPolynomial.mem_homogeneousSubmodule] using
            MvPolynomial.isHomogeneous_X ℂ k
        let uk := Proj.awayι A xk hxk Nat.one_pos
        let Zk := pullback i uk
        let gk := pullback.snd i uk
        let φ : HomogeneousLocalization.Away A xk →+* Γ(Zk, ⊤) :=
          (gk.appTop).hom.comp
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away A xk))).inv).hom
        have hbpow : (HomogeneousLocalization.Away.mk A
            (by simpa [A, MvPolynomial.mem_homogeneousSubmodule] using
              MvPolynomial.isHomogeneous_X ℂ k) d f (by simpa using hf)) ^ N =
              HomogeneousLocalization.Away.mk A
                (by simpa [A, MvPolynomial.mem_homogeneousSubmodule] using
                  MvPolynomial.isHomogeneous_X ℂ k) (N • d) (f ^ N)
                (by simpa using hfPow) := by
          apply (HomogeneousLocalization.ext_iff_val _ _).2
          simp [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_pow,
            Localization.mk_pow, pow_mul, Nat.mul_comm]
        have hφ : φ (HomogeneousLocalization.Away.mk A hxk (N • d) (f ^ N)
            (by simpa using hfPow)) = 0 := by
          have hcong := congrArg φ hbpow
          calc
            φ (HomogeneousLocalization.Away.mk A hxk (N • d) (f ^ N)
                (by simpa using hfPow)) =
                φ ((HomogeneousLocalization.Away.mk A hxk d f (by simpa using hf)) ^ N) :=
                  hcong.symm
            _ = φ (HomogeneousLocalization.Away.mk A hxk d f (by simpa using hf)) ^ N :=
              map_pow φ _ _
            _ = 0 := by simpa [φ, RingHom.comp_apply] using hpower k
        change φ (HomogeneousLocalization.Away.mk A hxk (N • d) (f ^ N)
          (by simpa using hfPow)) = 0
        exact hφ
      have hevalpow : MvPolynomial.eval v (f ^ N) = 0 :=
        (h (N • d) (f ^ N) hfPow hzero) v hv rfl
      have heval : MvPolynomial.eval v f = 0 := by
        by_contra hne
        have hnepow : (MvPolynomial.eval v f) ^ N ≠ 0 := pow_ne_zero _ hne
        apply hnepow
        simpa using hevalpow
      exact hfnot ((hpEval d f hf).mpr heval)
    rcases hpRange with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    intro d f hf
    rw [hy]
    exact hpEval d f hf


end

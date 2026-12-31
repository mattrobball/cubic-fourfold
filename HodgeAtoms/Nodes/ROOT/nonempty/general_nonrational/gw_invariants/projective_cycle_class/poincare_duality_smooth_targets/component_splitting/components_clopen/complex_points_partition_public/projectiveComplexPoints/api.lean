module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.MvPolynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition_public.projectiveComplexPoints
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition_public.projectiveComplexPoints

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section


/-- If a point `y` of `Y` maps under `i : Y ⟶ ℙⁿ_ℂ` to the homogeneous prime of forms vanishing at a
nonzero vector `v` (for every `d` and every `f` of degree `d`, `f` lies in the homogeneous prime of
`i y` iff `f(v) = 0`), then the class `[v]` lies in `Y(ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition.point_mem_complex_points"]
theorem mem_projectiveComplexPoints_of_point (n : ℕ) {Y : Scheme.{0}}
    (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) (y : Y)
    (hy : ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
        (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d),
        f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          from i y).asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0) :
    Projectivization.mk ℂ v hv ∈ projectiveComplexPoints n i := by
  classical
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  obtain ⟨j, hjv⟩ : ∃ j : Fin (n + 1), v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hj : (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ) ∈ 𝒜 1 := by
    simpa [𝒜, MvPolynomial.mem_homogeneousSubmodule] using
      MvPolynomial.isHomogeneous_X ℂ j
  have hx : i y ∈ Proj.basicOpen 𝒜 (MvPolynomial.X j) := by
    change (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ) ∉
      (show ProjectiveSpectrum 𝒜 from i y).asHomogeneousIdeal
    intro h
    exact hjv (by simpa using (hy 1 (MvPolynomial.X j) hj).mp h)
  let U := Proj.basicOpen 𝒜 (MvPolynomial.X j)
  let x : U.toScheme := ⟨i y, hx⟩
  let R := CommRingCat.of (HomogeneousLocalization.Away 𝒜
    (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ))
  let e : U.toScheme ≅ Spec R :=
    Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j) hj Nat.one_pos
  let q : Spec R := e.hom x
  let a : Spec R ⟶ Proj 𝒜 := Proj.awayι 𝒜 (MvPolynomial.X j) hj Nat.one_pos
  have hqa : a q = i y := by
    change U.ι (e.inv (e.hom x)) = i y
    have hid : e.inv (e.hom x) = x := by
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]
      rfl
    rw [hid]
    rfl
  obtain ⟨z, hzy, hzq⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := i) (g := a) y q hqa.symm
  have hqbase : q =
      (ProjectiveSpectrum.Proj.toSpec 𝒜 (MvPolynomial.X j)).base x := by
    change (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X j)) x = _
    simp only [Proj.basicOpenToSpec, Scheme.Opens.toSpecΓ,
      Scheme.Hom.comp_apply, Scheme.toSpecΓ_apply]
    rfl
  unfold projectiveComplexPoints
  intro d f hf hzero w hw hrep
  have hfA : f ∈ 𝒜 d := (MvPolynomial.mem_homogeneousSubmodule d f).2 hf
  have hfA' : f ∈ 𝒜 (d • 1) := by simpa using hfA
  let t : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j) :=
    HomogeneousLocalization.Away.mk 𝒜 hj d f hfA'
  let s : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv t
  let k : pullback i a ⟶ Spec R := pullback.snd i a
  have hz : k.appTop s = 0 := by
    exact hzero j
  have ht : t ∈ q.asIdeal := by
    by_contra hn
    have hq : q ∈ (Spec R).basicOpen s := by
      change q ∈ (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv t)
      rw [basicOpen_eq_of_affine]
      exact hn
    have hzopen : z ∈ (pullback i a).basicOpen (k.appTop s) := by
      rw [← Scheme.preimage_basicOpen_top]
      change k z ∈ (Spec R).basicOpen s
      rwa [hzq]
    simp [hz] at hzopen
  let fraction : HomogeneousLocalization.NumDenSameDeg 𝒜
      (.powers (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℂ)) :=
    ⟨d • 1, ⟨f, hfA'⟩,
      ⟨MvPolynomial.X j ^ d, SetLike.pow_mem_graded d hj⟩, ⟨d, rfl⟩⟩
  have ht' : HomogeneousLocalization.mk fraction ∈
      ((ProjectiveSpectrum.Proj.toSpec 𝒜 (MvPolynomial.X j)).base x).asIdeal := by
    rw [← hqbase]
    exact ht
  have hfprime : f ∈ (show ProjectiveSpectrum 𝒜 from i y).asHomogeneousIdeal :=
    (ProjectiveSpectrum.Proj.mk_mem_toSpec_base_apply 𝒜 x fraction).mp ht'
  have hfv : MvPolynomial.eval v f = 0 := (hy d f hfA).mp hfprime
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ w v hw hv).mp hrep
  have hscale : MvPolynomial.eval (c • v) f = c ^ d * MvPolynomial.eval v f := by
    have hr : f.IsHomogeneous d := hf
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hd : ∑ l, m l = d := by
      rw [← hr (MvPolynomial.mem_support_iff.mp hm)]
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]
      exact (Finsupp.sum_fintype m (fun _ b ↦ b) (fun _ ↦ rfl)).symm
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    rw [show (∏ l, c ^ m l) = c ^ ∑ l, m l by
      simpa using Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin (n + 1))) m c]
    rw [hd]
    ring
  rw [← hc, hscale, hfv, mul_zero]


/-- Complex points of closed subschemes of `ℙⁿ_ℂ`: `Y(ℂ)` is closed in `ℙⁿ(ℂ)`, and a finite
clopen partition `X = U₁ ⊔ … ⊔ U_r` of a closed subscheme `X` gives pairwise disjoint sets
`X_a(ℂ)` with union `X(ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition"]
theorem complex_points_partition (n : ℕ) :
    letI : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    (∀ (Y : Scheme.{0})
        (i : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) [IsClosedImmersion i],
        IsClosed (projectiveComplexPoints n i)) ∧
    ∀ (X : Scheme.{0})
        (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) [IsClosedImmersion i]
        (r : ℕ) (U : Fin r → Set X) (hU : ∀ a, IsClopen (U a)),
        Pairwise (fun a b => Disjoint (U a) (U b)) → (⋃ a, U a) = Set.univ →
        Pairwise (fun a b => Disjoint
          (projectiveComplexPoints n (Scheme.Opens.ι ⟨U a, (hU a).isOpen⟩ ≫ i))
          (projectiveComplexPoints n (Scheme.Opens.ι ⟨U b, (hU b).isOpen⟩ ≫ i))) ∧
        (⋃ a, projectiveComplexPoints n (Scheme.Opens.ι ⟨U a, (hU a).isOpen⟩ ≫ i)) =
          projectiveComplexPoints n i := by
  let _ : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  have h3 : ∀ (Hyp : ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ),
        f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d → Prop)
      (Z : ℕ → MvPolynomial (Fin (n + 1)) ℂ → Set (Projectivization ℂ (Fin (n + 1) → ℂ))),
      (∀ d f hf, Hyp d f hf → IsClosed (Z d f)) →
      IsClosed {p | ∀ d f hf, Hyp d f hf → p ∈ Z d f} := by
    intro Hyp Z hZ
    have : {p | ∀ d f hf, Hyp d f hf → p ∈ Z d f} =
        ⋂ d, ⋂ f, ⋂ hf, ⋂ (_ : Hyp d f hf), Z d f := by
      ext p
      simp
    rw [this]
    exact isClosed_iInter fun d => isClosed_iInter fun f => isClosed_iInter fun hf =>
      isClosed_iInter fun h => hZ d f hf h
  have hscale : ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ), f.IsHomogeneous d →
      ∀ (c : ℂ) (v : Fin (n + 1) → ℂ), MvPolynomial.eval (c • v) f =
        c ^ d * MvPolynomial.eval v f := by
    intro d f hr c v
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hd : ∑ i, m i = d := by
      rw [← hr (MvPolynomial.mem_support_iff.mp hm)]
      simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one]
      exact (Finsupp.sum_fintype m (fun _ x ↦ x) (fun _ ↦ rfl)).symm
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    rw [show (∏ x, c ^ m x) = c ^ ∑ x, m x by
      simpa using Finset.prod_pow_eq_pow_sum (Finset.univ : Finset (Fin (n + 1))) m c]
    rw [hd]
    ring
  have hZ : ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ),
      f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d → IsClosed
        {p : Projectivization ℂ (Fin (n + 1) → ℂ) |
          ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p →
            MvPolynomial.eval v f = 0} := by
    intro d f hf
    have hf' : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule _ _).1 hf
    refine (isClosed_coinduced (f := Projectivization.mk' ℂ) (t := inferInstance)).2 ?_
    have : Projectivization.mk' ℂ ⁻¹' {p : Projectivization ℂ (Fin (n + 1) → ℂ) |
        ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p →
          MvPolynomial.eval v f = 0} =
        (fun w : {v : Fin (n + 1) → ℂ // v ≠ 0} => MvPolynomial.eval w.1 f) ⁻¹' {0} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        exact h w.1 w.2 rfl
      · intro h v hv hvw
        rw [Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff'] at hvw
        obtain ⟨a, rfl⟩ := hvw
        rw [hscale d f hf', h, mul_zero]
    rw [this]
    exact isClosed_singleton.preimage
      ((MvPolynomial.continuous_eval f).comp continuous_subtype_val)
  refine ⟨?_, ?_⟩
  · intro Y i _
    unfold projectiveComplexPoints
    exact h3 _ (fun d f => {p : Projectivization ℂ (Fin (n + 1) → ℂ) |
        ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p →
          MvPolynomial.eval v f = 0}) fun d f hf _ => hZ d f hf
  · intro X i _ r U hU hdisj hcover
    have mem_iff : ∀ {Z : Scheme.{0}}
        (j : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)) [IsClosedImmersion j]
        (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv ∈ projectiveComplexPoints n j ↔
        ∃ z : Z, ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
          (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d),
          f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            from j z).asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0 :=
      fun j _ v hv => ⟨exists_point_of_mem_projectiveComplexPoints n j v hv,
        fun ⟨z, hz⟩ => mem_projectiveComplexPoints_of_point n j v hv z hz⟩
    -- every closed-open piece is again a closed subscheme
    have hcl : ∀ a, IsClosedImmersion (Scheme.Opens.ι ⟨U a, (hU a).isOpen⟩ ≫ i) := by
      intro a
      have : IsClosedImmersion (Scheme.Opens.ι ⟨U a, (hU a).isOpen⟩) :=
        IsClosedImmersion.of_isPreimmersion _ (by
          rw [Scheme.Opens.range_ι]
          exact (hU a).isClosed)
      infer_instance
    have hmem : ∀ a (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv ∈
          projectiveComplexPoints n (Scheme.Opens.ι ⟨U a, (hU a).isOpen⟩ ≫ i) ↔
        ∃ x ∈ U a, ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
          (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d),
          f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            from i x).asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0 := by
      intro a v hv
      have := hcl a
      rw [mem_iff (Scheme.Opens.ι ⟨U a, (hU a).isOpen⟩ ≫ i)]
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨(Scheme.Opens.ι ⟨U a, (hU a).isOpen⟩) y, y.2, hy⟩
      · rintro ⟨x, hx, hP⟩
        have hx' : x ∈ Set.range (Scheme.Opens.ι ⟨U a, (hU a).isOpen⟩) := by
          rw [Scheme.Opens.range_ι]
          exact hx
        obtain ⟨y, rfl⟩ := hx'
        exact ⟨y, hP⟩
    have hmem' : ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv ∈ projectiveComplexPoints n i ↔
        ∃ x, ∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
          (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d),
          f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            from i x).asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0 :=
      fun v hv => mem_iff i v hv
    have hinj : ∀ (v : Fin (n + 1) → ℂ) (x x' : X),
        (∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
          (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d),
          f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            from i x).asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0) →
        (∀ (d : ℕ) (f : MvPolynomial (Fin (n + 1)) ℂ)
          (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d),
          f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            from i x').asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0) → x = x' := by
      intro v x x' h h'
      apply i.isClosedEmbedding.injective
      exact ProjectiveSpectrum.ext
        (HomogeneousIdeal.ext' fun d f hf => (h d f hf).trans (h' d f hf).symm)
    refine ⟨?_, ?_⟩
    · intro a b hab
      rw [Set.disjoint_left]
      intro p hpa hpb
      induction p using Projectivization.ind with
      | h v hv =>
        obtain ⟨x, hxa, hx⟩ := (hmem a v hv).1 hpa
        obtain ⟨x', hxb, hx'⟩ := (hmem b v hv).1 hpb
        have := hinj v x x' hx hx'
        subst this
        exact Set.disjoint_left.1 (hdisj hab) hxa hxb
    · ext p
      induction p using Projectivization.ind with
      | h v hv =>
        rw [Set.mem_iUnion, hmem' v hv]
        constructor
        · rintro ⟨a, ha⟩
          obtain ⟨x, -, hx⟩ := (hmem a v hv).1 ha
          exact ⟨x, hx⟩
        · rintro ⟨x, hx⟩
          have : x ∈ ⋃ a, U a := by rw [hcover]; trivial
          obtain ⟨a, ha⟩ := Set.mem_iUnion.1 this
          exact ⟨a, (hmem a v hv).2 ⟨x, ha, hx⟩⟩

end

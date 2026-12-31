module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Hironaka.Algebra.SymmetricAlgebra.Away
import Hironaka.Scheme.ProjectiveBundle.Affine.BaseChange
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_dual_quotient_classification.kernel_eq_mk_eq
public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Every actual K-rational point of the native projective bundle determines a
unique native dual projective line whose homogeneous point ideal is the kernel
of the homogeneous symmetric-algebra map represented by that line. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_dual_quotient_classification.point_to_dual_line"]
theorem nativeProjective_point_to_dual_line
    (K : Type u) [Field K]
    (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (q : {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
      q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _}) :
    ∃! p : Projectivization K (Module.Dual K V),
      ∃ φ : Module.Dual K V, ∃ hφ : φ ≠ 0,
        Projectivization.mk K φ hφ = p ∧
          (q.1.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
            RingHom.ker (SymmetricAlgebra.lift
              (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                (Polynomial.X : Polynomial K))).toRingHom := by
  classical
  -- The grading and the homogeneous prime ideal of the point.
  set 𝒜 := _root_.SymmetricAlgebra.grading K V with h𝒜def
  set x := q.1.base (⊥ : PrimeSpectrum K) with hxdef
  -- Some degree-one generator lies outside the point ideal.
  obtain ⟨w, hw⟩ : ∃ w : V,
      SymmetricAlgebra.ι K V w ∉ x.asHomogeneousIdeal.toIdeal := by
    by_contra h
    push Not at h
    have hle : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
        x.asHomogeneousIdeal.toIdeal :=
      SymmetricAlgebra.irrelevant_le_span_ι.trans
        (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))
    exact x.not_irrelevant_le (toIdeal_le_toIdeal_iff.mp hle)
  set f : SymmetricAlgebra K V := SymmetricAlgebra.ι K V w with hfdef
  have hf1 : f ∈ 𝒜 1 := SymmetricAlgebra.ι_mem_grading_one w
  have hxmem : x ∈ Proj.basicOpen 𝒜 f := by
    rw [Proj.mem_basicOpen]
    exact fun h => hw (HomogeneousIdeal.mem_iff.mp h)
  -- Factor the point through the chart at `f`.
  let g : Spec (CommRingCat.of K) ⟶
      Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f)) :=
    IsOpenImmersion.lift (Proj.awayι 𝒜 f hf1 one_pos) q.1 (by
      rintro _ ⟨z, rfl⟩
      have hz : z = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
      subst hz
      refine Scheme.Hom.mem_opensRange.mp ?_
      rw [Proj.opensRange_awayι]
      exact hxmem)
  have hgfac : g ≫ Proj.awayι 𝒜 f hf1 one_pos = q.1 :=
    IsOpenImmersion.lift_fac _ _ _
  -- The ring homomorphism chart → K corresponding to `g`, and its point.
  set ψcat : CommRingCat.of (HomogeneousLocalization.Away 𝒜 f) ⟶
      CommRingCat.of K := Spec.homEquiv g with hψcatdef
  have hgmap : g = Spec.map ψcat := by
    rw [hψcatdef]
    exact (Spec.homEquiv.symm_apply_apply g).symm
  set ψ : HomogeneousLocalization.Away 𝒜 f →+* K := ψcat.hom with hψdef
  set 𝔮 : PrimeSpectrum (HomogeneousLocalization.Away 𝒜 f) :=
    g.base (⊥ : PrimeSpectrum K) with h𝔮def
  have hψtoAway : ∀ r : K, ψ (SymmetricAlgebra.toAway f r) = r := by
    intro r
    have hcomp : Spec.map ψcat ≫
        Spec.map (CommRingCat.ofHom (SymmetricAlgebra.toAway f)) = 𝟙 _ := by
      rw [← hgmap, ← AlgebraicGeometry.affineProjectiveBundle.awayι_π f hf1,
        ← CategoryTheory.Category.assoc, hgfac]
      exact q.2
    have hmap : Spec.map (CommRingCat.ofHom (SymmetricAlgebra.toAway f) ≫ ψcat) =
        Spec.map (𝟙 (CommRingCat.of K)) := by
      rw [Spec.map_comp, Spec.map_id]
      exact hcomp
    have hcat : CommRingCat.ofHom (SymmetricAlgebra.toAway f) ≫ ψcat =
        𝟙 (CommRingCat.of K) := by
      have h2 := congrArg Spec.homEquiv hmap
      simpa using h2
    have hr := CategoryTheory.ConcreteCategory.congr_hom hcat r
    simpa using hr
  have hψker : ∀ z : HomogeneousLocalization.Away 𝒜 f,
      ψ z = 0 ↔ z ∈ 𝔮.asIdeal := by
    intro z
    have hbase : 𝔮 = PrimeSpectrum.comap ψ (⊥ : PrimeSpectrum K) := by
      rw [h𝔮def, hgmap, AlgebraicGeometry.Spec.map_base]
      rfl
    rw [hbase]
    simp only [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot,
      Ideal.mem_comap, Ideal.mem_bot]
  -- On homogeneous elements, `ψ ∘ dehom` detects the point ideal.
  have hpt : ∀ (n : ℕ) (a : SymmetricAlgebra K V), a ∈ 𝒜 n →
      (ψ (SymmetricAlgebra.dehom f w rfl a) = 0 ↔ a ∈ x.asHomogeneousIdeal.toIdeal) := by
    intro n a ha
    set y' := (Proj.basicOpenIsoSpec 𝒜 f hf1 one_pos).inv.base 𝔮 with hy'def
    have haway : (Proj.awayι 𝒜 f hf1 one_pos) 𝔮 = x := by
      have h := congrArg (fun t : Spec (CommRingCat.of K) ⟶
        AlgebraicGeometry.affineProjectiveBundle K V =>
        t (⊥ : PrimeSpectrum K)) hgfac
      exact h
    have hy'val : y'.val = x := by
      have h := haway
      rw [← Proj.basicOpenIsoSpec_inv_ι] at h
      exact h
    have htoSpec : (ProjectiveSpectrum.Proj.toSpec 𝒜 f).base y' = 𝔮 := by
      have h := congrArg (fun t => t 𝔮)
        (CategoryTheory.Iso.inv_hom_id (Proj.basicOpenIsoSpec 𝒜 f hf1 one_pos))
      convert h using 1
      rfl
    have h𝔮eq : ProjIsoSpecTopComponent.ToSpec.toFun f y' = 𝔮 := by
      apply PrimeSpectrum.ext
      change ProjIsoSpecTopComponent.ToSpec.carrier y' = 𝔮.asIdeal
      rw [← htoSpec]
      exact (ProjIsoSpecTopComponent.toSpec_hom_apply_asIdeal 𝒜 f y').symm.trans
        (congrArg PrimeSpectrum.asIdeal
          (ProjectiveSpectrum.Proj.toSpec_base_apply_eq (𝒜 := 𝒜) (f := f) y')).symm
    have ha' : a ∈ 𝒜 (n • 1) := by simpa using ha
    set z : HomogeneousLocalization.NumDenSameDeg 𝒜 (Submonoid.powers f) :=
      ⟨n • 1, ⟨a, ha'⟩, ⟨f ^ n, SetLike.pow_mem_graded n hf1⟩, ⟨n, rfl⟩⟩ with hzdef
    have hdehomz : SymmetricAlgebra.dehom f w rfl a =
        HomogeneousLocalization.mk z := by
      apply HomogeneousLocalization.val_injective
      rw [SymmetricAlgebra.val_dehom_of_mem f w rfl ha,
        HomogeneousLocalization.val_mk]
    calc ψ (SymmetricAlgebra.dehom f w rfl a) = 0 ↔
          SymmetricAlgebra.dehom f w rfl a ∈ 𝔮.asIdeal := hψker _
      _ ↔ HomogeneousLocalization.mk z ∈ 𝔮.asIdeal := by rw [hdehomz]
      _ ↔ HomogeneousLocalization.mk z ∈
          (ProjIsoSpecTopComponent.ToSpec.toFun f y').asIdeal := by rw [h𝔮eq]
      _ ↔ a ∈ x.asHomogeneousIdeal := by
          have hmem := ProjIsoSpecTopComponent.ToSpec.mk_mem_carrier
            (𝒜 := 𝒜) (f := f) (x := y') z
          rw [hy'val] at hmem
          exact hmem
      _ ↔ a ∈ x.asHomogeneousIdeal.toIdeal := HomogeneousIdeal.mem_iff.symm
  -- The functional defined by the chart fractions.
  let φ : Module.Dual K V :=
    { toFun := fun v => ψ (SymmetricAlgebra.dehom f w rfl (SymmetricAlgebra.ι K V v))
      map_add' := fun v u => by simp [map_add]
      map_smul' := fun c v => by
        show ψ (SymmetricAlgebra.dehom f w rfl (SymmetricAlgebra.ι K V (c • v))) =
          c • ψ (SymmetricAlgebra.dehom f w rfl (SymmetricAlgebra.ι K V v))
        rw [map_smul, Algebra.smul_def, map_mul, map_mul,
          SymmetricAlgebra.dehom_algebraMap, hψtoAway, smul_eq_mul] }
  have hφapply : ∀ v : V, φ v =
      ψ (SymmetricAlgebra.dehom f w rfl (SymmetricAlgebra.ι K V v)) := fun v => rfl
  have hφw : φ w = 1 := by
    rw [hφapply, SymmetricAlgebra.dehom_e, map_one]
  have hφne : φ ≠ 0 := by
    intro h
    have := DFunLike.congr_fun h w
    rw [hφw] at this
    simp at this
  -- The homogeneous evaluation formula.
  set G : SymmetricAlgebra K V →ₐ[K] Polynomial K := SymmetricAlgebra.lift
    (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
      (Polynomial.X : Polynomial K)) with hGdef
  have hGι : ∀ v : V, G (SymmetricAlgebra.ι K V v) =
      Polynomial.C (φ v) * Polynomial.X := fun v => by
    simp [hGdef, SymmetricAlgebra.lift_ι_apply]
  have hform : ∀ (n : ℕ) (a : SymmetricAlgebra K V) (ha : a ∈ 𝒜 n),
      G a = Polynomial.C (ψ (SymmetricAlgebra.dehom f w rfl a)) * Polynomial.X ^ n := by
    intro n a ha
    change a ∈ (LinearMap.range (SymmetricAlgebra.ι K V)) ^ n at ha
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      simp [SymmetricAlgebra.dehom_algebraMap, hψtoAway]
    | add x₁ y₁ i _ _ ihx ihy =>
      rw [map_add, ihx, ihy, map_add, map_add, Polynomial.C_add]
      ring
    | mem_mul m hm i x₁ _ ihx =>
      obtain ⟨v, rfl⟩ := hm
      rw [map_mul, hGι v, ihx, map_mul, map_mul, ← hφapply v,
        Polynomial.C_mul, pow_succ']
      ring
  have hcoeff : ∀ (a : SymmetricAlgebra K V) (i : ℕ),
      (G a).coeff i =
        ψ (SymmetricAlgebra.dehom f w rfl ((DirectSum.decompose 𝒜 a i : 𝒜 i) : SymmetricAlgebra K V)) := by
    intro a i
    have hdist : (G a).coeff i = ∑ j ∈ (DirectSum.decompose 𝒜 a).support,
        (G ((DirectSum.decompose 𝒜 a j : 𝒜 j) : SymmetricAlgebra K V)).coeff i := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 a]
      rw [map_sum]
      exact map_sum (Polynomial.lcoeff K i) _ _
    rw [hdist]
    simp only [hform _ _ (SetLike.coe_mem _),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ (DirectSum.decompose 𝒜 a).support
    · rw [Finset.sum_ite_eq, if_pos hi]
    · have hzero : (DirectSum.decompose 𝒜 a i : 𝒜 i) = 0 :=
        DFinsupp.notMem_support_iff.mp hi
      simp [hzero, hi]
  have hker : x.asHomogeneousIdeal.toIdeal = RingHom.ker G.toRingHom := by
    ext a
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    have hhomog : Ideal.IsHomogeneous 𝒜 x.asHomogeneousIdeal.toIdeal :=
      HomogeneousIdeal.isHomogeneous _
    constructor
    · intro ha
      refine Polynomial.ext fun i => ?_
      rw [hcoeff a i]
      simp only [Polynomial.coeff_zero]
      exact (hpt i _ (SetLike.coe_mem _)).mpr
        ((Ideal.IsHomogeneous.mem_iff 𝒜 hhomog).mp ha i)
    · intro ha
      rw [Ideal.IsHomogeneous.mem_iff 𝒜 hhomog]
      intro i
      refine (hpt i _ (SetLike.coe_mem _)).mp ?_
      rw [← hcoeff a i, ha]
      simp
  refine ⟨Projectivization.mk K φ hφne, ⟨φ, hφne, rfl, hker⟩, ?_⟩
  rintro p' ⟨θ, hθ, hmkθ, hkerθ⟩
  have hmk : Projectivization.mk K θ hθ = Projectivization.mk K φ hφne :=
    nativeProjective_mk_eq_of_kernel_eq K V θ φ hθ hφne (hkerθ.symm.trans hker)
  rw [← hmkθ, hmk]

end HodgeAtoms

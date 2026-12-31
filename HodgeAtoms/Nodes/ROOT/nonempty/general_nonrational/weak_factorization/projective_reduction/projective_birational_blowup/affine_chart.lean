module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.bundle_point
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Hironaka.Algebra.SymmetricAlgebra.Away
import Hironaka.Algebra.SymmetricAlgebra.Lift
import Hironaka.Scheme.BlowUp.Rees.Basic
import Hironaka.Scheme.BlowUp.Rees.Irrelevant
import Hironaka.Scheme.BlowUp.Rees.Map
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import StacksFrontier.AlgebraicGeometry.Etale.DescentEffectivity.ReducedInducedAffine

public section

universe u

open CategoryTheory AlgebraicGeometry HomogeneousLocalization SymmetricAlgebra Polynomial

namespace HodgeAtoms

/-- A graded ring map from a symmetric algebra to a Rees algebra that hits every element of degree
one is surjective. -/
private theorem gradedLift_rees_surjective {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (g : M →ₗ[R] I) (hg : Function.Surjective g) :
    Function.Surjective (hironakaGradedLift (reesAlgebra.grading I)
      (reesAlgebra.degreeOne I ∘ₗ g) fun _ => reesAlgebra.degreeOne_mem _) := by
  obtain ⟨F, hF⟩ : ∃ F : SymmetricAlgebra R M →ₐ[R] reesAlgebra I,
      F = lift (reesAlgebra.degreeOne I ∘ₗ g) := ⟨_, rfl⟩
  have hFι (m : M) : F (ι R M m) = reesAlgebra.degreeOne I (g m) := by
    rw [hF, lift_ι_apply]; rfl
  have key : ∀ (n : ℕ) (c : R) (hc : c ∈ I ^ n),
      (⟨monomial n c, reesAlgebra.monomial_mem.mpr hc⟩ : reesAlgebra I) ∈ F.range := by
    intro n c hc
    induction hc using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      refine ⟨algebraMap _ _ r, (F.commutes r).trans (Subtype.ext ?_)⟩
      exact (Polynomial.monomial_zero_left (R := R) (a := r)).symm
    | add x y i hx hy ihx ihy =>
      have hx' : monomial i x ∈ reesAlgebra I := reesAlgebra.monomial_mem.mpr hx
      have hy' : monomial i y ∈ reesAlgebra I := reesAlgebra.monomial_mem.mpr hy
      have : (⟨monomial i (x + y), reesAlgebra.monomial_mem.mpr (add_mem hx hy)⟩ :
          reesAlgebra I) = ⟨monomial i x, hx'⟩ + ⟨monomial i y, hy'⟩ :=
        Subtype.ext (map_add (monomial i) x y)
      rw [this]
      exact add_mem ihx ihy
    | mem_mul m hm i x hx ih =>
      have hx' : monomial i x ∈ reesAlgebra I := reesAlgebra.monomial_mem.mpr hx
      have : (⟨monomial (i + 1) (m * x), reesAlgebra.monomial_mem.mpr (by
            rw [pow_succ']; exact Submodule.mul_mem_mul hm hx)⟩ : reesAlgebra I) =
          reesAlgebra.degreeOne I ⟨m, hm⟩ * ⟨monomial i x, hx'⟩ :=
        Subtype.ext (by
          change monomial (i + 1) (m * x) = monomial 1 m * monomial i x
          rw [monomial_mul_monomial, add_comm])
      rw [this]
      obtain ⟨a, ha⟩ := hg ⟨m, hm⟩
      exact mul_mem ⟨ι R M a, by rw [← ha]; exact hFι a⟩ ih
  intro p
  have hp : p = ∑ n ∈ (p : R[X]).support,
      ⟨monomial n ((p : R[X]).coeff n), reesAlgebra.monomial_mem.mpr
        (reesAlgebra.coeff_mem_pow p n)⟩ := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact as_sum_support (p : R[X])
  obtain ⟨q, hq⟩ : p ∈ F.range := by
    rw [hp]
    exact Subalgebra.sum_mem _ fun n _ => key n _ (reesAlgebra.coeff_mem_pow p n)
  exact ⟨q, by rw [hironakaGradedLift_apply, ← hF]; exact hq⟩

/-- The blow-up of `Spec R` along the image of a linear map `k : M → R` is a closed subscheme of
the projective bundle of `M`, in which the point of `l = h⁻¹ k` is dense. -/
theorem exists_affineBlowUp_closedImmersion {R M K : Type u} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Field K] [Algebra R K] [FaithfulSMul R K] (l : M →ₗ[R] K)
    (s : M) (hs : l s ≠ 0) (h : K) (hh : h ≠ 0) (k : M →ₗ[R] R)
    (hk : ∀ m, algebraMap R K (k m) = h * l m) (I : Ideal R) (hI : I = LinearMap.range k) :
    ∃ i : affineBlowUp I ⟶ affineProjectiveBundle R M, IsClosedImmersion i ∧
      IsIntegral (affineBlowUp I) ∧
      i ≫ affineProjectiveBundle.π R M = affineBlowUp.π I ∧
      ∃ q : Spec (.of K) ⟶ affineBlowUp I, DenseRange q ∧ q ≫ i = bundlePoint l s hs := by
  let g : M →ₗ[R] I := k.codRestrict I fun m => hI ▸ LinearMap.mem_range_self k m
  have hgval (m : M) : (g m : R) = k m := rfl
  have hg : Function.Surjective g := by
    rintro ⟨r, hr⟩
    obtain ⟨m, hm⟩ : r ∈ LinearMap.range k := hI ▸ hr
    exact ⟨m, Subtype.ext hm⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = hironakaGradedLift (reesAlgebra.grading I)
      (reesAlgebra.degreeOne I ∘ₗ g) fun _ => reesAlgebra.degreeOne_mem _ := ⟨_, rfl⟩
  have hσsurj : Function.Surjective σ := hσ ▸ gradedLift_rees_surjective I g hg
  have hσι (m : M) : σ (ι R M m) = reesAlgebra.degreeOne I (g m) := by
    rw [hσ, hironakaGradedLift_apply, lift_ι_apply]; rfl
  have hσc (r : R) : σ (algebraMap R _ r) = algebraMap R _ r := by
    rw [hσ, hironakaGradedLift_apply, AlgHom.commutes]
  have hirr : HomogeneousIdeal.irrelevant (reesAlgebra.grading I) ≤
      (HomogeneousIdeal.irrelevant (grading R M)).map σ := by
    rw [← toIdeal_le_toIdeal_iff, HomogeneousIdeal.toIdeal_map]
    refine (reesAlgebra.irrelevant_le_span_degreeOne _).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    obtain ⟨m, rfl⟩ := hg a
    rw [← hσι]
    exact Ideal.mem_map_of_mem _
      (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (ι_mem_grading_one _))
  obtain ⟨E, hE⟩ : ∃ E : reesAlgebra I →+* K, ∀ p : reesAlgebra I,
      E p = (p : R[X]).eval₂ (algebraMap R K) 1 :=
    ⟨(eval₂RingHom (algebraMap R K) 1).comp (reesAlgebra I).toSubring.subtype, fun _ => rfl⟩
  have hEinj : ∀ n, ∀ a ∈ reesAlgebra.grading I n, E a = 0 → a = 0 := by
    intro n a ha h0
    obtain ⟨c, -, hc⟩ := reesAlgebra.mem_grading_iff_exists.mp ha
    rw [hE, hc, eval₂_monomial, one_pow, mul_one,
      map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R K)] at h0
    exact Subtype.ext (by rw [hc, h0, map_zero]; rfl)
  have hEσι (m : M) : E (σ (ι R M m)) = h * l m := by
    rw [hσι, hE, ← hk, ← hgval]
    exact (eval₂_monomial (algebraMap R K) 1).trans (by rw [one_pow, mul_one])
  have hFE : ∀ a, (lift (h • l)).toRingHom a = E (σ a) := by
    refine RingHom.congr_fun (g := E.comp σ.toRingHom)
      (ringHom_ext_of_algebraMap (fun r => ?_) fun m => ?_)
    · rw [RingHom.comp_apply, GradedRingHom.coe_toRingHom, hσc, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes, hE]
      exact (eval₂_C (algebraMap R K) 1).symm
    · rw [RingHom.comp_apply, GradedRingHom.coe_toRingHom, hEσι, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, lift_ι_apply, LinearMap.smul_apply, smul_eq_mul]
  have hs' : E (σ (ι R M s)) ≠ 0 := by rw [hEσι]; exact mul_ne_zero hh hs
  have hne : HomogeneousIdeal.irrelevant (reesAlgebra.grading I) ≠ ⊥ := by
    intro h0
    have h1 := HomogeneousIdeal.mem_irrelevant_of_mem (reesAlgebra.grading I) one_pos
      (σ.map_mem (ι_mem_grading_one s))
    rw [h0] at h1
    have h2 : σ (ι R M s) ∈ (⊥ : HomogeneousIdeal (reesAlgebra.grading I)).toIdeal := h1
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h2
    exact hs' (by rw [h2, map_zero])
  refine ⟨Proj.map σ hirr, Proj.isClosedImmersion_map_of_surjective _ _ hσsurj,
    Proj.isIntegral_of_isDomain _ hne, ?_,
    projPoint (reesAlgebra.grading I) E (σ.map_mem (ι_mem_grading_one s)) one_pos hs',
    denseRange_projPoint _ E hEinj _ _ _, ?_⟩
  · rw [affineProjectiveBundle.π, affineBlowUp.π, Proj.hironaka_map_toSpecZero_assoc,
      ← Spec.map_comp]
    congr 2
    refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext (Subtype.ext ?_))
    change ((σ (algebraMap _ _ r) : reesAlgebra I) : R[X]) = _
    rw [hσc]
    rfl
  · have hs1 : (h • l) s ≠ 0 := by
      rw [LinearMap.smul_apply, smul_eq_mul]; exact mul_ne_zero hh hs
    have hs2 : (lift (h • l)).toRingHom (ι R M s) ≠ 0 := by rwa [hFE]
    rw [← bundlePoint_congr (l' := h • l) hh (fun m => rfl) hs hs1, bundlePoint_def _ _ _ hs2]
    exact projPoint_comp_map (grading R M) (reesAlgebra.grading I) σ hirr E _ hFE _ _ _ rfl _ _

/-- Two integral closed subschemes with a common dense point are isomorphic over the ambient
scheme. -/
theorem exists_iso_of_denseRange {Q Z₁ Z₂ P : Scheme.{u}} [IsReduced Z₁] [IsReduced Z₂]
    (i₁ : Z₁ ⟶ P) (i₂ : Z₂ ⟶ P) [IsClosedImmersion i₁] [IsClosedImmersion i₂] (q₁ : Q ⟶ Z₁)
    (q₂ : Q ⟶ Z₂) (h₁ : DenseRange q₁) (h₂ : DenseRange q₂) (h : q₁ ≫ i₁ = q₂ ≫ i₂) :
    ∃ e : Z₁ ≅ Z₂, e.hom ≫ i₂ = i₁ := by
  have hr : ∀ {Z : Scheme.{u}} (i : Z ⟶ P) [IsClosedImmersion i] (q : Q ⟶ Z), DenseRange q →
      Set.range i = closure (Set.range (q ≫ i)) := by
    intro Z i _ q hq
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      i.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous i.continuous, hq.closure_range,
      Set.image_univ]
  obtain ⟨T, hT⟩ : ∃ T, T = closure (Set.range (q₁ ≫ i₁)) := ⟨_, rfl⟩
  have hTc : IsLocallyClosed T := (hT ▸ isClosed_closure : IsClosed T).isLocallyClosed
  obtain ⟨e₁, he₁⟩ := Stacks.AlgebraicGeometry.exists_isIso_reducedInducedScheme_of_range_eq T hTc
    i₁ ((hr i₁ q₁ h₁).trans hT.symm)
  obtain ⟨e₂, he₂⟩ := Stacks.AlgebraicGeometry.exists_isIso_reducedInducedScheme_of_range_eq T hTc
    i₂ ((hr i₂ q₂ h₂).trans (by rw [hT, h]))
  exact ⟨e₁.symm ≪≫ e₂, by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, he₂, ← he₁, Iso.inv_hom_id_assoc]⟩

/-- An integral closed subscheme of the projective bundle of `M` in which the point of a linear
map `l : M → K` is dense is the blow-up of `Spec R` along the image of any nonzero multiple of `l`
with values in `R`. -/
theorem exists_iso_affineBlowUp {R M K : Type u} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Field K] [Algebra R K] [FaithfulSMul R K] (l : M →ₗ[R] K) (s : M) (hs : l s ≠ 0)
    (h : K) (hh : h ≠ 0) (k : M →ₗ[R] R) (hk : ∀ m, algebraMap R K (k m) = h * l m) (I : Ideal R)
    (hI : I = LinearMap.range k) {Z : Scheme.{u}} [IsIntegral Z]
    (j : Z ⟶ affineProjectiveBundle R M) [IsClosedImmersion j] (q : Spec (.of K) ⟶ Z)
    (hq : DenseRange q) (hqj : q ≫ j = bundlePoint l s hs) :
    ∃ e : Z ≅ affineBlowUp I,
      e.hom ≫ affineBlowUp.π I = j ≫ affineProjectiveBundle.π R M := by
  obtain ⟨i, hi, hint, hπ, p, hp, hpi⟩ :=
    exists_affineBlowUp_closedImmersion l s hs h hh k hk I hI
  obtain ⟨e, he⟩ := exists_iso_of_denseRange j i q p hq hp (hqj.trans hpi.symm)
  exact ⟨e, by rw [← hπ, ← Category.assoc, he]⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.Constructions.ProjToSpecZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chart_ev
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.chart_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.eval_linear_form

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial

namespace HodgeAtoms

/-- At a closed point of the projective bundle lying on the chart over `U`, there are an
evaluation `ev` of the sections of the base at the point below and a functional `ℓ` on the
sections of `E`, linear along `ev`, which detects the coordinates not vanishing at the point;
the homogeneous ideal of the chart point is the kernel of the weight homomorphism of `ℓ`. -/
theorem exists_chart_weightForm {K : Type} [Field K] [IsAlgClosed K] {X : Scheme}
    [X.Over (Spec (CommRingCat.of K))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of K))]
    {E : X.Modules} [E.IsQuasicoherent] [IsProper E.projectiveBundleπ] (U : X.affineOpens)
    [Algebra K Γ(X, U)] [Module K Γ(E, U)] [IsScalarTower K Γ(X, U) Γ(E, U)]
    [Module.Finite Γ(X, U) Γ(E, U)]
    (halg : ∀ k : K, algebraMap K Γ(X, U) k =
      ((X.baseRingToStructurePresheaf K).app (op (U : X.Opens))).hom k)
    (q : affineProjectiveBundle Γ(X, U) Γ(E, U))
    (hpt : IsClosed ({(projectiveBundleGluingData E).cover.f U q} : Set E.projectiveBundle)) :
    ∃ (ev : Γ(X, U) →+* K) (ℓ : Γ(E, U) →ₗ[K] K),
      (∀ k : K, ev (algebraMap K Γ(X, U) k) = k) ∧
      (∀ (a : Γ(X, U)) (m : Γ(E, U)), ℓ (a • m) = ev a * ℓ m) ∧
      (∀ m : Γ(E, U),
        ℓ m ≠ 0 ↔ SymmetricAlgebra.ι Γ(X, U) Γ(E, U) m ∉ q.asHomogeneousIdeal.toIdeal) ∧
      ∀ Ψ : SymmetricAlgebra Γ(X, U) Γ(E, U) →+* K[X],
        (∀ a, Ψ (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(E, U)) a) = C (ev a)) →
        (∀ m, Ψ (SymmetricAlgebra.ι Γ(X, U) Γ(E, U) m) = C (ℓ m) * Polynomial.X) →
        q.asHomogeneousIdeal.toIdeal = RingHom.ker Ψ := by
  have hyclosed : IsClosed
      ({E.projectiveBundleπ ((projectiveBundleGluingData E).cover.f U q)} : Set X) := by
    have h := Scheme.Hom.isClosedMap E.projectiveBundleπ _ hpt
    exact Set.image_singleton (f := fun a => E.projectiveBundleπ a) ▸ h
  have hqclosed : IsClosed ({q} : Set (affineProjectiveBundle Γ(X, U) Γ(E, U))) := by
    have : IsOpenImmersion ((projectiveBundleGluingData E).cover.f U) :=
      (projectiveBundleGluingData E).cover.map_prop U
    have hpre := hpt.preimage ((projectiveBundleGluingData E).cover.f U).continuous
    have hset : (projectiveBundleGluingData E).cover.f U ⁻¹'
        {(projectiveBundleGluingData E).cover.f U q} = {q} := by
      ext z
      exact ((projectiveBundleGluingData E).cover.f U).isOpenEmbedding.injective.eq_iff
    exact hset ▸ hpre
  obtain ⟨ev, hmaxev, hqev, hevev⟩ := exists_ev_chartPoint U q hyclosed halg
  obtain ⟨ℓ, hℓdet⟩ := exists_evalLinearForm_chart U q hqclosed ev hmaxev hevev hqev
  have hcontr : Ideal.comap (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(E, U)))
      q.asHomogeneousIdeal.toIdeal = RingHom.ker ev := by
    have hπq : (affineProjectiveBundle.π Γ(X, U) Γ(E, U)) q =
        PrimeSpectrum.comap (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(E, U)))
          ⟨q.asHomogeneousIdeal.toIdeal, q.isPrime⟩ := by
      unfold AlgebraicGeometry.affineProjectiveBundle.π
      rw [Scheme.Hom.comp_apply]
      show PrimeSpectrum.comap
          (SymmetricAlgebra.gradingZeroEquiv Γ(X, U) Γ(E, U)).toCommRingCatIso.hom.hom
          (AlgebraicGeometry.Proj.toSpecZero _ q) = _
      rw [Stacks.AlgebraicGeometry.ProjToSpecZero.toSpecZero_apply]
      apply PrimeSpectrum.ext
      rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
      ext a'
      simp only [Ideal.mem_comap]
      simp only [SymmetricAlgebra.gradingZeroEquiv, RingEquiv.toCommRingCatIso,
        CommRingCat.hom_ofHom]
      exact Iff.rfl
    have h2 := congrArg PrimeSpectrum.asIdeal (hπq.symm.trans hqev)
    rw [PrimeSpectrum.comap_asIdeal] at h2
    exact h2
  have hℓA : ∀ (a : Γ(X, U)) (m : Γ(E, U)), ℓ (a • m) = ev a * ℓ m := by
    intro a m
    have hmem : SymmetricAlgebra.ι Γ(X, U) Γ(E, U)
        ((a - algebraMap K Γ(X, U) (ev a)) • m) ∈ q.asHomogeneousIdeal.toIdeal := by
      have h1 : algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(E, U))
          (a - algebraMap K Γ(X, U) (ev a)) ∈ q.asHomogeneousIdeal.toIdeal := by
        have hc : a - algebraMap K Γ(X, U) (ev a) ∈ Ideal.comap
            (algebraMap Γ(X, U) (SymmetricAlgebra Γ(X, U) Γ(E, U)))
            q.asHomogeneousIdeal.toIdeal := by
          rw [hcontr, RingHom.mem_ker, map_sub, hevev, sub_self]
        exact hc
      rw [map_smul, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ h1
    have hker : ℓ ((a - algebraMap K Γ(X, U) (ev a)) • m) = 0 := by
      by_contra hne
      exact (hℓdet _).mp hne hmem
    have hconst : ℓ (algebraMap K Γ(X, U) (ev a) • m) = ev a * ℓ m := by
      rw [IsScalarTower.algebraMap_smul, map_smul, smul_eq_mul]
    rw [sub_smul, map_sub, hconst, sub_eq_zero] at hker
    exact hker
  refine ⟨ev, ℓ, hevev, hℓA, hℓdet, fun Ψ hΨa hΨι => ?_⟩
  exact chartPoint_ideal_eq_ker ev (fun k => ⟨algebraMap K _ k, hevev k⟩) q hqclosed
    (by rw [hqev]) ℓ.toAddMonoidHom hℓdet hℓA Ψ hΨa hΨι

/-- A family of chart points lying over `ev` by constants lies over the base field, when
`ev` fixes the constants. -/
theorem chartFamily_comp_structureMap {K : Type} [Field K] {X : Scheme}
    [X.Over (Spec (CommRingCat.of K))] {E : X.Modules} [E.IsQuasicoherent] (U : X.affineOpens)
    [Algebra K Γ(X, U)]
    (halg : ∀ k : K, algebraMap K Γ(X, U) k =
      ((X.baseRingToStructurePresheaf K).app (op (U : X.Opens))).hom k)
    (ev : Γ(X, U) →+* K) (hev : ∀ k : K, ev (algebraMap K Γ(X, U) k) = k)
    (qF : Spec (CommRingCat.of K[X]) ⟶ affineProjectiveBundle Γ(X, U) Γ(E, U))
    (hqF : qF ≫ affineProjectiveBundle.π Γ(X, U) Γ(E, U) =
      Spec.map (CommRingCat.ofHom (C.comp ev))) :
    (qF ≫ (projectiveBundleGluingData E).cover.f U) ≫
        (E.projectiveBundleπ ≫ (X ↘ Spec (CommRingCat.of K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K K[X])) := by
  have hcover : (projectiveBundleGluingData E).cover.f U ≫ E.projectiveBundleπ =
      affineProjectiveBundle.π Γ(X, U) Γ(E, U) ≫ U.2.fromSpec := by
    exact (projectiveBundleGluingData E).ι_toBase U
  set x := X ↘ Spec (CommRingCat.of K) with hx
  have hbase : U.2.fromSpec ≫ x = Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, U))) := by
    have htop : (U : X.Opens) ≤ x ⁻¹ᵁ ⊤ := le_top
    have hring : CommRingCat.ofHom (algebraMap K Γ(X, U)) =
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ x.appLE ⊤ U htop := by
      ext k
      rw [CommRingCat.hom_ofHom, halg k,
        Scheme.baseRingToStructurePresheaf_app_eq_appLE K X U]
    rw [hring, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top,
      IsAffineOpen.SpecMap_appLE_fromSpec x (isAffineOpen_top _) U.2 htop]
  have h1 : (qF ≫ (projectiveBundleGluingData E).cover.f U) ≫ (E.projectiveBundleπ ≫ x) =
      (qF ≫ affineProjectiveBundle.π Γ(X, U) Γ(E, U)) ≫ (U.2.fromSpec ≫ x) :=
    calc _ = qF ≫ ((projectiveBundleGluingData E).cover.f U ≫ E.projectiveBundleπ) ≫ x :=
          (Category.assoc _ _ _).trans
            (congrArg (fun m => qF ≫ m) (Category.assoc _ _ _).symm)
      _ = qF ≫ (affineProjectiveBundle.π Γ(X, U) Γ(E, U) ≫ U.2.fromSpec) ≫ x :=
          congrArg (fun m => qF ≫ m ≫ x) hcover
      _ = _ := (congrArg (fun m => qF ≫ m) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _).symm
  rw [h1, hqF, hbase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun g => Spec.map (CommRingCat.ofHom g)) (RingHom.ext fun k => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, hev]
  rfl

end HodgeAtoms

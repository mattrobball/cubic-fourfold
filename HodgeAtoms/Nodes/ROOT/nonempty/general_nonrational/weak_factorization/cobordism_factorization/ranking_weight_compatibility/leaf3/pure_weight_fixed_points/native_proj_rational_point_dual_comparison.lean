module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projectivization.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_dual_quotient_classification
import Hironaka.Algebra.SymmetricAlgebra.Away
public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Naturality of the comparison for the actual projective map and
contragredient dual map, once the classified comparison is fixed. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_comparison_naturality"]
theorem nativeProjective_rationalPoint_dualProjectivization_naturality
    (K : Type u) [Field K]
    (e : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
        {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
          q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _} ≃
          Projectivization K (Module.Dual K V))
    (hclass : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (q : {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
          q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _})
        (φ : Module.Dual K V) (hφ : φ ≠ 0),
          (e V q = Projectivization.mk K φ hφ ↔
            ((q.1.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
              RingHom.ker (SymmetricAlgebra.lift
                (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                  (Polynomial.X : Polynomial K))).toRingHom)) ∧
          (∀ v : V,
            SymmetricAlgebra.lift
              (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                (Polynomial.X : Polynomial K))
              (SymmetricAlgebra.ι K V v) = Polynomial.C (φ v) * Polynomial.X)) :
      ∀ (W : Type u) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
        (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (f : V →ₗ[K] W)
        (hf : Submodule.span K (Set.range f) = ⊤)
        (q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K W)
        (hq : q ≫ AlgebraicGeometry.affineProjectiveBundle.π K W = 𝟙 _),
          e V ⟨q ≫ AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf, by
            rw [Category.assoc, AlgebraicGeometry.affineProjectiveBundle.map_π]
            simpa [Category.assoc] using hq⟩ =
            Projectivization.map f.dualMap
              (LinearMap.dualMap_injective_iff.mpr <| by
                apply LinearMap.range_eq_top.mp
                apply le_antisymm
                · exact le_top
                · calc
                    ⊤ = Submodule.span K (Set.range f) := hf.symm
                    _ ≤ LinearMap.range f := Submodule.span_le.mpr <|
                      Set.range_subset_iff.mpr fun v => LinearMap.mem_range_self f v)
              (e W ⟨q, hq⟩) := by
  intro W _ _ _ V _ _ _ f hf q hq
  obtain ⟨φ, hφ, hrep⟩ : ∃ φ : Module.Dual K W, ∃ hφ : φ ≠ 0,
      Projectivization.mk K φ hφ = e W ⟨q, hq⟩ := by
    refine Projectivization.ind ?_ (e W ⟨q, hq⟩)
    intro φ hφ
    exact ⟨φ, hφ, rfl⟩
  have hf_surj : Function.Surjective f := by
    have hrange : LinearMap.range f = ⊤ := by
      apply le_antisymm le_top
      calc
        ⊤ = Submodule.span K (Set.range f) := hf.symm
        _ ≤ LinearMap.range f :=
          Submodule.span_le.mpr <|
            Set.range_subset_iff.mpr fun v => LinearMap.mem_range_self f v
    exact LinearMap.range_eq_top.mp hrange
  have hφf : φ.comp f ≠ 0 := by
    intro hzero
    apply hφ
    ext w
    obtain ⟨v, rfl⟩ := hf_surj w
    have hv := LinearMap.congr_fun hzero v
    simpa using hv
  have hWker := (hclass W ⟨q, hq⟩ φ hφ).1.mp hrep.symm
  have hevalW_ι : ∀ w : W,
      SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight (Polynomial.X : Polynomial K))
        (SymmetricAlgebra.ι K W w) = Polynomial.C (φ w) * Polynomial.X :=
    (hclass W ⟨q, hq⟩ φ hφ).2
  have heval_comp :
      (SymmetricAlgebra.lift
        (((Algebra.linearMap K (Polynomial K)).comp (φ.comp f)).smulRight
          (Polynomial.X : Polynomial K))).toRingHom =
        (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
            (Polynomial.X : Polynomial K))).toRingHom.comp
          (SymmetricAlgebra.hironakaGradedMap (RingHom.id K) f).toRingHom := by
    refine SymmetricAlgebra.ringHom_ext_of_algebraMap (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom,
        SymmetricAlgebra.gradedMap_algebraMap, RingHom.id_apply]
      show (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp (φ.comp f)).smulRight
            (Polynomial.X : Polynomial K))) (algebraMap K (SymmetricAlgebra K V) r) =
        (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
            (Polynomial.X : Polynomial K))) (algebraMap K (SymmetricAlgebra K W) r)
      rw [AlgHom.commutes, AlgHom.commutes]
    · simp only [RingHom.comp_apply, GradedRingHom.coe_toRingHom,
        SymmetricAlgebra.gradedMap_ι]
      show (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp (φ.comp f)).smulRight
            (Polynomial.X : Polynomial K))) (SymmetricAlgebra.ι K V v) =
        (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
            (Polynomial.X : Polynomial K))) (SymmetricAlgebra.ι K W (f v))
      have hV := (hclass V ⟨q ≫ AlgebraicGeometry.affineProjectiveBundle.map
          (RingHom.id K) f hf, by
          rw [Category.assoc, AlgebraicGeometry.affineProjectiveBundle.map_π]
          simpa [Category.assoc] using hq⟩ (φ.comp f) hφf).2 v
      rw [hV, hevalW_ι (f v)]
      rfl
  have hmap_eq : AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf =
      AlgebraicGeometry.Proj.map
        (SymmetricAlgebra.hironakaGradedMap (RingHom.id K) f)
        (SymmetricAlgebra.irrelevant_le_map_gradedMap (RingHom.id K) f hf) := rfl
  have hbase_map : ∀ p : ProjectiveSpectrum
        (SymmetricAlgebra.grading K W),
      (AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf).base p =
        AlgebraicGeometry.ProjectiveSpectrum.comapFun
          (SymmetricAlgebra.hironakaGradedMap (RingHom.id K) f)
          (SymmetricAlgebra.irrelevant_le_map_gradedMap (RingHom.id K) f hf) p := by
    intro p
    rw [hmap_eq]
    rfl
  have hidealComp :
      ((q ≫ AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf).base
          (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
        RingHom.ker (SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp (φ.comp f)).smulRight
            (Polynomial.X : Polynomial K))).toRingHom := by
    calc ((q ≫ AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf).base
            (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal
        = ((AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf).base
            (q.base (⊥ : PrimeSpectrum K))).asHomogeneousIdeal.toIdeal := by
          rw [AlgebraicGeometry.Scheme.Hom.comp_base]
          rfl
      _ = (AlgebraicGeometry.ProjectiveSpectrum.comapFun
            (SymmetricAlgebra.hironakaGradedMap (RingHom.id K) f)
            (SymmetricAlgebra.irrelevant_le_map_gradedMap (RingHom.id K) f hf)
            (q.base (⊥ : PrimeSpectrum K))).asHomogeneousIdeal.toIdeal :=
          congrArg (fun p : ProjectiveSpectrum
              (SymmetricAlgebra.grading K V) => p.asHomogeneousIdeal.toIdeal)
            (hbase_map (q.base (⊥ : PrimeSpectrum K)))
      _ = (HomogeneousIdeal.comap
            (SymmetricAlgebra.hironakaGradedMap (RingHom.id K) f)
            (q.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal).toIdeal :=
          congrArg HomogeneousIdeal.toIdeal
            (AlgebraicGeometry.ProjectiveSpectrum.comapFun_asHomogeneousIdeal _ _
              (q.base (⊥ : PrimeSpectrum K)))
      _ = (q.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal.comap
            (SymmetricAlgebra.hironakaGradedMap (RingHom.id K) f) :=
          HomogeneousIdeal.toIdeal_comap _
      _ = (RingHom.ker (SymmetricAlgebra.lift
              (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                (Polynomial.X : Polynomial K))).toRingHom).comap
            (SymmetricAlgebra.hironakaGradedMap (RingHom.id K) f) := by
          rw [hWker]
      _ = RingHom.ker ((SymmetricAlgebra.lift
              (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                (Polynomial.X : Polynomial K))).toRingHom.comp
            (SymmetricAlgebra.hironakaGradedMap (RingHom.id K) f).toRingHom) :=
          RingHom.comap_ker _ _
      _ = RingHom.ker (SymmetricAlgebra.lift
            (((Algebra.linearMap K (Polynomial K)).comp (φ.comp f)).smulRight
              (Polynomial.X : Polynomial K))).toRingHom := by
          rw [← heval_comp]
  rw [← hrep, Projectivization.map_mk]
  refine (hclass V _ (f.dualMap φ) (by
    rw [LinearMap.dualMap_apply']
    exact hφf)).1.mpr ?_
  rw [LinearMap.dualMap_apply']
  exact hidealComp

/-- A `K`-rational point of the native projective bundle is a morphism over
`Spec K`. Under the canonical comparison with Mathlib's dual projectivization,
the point ideal is the kernel of the *homogeneous* map to `K[X]` sending
`v` to `φ v * X`. The base condition excludes semilinear `Scheme.Hom`s, and the
polynomial target keeps the kernel homogeneous (in particular, when `V = K`
and `φ` is the identity its kernel is zero). Naturality is for the actual
projective map induced by a spanning linear map and its contragredient dual.
-/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison"]
theorem exists_nativeProjective_rationalPoint_dualProjectivization_comparison
    (K : Type u) [Field K] :
    ∃ e : (∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
        {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
          q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _} ≃
          Projectivization K (Module.Dual K V)),
      (∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (q : {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
          q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _})
        (φ : Module.Dual K V) (hφ : φ ≠ 0),
          (e V q = Projectivization.mk K φ hφ ↔
            ((q.1.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
              RingHom.ker (SymmetricAlgebra.lift
                (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                  (Polynomial.X : Polynomial K))).toRingHom)) ∧
          (∀ v : V,
            SymmetricAlgebra.lift
              (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                (Polynomial.X : Polynomial K))
              (SymmetricAlgebra.ι K V v) = Polynomial.C (φ v) * Polynomial.X)) ∧
      (∀ (W : Type u) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
        (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (f : V →ₗ[K] W)
        (hf : Submodule.span K (Set.range f) = ⊤)
        (q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K W)
        (hq : q ≫ AlgebraicGeometry.affineProjectiveBundle.π K W = 𝟙 _),
          e V ⟨q ≫ AlgebraicGeometry.affineProjectiveBundle.map (RingHom.id K) f hf, by
            rw [Category.assoc, AlgebraicGeometry.affineProjectiveBundle.map_π]
            simpa [Category.assoc] using hq⟩ =
            Projectivization.map f.dualMap
              (LinearMap.dualMap_injective_iff.mpr <| by
                apply LinearMap.range_eq_top.mp
                apply le_antisymm
                · exact le_top
                · calc
                    ⊤ = Submodule.span K (Set.range f) := hf.symm
                    _ ≤ LinearMap.range f := Submodule.span_le.mpr <|
                      Set.range_subset_iff.mpr fun v => LinearMap.mem_range_self f v)
              (e W ⟨q, hq⟩)) := by
  obtain ⟨e, hclass⟩ :=
    nativeProjective_rationalPoint_dualProjectivization_classification K
  refine ⟨e, hclass, ?_⟩
  exact nativeProjective_rationalPoint_dualProjectivization_naturality K e hclass

end HodgeAtoms

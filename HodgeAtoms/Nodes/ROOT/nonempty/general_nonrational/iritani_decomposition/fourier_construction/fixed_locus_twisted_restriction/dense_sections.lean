module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.RingTheory.FiniteType.Tensor.PointSeparation
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor

import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityRestriction
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory
open scoped MonObj MonoidalCategory TensorProduct
public section
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A dense collection of rational points in a reduced affine parameter
scheme detects equality after product with an arbitrary base, even if the
base has nilpotents. -/
theorem bigJFixed_dense_sections {K B : Type} [Field K] [CommRing B] [Algebra K B]
    [IsReduced B] {J : Type*}
    (g : J → (𝟙_ (Over (Spec (CommRingCat.of K))) ⟶
      (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K))))
    (hd : Dense (Set.range fun i => (g i).left (IsLocalRing.closedPoint K)))
    (X T : Over (Spec (CommRingCat.of K))) [IsSeparated X.hom]
    (u v : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K)) ⊗ T ⟶ X)
    (h : ∀ i, CartesianMonoidalCategory.lift (toUnit T ≫ g i) (𝟙 T) ≫ u =
      CartesianMonoidalCategory.lift (toUnit T ≫ g i) (𝟙 T) ≫ v) : u = v := by
  classical
  have exists_p (i) : ∃ p : B →ₐ[K] K, Spec.map (CommRingCat.ofHom p.toRingHom) = (g i).left := by
    have hw : (g i).left ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) =
        Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
      rw [show CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) from rfl, Spec.map_id]
      exact Over.w (g i)
    exact ⟨_,Stacks.Deformation.Artin.specMap_algHom_of_schemeMap K (g i).left hw⟩
  choose p hp using exists_p
  have sep (b : B) (hb : ∀ i, p i b = 0) : b = 0 := by
    have hz : PrimeSpectrum.zeroLocus ({b} : Set B) = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← hd.closure_eq]
      refine closure_minimal ?_ (PrimeSpectrum.isClosed_zeroLocus _)
      rintro _ ⟨i,rfl⟩
      dsimp only
      rw [← hp i]
      apply Set.singleton_subset_iff.mpr
      change p i b ∈ (IsLocalRing.closedPoint K).asIdeal
      rw [hb]
      exact zero_mem _
    exact (show IsNilpotent b from (PrimeSpectrum.zeroLocus_eq_univ_iff _).mp hz
      (Set.mem_singleton b)).eq_zero
  have h_tensor_closed (A : Type) [CommRing A] [Algebra K A]
      (E : Scheme) (j : E ⟶ Spec (CommRingCat.of (B ⊗[K] A))) [IsClosedImmersion j]
      (hlift : ∀ i, ∃ l : Spec (CommRingCat.of A) ⟶ E,
        l ≫ j = Spec.map (CommRingCat.ofHom
          (((Algebra.TensorProduct.lid K A).toAlgHom.comp
            (Algebra.TensorProduct.map (p i) (AlgHom.id K A))).toRingHom))) : IsIso j := by
    let R := B ⊗[K] A
    let e (p : B →ₐ[K] K) : R →+* A :=
      ((Algebra.TensorProduct.lid K A).toAlgHom.comp
        (Algebra.TensorProduct.map p (AlgHom.id K A))).toRingHom
    apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
    apply Scheme.IdealSheafData.ext_of_isAffine
    apply le_antisymm _ bot_le
    intro x hx
    have hxzero : (Scheme.ΓSpecIso (CommRingCat.of R)).hom x = 0 := by
      refine TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero (fun i => (p i).toLinearMap) sep _ ?_
      intro i
      apply (Algebra.TensorProduct.lid K A).injective
      change e (p i) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom x) = 0
      obtain ⟨l, hl⟩ := hlift i
      have hle : j.ker ≤ (Spec.map (CommRingCat.ofHom (e (p i)))).ker := by
        rw [← hl]
        exact Scheme.Hom.le_ker_comp _ _
      have hx' := hle ⟨⊤, isAffineOpen_top _⟩ hx
      rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hx'
      change (Spec.map (CommRingCat.ofHom (e (p i)))).appTop x = 0 at hx'
      have hn := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (e (p i)))) x
      calc
        e (p i) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom x) =
            (Scheme.ΓSpecIso (CommRingCat.of A)).hom
              ((Spec.map (CommRingCat.ofHom (e (p i)))).appTop x) := hn.symm
        _ = 0 := by rw [hx']; exact map_zero _
    have : x = 0 := by
      exact (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom).injective (by simpa using hxzero)
    simpa only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] using this
  have h_affine_density (A : Type) [CommRing A] [Algebra K A]
      (X : Over (Spec (CommRingCat.of K))) [IsSeparated X.hom]
      (u v : (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K)) ⊗
        (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) ⟶ X)
      (ha : ∀ i,
        CartesianMonoidalCategory.lift (toUnit _ ≫ g i) (𝟙 _) ≫ u =
          CartesianMonoidalCategory.lift (toUnit _ ≫ g i) (𝟙 _) ≫ v) : u = v := by
    let H := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K))
    let T := (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K))
    let k : (H ⊗ T).left ≅ Spec (CommRingCat.of (B ⊗[K] A)) :=
      pullbackSpecIso K B A
    let j := Limits.equalizer.ι u v
    have hj : IsIso (j.left ≫ k.hom) := by
      apply h_tensor_closed A
      intro i
      let s : T ⟶ H ⊗ T := CartesianMonoidalCategory.lift (toUnit T ≫ g i) (𝟙 T)
      refine ⟨(Limits.equalizer.lift s (ha i)).left, ?_⟩
      change (Limits.equalizer.lift s (ha i) ≫ Limits.equalizer.ι u v).left ≫ k.hom = _
      rw [Limits.equalizer.lift_ι]
      change s.left ≫ k.hom = _
      rw [← cancel_mono k.inv, Category.assoc, k.hom_inv_id, Category.comp_id]
      apply Limits.pullback.hom_ext
      · change s.left ≫ Limits.pullback.fst _ _ = _
        simp only [s, Over.lift_left, Limits.pullback.lift_fst, Over.comp_left]
        rw [← hp]
        change T.hom ≫ Spec.map (CommRingCat.ofHom (p i).toRingHom) = _
        change Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫ _ =
          _ ≫ (pullbackSpecIso K B A).inv ≫
            Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K B)))
              (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        rw [pullbackSpecIso_inv_fst, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext b
        simp [Algebra.algebraMap_eq_smul_one]
      · change s.left ≫ Limits.pullback.snd _ _ = _
        simp only [s, Over.lift_left, Limits.pullback.lift_snd, Over.id_left]
        change 𝟙 (Spec (CommRingCat.of A)) =
          _ ≫ (pullbackSpecIso K B A).inv ≫
            Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K B)))
              (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
        rw [← Spec.map_id]
        congr 1
        ext a
        simp
    have : IsIso j.left := IsIso.of_isIso_comp_right j.left k.hom
    apply Over.OverMorphism.ext
    apply (cancel_epi j.left).mp
    exact congrArg Over.Hom.left (Limits.equalizer.condition u v)
  let H := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K))
  let U := T.left.affineOpenCover
  let V := Scheme.Pullback.openCoverOfRight U.openCover H.hom T.hom
  apply Over.OverMorphism.ext
  apply V.hom_ext
  intro a
  let A := U.X a
  let α : CommRingCat.of K ⟶ A :=
    (Spec.fullyFaithful.preimage (U.f a ≫ T.hom)).unop
  let : Algebra K A := α.hom.toAlgebra
  let TA : Over (Spec (CommRingCat.of K)) := Over.mk (U.f a ≫ T.hom)
  let f : TA ⟶ T := Over.homMk (U.f a)
  let e : TA ≅ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) :=
    Over.isoMk (Iso.refl _) (by
      change Spec.map α = U.f a ≫ T.hom
      exact Spec.fullyFaithful.map_preimage _)
  have hres : MonoidalCategory.whiskerLeft H e.inv ≫
      (MonoidalCategory.whiskerLeft H f ≫ u) =
      MonoidalCategory.whiskerLeft H e.inv ≫
        (MonoidalCategory.whiskerLeft H f ≫ v) := by
    apply h_affine_density A X
    intro i
    have heq := congrArg (fun m => e.inv ≫ f ≫ m) (h i)
    simpa only [H, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft,
      CartesianMonoidalCategory.comp_lift, Category.id_comp, Category.comp_id,
      comp_toUnit] using heq
  have hres' : MonoidalCategory.whiskerLeft H f ≫ u =
      MonoidalCategory.whiskerLeft H f ≫ v :=
    (cancel_epi (MonoidalCategory.whiskerLeft H e.inv)).mp hres
  change (MonoidalCategory.whiskerLeft H f ≫ u).left =
    (MonoidalCategory.whiskerLeft H f ≫ v).left
  exact congrArg Over.Hom.left hres'

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated
import StacksFrontier.RingTheory.GeometricallyIntegral.GenericPointIrreducible
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
import TauCeti.Geometry.Toric.Algebraic.Fan.Normal
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Basic properties of the toric scheme of a fan

The toric scheme of a fan (with finitely many cones, as always here) is of finite type, quasi-compact
and separated over the base, its dense torus is dense, and it is integral when the fan has a cone.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.Toric

open scoped TensorProduct

namespace HodgeAtoms

section FanProperties

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
variable (Φ : TauCeti.Toric.Fan i) (hΦ : Nonempty Φ.cones)

private lemma finiteType_affineCoordinateRing (σ : Φ.cones) :
    Algebra.FiniteType ℂ (affineCoordinateRing Φ.lattice σ.val) := by
  have hfg : Monoid.FG (Multiplicative (dualSemigroup Φ.lattice σ.val)) :=
    AddMonoid.fg_iff_mul_fg.mp ((Φ.isToricCone σ.property).fg_dualSemigroup Φ.lattice)
  have : IsMulFG (Multiplicative (dualSemigroup Φ.lattice σ.val)) := hfg
  exact MonoidAlgebra.finiteType_iff_fg.mpr inferInstance

private lemma locallyOfFiniteType_specMap_affineCoordinateRing (σ : Φ.cones) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.val)))) := by
  have := finiteType_affineCoordinateRing Φ σ
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (show RingHom.FiniteType (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.val)) from
      RingHom.finiteType_algebraMap.mpr inferInstance)

theorem locallyOfFiniteType_algebraicRealizationStructureMap :
    LocallyOfFiniteType Φ.algebraicRealizationStructureMap := by
  have : ∀ σ : Φ.affineToricOpenCover.I₀, IsAffine (Φ.affineToricOpenCover.X σ) :=
    fun σ => inferInstanceAs (IsAffine (Φ.affineToricChart σ))
  refine HasRingHomProperty.of_source_openCover Φ.affineToricOpenCover (fun σ => ?_)
  show RingHom.FiniteType (((Φ.affineToricChartι σ) ≫
    Φ.algebraicRealizationStructureMap).appTop.hom)
  rw [Φ.affineToricChartι_comp_algebraicRealizationStructureMap σ]
  have := finiteType_affineCoordinateRing Φ σ
  have hnat := Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.val)))
  have happ : (Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (affineCoordinateRing Φ.lattice σ.val)))).appTop =
      (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom (algebraMap ℂ
        (affineCoordinateRing Φ.lattice σ.val)) ≫ (Scheme.ΓSpecIso _).inv := by
    refine (CategoryTheory.cancel_mono
      (Scheme.ΓSpecIso (CommRingCat.of (affineCoordinateRing Φ.lattice σ.val))).hom).mp ?_
    rw [hnat]
    simp [Category.assoc]
  rw [happ]
  simp only [CommRingCat.hom_comp]
  have hsurjRingInv : Function.Surjective (Scheme.ΓSpecIso
      (CommRingCat.of (affineCoordinateRing Φ.lattice σ.val))).inv.hom := by
    intro y
    refine ⟨(Scheme.ΓSpecIso _).hom.hom y, ?_⟩
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso
      (CommRingCat.of (affineCoordinateRing Φ.lattice σ.val))).hom_inv_id y
    simpa using h
  have hsurjCHom : Function.Surjective (Scheme.ΓSpecIso
      (CommRingCat.of ℂ)).hom.hom := by
    intro y
    refine ⟨(Scheme.ΓSpecIso _).inv.hom y, ?_⟩
    have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso
      (CommRingCat.of ℂ)).inv_hom_id y
    simpa using h
  exact RingHom.FiniteType.comp
    (RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ hsurjRingInv)
      (RingHom.finiteType_algebraMap.mpr inferInstance))
    (RingHom.FiniteType.of_surjective _ hsurjCHom)

private lemma isCompact_univ_algebraicRealization :
    IsCompact (Set.univ : Set Φ.algebraicRealization) := by
  have := Φ.finite_cones
  have hcov : (Set.univ : Set Φ.algebraicRealization) =
      ⋃ σ : Φ.cones, Set.range (Φ.affineToricChartι σ).base := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, true_iff]
    exact Φ.exists_affineToricChartι_apply_eq x
  rw [hcov]
  simpa using Set.Finite.isCompact_biUnion Set.finite_univ (fun σ _ =>
    isCompact_range (Φ.affineToricChartι σ).base.hom.continuous_toFun)

theorem quasiCompact_algebraicRealizationStructureMap :
    QuasiCompact Φ.algebraicRealizationStructureMap := by
  refine ⟨fun U hUopen _ => ?_⟩
  by_cases hU : U = Set.univ
  · subst hU
    simpa using isCompact_univ_algebraicRealization Φ
  · have hUe : U = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      apply hU
      ext z
      simp only [Set.mem_univ, iff_true]
      have hy0 : (⊥ : Ideal ℂ) = y.asIdeal := by
        symm
        have := y.isPrime
        exact Ideal.eq_bot_of_prime _
      have hz0 : (⊥ : Ideal ℂ) = z.asIdeal := by
        symm
        have := z.isPrime
        exact Ideal.eq_bot_of_prime _
      have hzy : z = y := by
        apply PrimeSpectrum.ext
        rw [← hz0, ← hy0]
      rw [hzy]
      exact hy
    subst hUe
    simp

private lemma injective_faceAffineCoordinateRingMap_bot (σ : Φ.cones) :
    Function.Injective (faceAffineCoordinateRingMap Φ.lattice
      ((Φ.isToricCone σ.property).salient.bot_isFaceOf)) := by
  have hdef : faceAffineCoordinateRingMap Φ.lattice
        ((Φ.isToricCone σ.property).salient.bot_isFaceOf) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ (AddMonoidHom.toMultiplicative
        (dualSemigroupMap Φ.lattice Φ.lattice (AddMonoidHom.id N) LinearMap.id
          (fun _ ↦ rfl)
          (fun _ hx => (Φ.isToricCone σ.property).salient.bot_isFaceOf.le hx))) := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      rw [← ofAdd_toAdd m]
      simp only [MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single]
      rw [faceAffineCoordinateRingMap_single]
      have hsub : (⟨((Multiplicative.toAdd m : dualSemigroup Φ.lattice σ.val) :
            N →+ ℤ),
            dualSemigroup_anti Φ.lattice (σ := (⊥ : PointedCone ℝ V)) (τ := σ.val)
              ((Φ.isToricCone σ.property).salient.bot_isFaceOf.le)
              (Multiplicative.toAdd m).property⟩ :
            dualSemigroup Φ.lattice (⊥ : PointedCone ℝ V)) =
          dualSemigroupMap Φ.lattice Φ.lattice (AddMonoidHom.id N) LinearMap.id
            (fun _ ↦ rfl) (fun _ hx => (Φ.isToricCone σ.property).salient.bot_isFaceOf.le hx)
            (Multiplicative.toAdd m) :=
        Subtype.ext (coe_dualSemigroupMap_id Φ.lattice _ (Multiplicative.toAdd m : dualSemigroup Φ.lattice σ.val)).symm
      simp only [hsub, AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd]
    · ext c <;> simp [MonoidAlgebra.mapDomainAlgHom_apply]
  rw [hdef]
  intro a b hab
  have hinj : Function.Injective (AddMonoidHom.toMultiplicative
      (dualSemigroupMap Φ.lattice Φ.lattice (AddMonoidHom.id N) LinearMap.id
        (fun _ ↦ rfl)
        (fun _ hx => (Φ.isToricCone σ.property).salient.bot_isFaceOf.le hx))) := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    have h := congrArg (fun t : dualSemigroup Φ.lattice (⊥ : PointedCone ℝ V) =>
      (t : N →+ ℤ)) (congrArg Multiplicative.toAdd hab)
    simp only [AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd] at h
    rw [show ((dualSemigroupMap Φ.lattice Φ.lattice (AddMonoidHom.id N) LinearMap.id
        (fun _ ↦ rfl) (fun _ hx => (Φ.isToricCone σ.property).salient.bot_isFaceOf.le hx))
        (Multiplicative.toAdd a) : N →+ ℤ) =
        ((Multiplicative.toAdd a : dualSemigroup Φ.lattice σ.val) : N →+ ℤ) from
        coe_dualSemigroupMap_id Φ.lattice _ _,
      show ((dualSemigroupMap Φ.lattice Φ.lattice (AddMonoidHom.id N) LinearMap.id
        (fun _ ↦ rfl) (fun _ hx => (Φ.isToricCone σ.property).salient.bot_isFaceOf.le hx))
        (Multiplicative.toAdd b) : N →+ ℤ) =
        ((Multiplicative.toAdd b : dualSemigroup Φ.lattice σ.val) : N →+ ℤ) from
        coe_dualSemigroupMap_id Φ.lattice _ _] at h
    exact h
  exact MonoidAlgebra.mapDomain_injective hinj hab

private lemma denseRange_faceAffineToricSchemeMap_bot (σ : Φ.cones) :
    DenseRange (faceAffineToricSchemeMap Φ.lattice
      ((Φ.isToricCone σ.property).salient.bot_isFaceOf)).base := by
  rw [faceAffineToricSchemeMap_def, Spec.map_base]
  exact RingHom.denseRange_comap_of_injective _
    (injective_faceAffineCoordinateRingMap_bot Φ σ)

theorem denseRange_denseTorusι :
    DenseRange (Φ.denseTorusι hΦ).base := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨σ, y, hy⟩ := Φ.exists_affineToricChartι_apply_eq x
  have hσ := denseRange_faceAffineToricSchemeMap_bot Φ σ
  rw [denseRange_iff_closure_range] at hσ
  have hrange : Set.range (Φ.denseTorusι hΦ).base =
      (Φ.affineToricChartι σ).base '' (Set.range
        (faceAffineToricSchemeMap Φ.lattice
          ((Φ.isToricCone σ.property).salient.bot_isFaceOf)).base) := by
    rw [Φ.denseTorusι_eq hΦ (Nonempty.intro σ), Φ.denseTorusι_face σ,
      Scheme.Hom.comp_base]
    simp only [TopCat.coe_comp, Set.range_comp]
  rw [← hy, hrange]
  exact image_closure_subset_closure_image
    (Φ.affineToricChartι σ).base.hom.continuous_toFun ⟨y, hσ.symm ▸ Set.mem_univ y, rfl⟩

include hΦ in
theorem isIntegral_algebraicRealization :
    AlgebraicGeometry.IsIntegral Φ.algebraicRealization := by
  have hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem hΦ.some.property
  have hdense : DenseRange (Φ.affineToricChartι ⟨⊥, hbot⟩).base := by
    rw [← Φ.denseTorusι_eq_affineToricChartι hΦ hbot]
    exact denseRange_denseTorusι Φ hΦ
  have : IrreducibleSpace Φ.algebraicRealization :=
    (Stacks.Algebra.irreducibleSpace_iff_of_isEmbedding_denseRange
      (Φ.affineToricChartι ⟨⊥, hbot⟩).isOpenEmbedding.isEmbedding hdense).mp inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

theorem isSeparated_algebraicRealizationStructureMap :
    IsSeparated Φ.algebraicRealizationStructureMap := by
  apply Stacks.AlgebraicGeometry.isSeparated_of_affine_intersections
  intro x₁ x₂ _
  obtain ⟨σ, y₁, hy₁⟩ := Φ.exists_affineToricChartι_apply_eq x₁
  obtain ⟨τ, y₂, hy₂⟩ := Φ.exists_affineToricChartι_apply_eq x₂
  refine ⟨(Φ.affineToricChartι σ).opensRange, (Φ.affineToricChartι τ).opensRange, ⊤,
    ?_, ?_, isAffineOpen_opensRange _, isAffineOpen_opensRange _, isAffineOpen_top _,
    le_top, le_top, ?_, ?_⟩
  · rw [← hy₁]
    exact ⟨y₁, rfl⟩
  · rw [← hy₂]
    exact ⟨y₂, rfl⟩
  · have hrange : (Φ.affineToricChartι σ).opensRange ⊓ (Φ.affineToricChartι τ).opensRange =
        (Φ.affineToricChartι (σ ⊓ τ)).opensRange := by
      apply TopologicalSpace.Opens.ext
      exact Φ.range_affineToricChartι_inter_range_affineToricChartι σ τ
    rw [hrange]
    exact isAffineOpen_opensRange _
  · -- Surjectivity of the section tensor map, transported to coordinate rings.
    set U := (Φ.affineToricChartι σ).opensRange
    set V := (Φ.affineToricChartι τ).opensRange
    have hUV : U ⊓ V = (Φ.affineToricChartι (σ ⊓ τ)).opensRange := by
      apply TopologicalSpace.Opens.ext
      exact Φ.range_affineToricChartι_inter_range_affineToricChartι σ τ
    let eσiso : Γ(Φ.algebraicRealization, U) ≅
        CommRingCat.of (affineCoordinateRing Φ.lattice σ.val) :=
      (asIso (Φ.algebraicRealization.presheaf.map
        (eqToHom (Φ.affineToricChartι σ).image_top_eq_opensRange).op)) ≪≫
        (((Φ.affineToricChartι σ).appIso ⊤) ≪≫ Scheme.ΓSpecIso _)
    let eτiso : Γ(Φ.algebraicRealization, V) ≅
        CommRingCat.of (affineCoordinateRing Φ.lattice τ.val) :=
      (asIso (Φ.algebraicRealization.presheaf.map
        (eqToHom (Φ.affineToricChartι τ).image_top_eq_opensRange).op)) ≪≫
        (((Φ.affineToricChartι τ).appIso ⊤) ≪≫ Scheme.ΓSpecIso _)
    let eUViso : Γ(Φ.algebraicRealization, U ⊓ V) ≅
        CommRingCat.of (affineCoordinateRing Φ.lattice (σ ⊓ τ).val) :=
      (asIso (Φ.algebraicRealization.presheaf.map (eqToHom hUV.symm).op)) ≪≫
        (asIso (Φ.algebraicRealization.presheaf.map
          (eqToHom (Φ.affineToricChartι (σ ⊓ τ)).image_top_eq_opensRange).op)) ≪≫
        (((Φ.affineToricChartι (σ ⊓ τ)).appIso ⊤) ≪≫ Scheme.ΓSpecIso _)
    let eσ := eσiso.commRingCatIsoToRingEquiv
    let eτ := eτiso.commRingCatIsoToRingEquiv
    let eUV := eUViso.commRingCatIsoToRingEquiv
    have hfaceσ : (σ ⊓ τ).val.IsFaceOf σ.val :=
      Φ.isFaceOf_of_le σ.property (σ ⊓ τ).property inf_le_left
    have hfaceτ : (σ ⊓ τ).val.IsFaceOf τ.val :=
      Φ.isFaceOf_of_le τ.property (σ ⊓ τ).property inf_le_right
    have hcompatσ : ∀ a : Γ(Φ.algebraicRealization, U),
        eUV (Φ.algebraicRealization.presheaf.map (homOfLE inf_le_left).op a) =
          faceAffineCoordinateRingMap Φ.lattice hfaceσ (eσ a) := by
      intro a
      have hhom : (Φ.algebraicRealization.presheaf.map (homOfLE inf_le_left).op) ≫
            eUViso.hom =
          eσiso.hom ≫ (Scheme.ΓSpecIso _).inv ≫
            (faceAffineToricSchemeMap Φ.lattice hfaceσ).appTop ≫
            (Scheme.ΓSpecIso _).hom := by
        simp only [eUViso, eσiso, Iso.trans_hom, asIso_hom, Category.assoc,
          Scheme.Hom.appIso_hom', ← Functor.map_comp,
          ← TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ) (τ := (σ ⊓ τ)) (σ := σ)
            hfaceσ, ← Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE,
          Scheme.Hom.appLE_map, Scheme.Hom.comp_appTop, CategoryTheory.Iso.hom_inv_id,
          Scheme.Hom.image_top_eq_opensRange, CategoryTheory.Category.id_comp]
        simp [hUV, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.image_top_eq_opensRange]
        have : IsOpenImmersion (faceAffineToricSchemeMap Φ.lattice hfaceσ) :=
          (Φ.isToricCone σ.property).rational.isOpenImmersion_faceAffineToricSchemeMap
            Φ.lattice hfaceσ
        have happLE : Scheme.Hom.appLE (Φ.affineToricChartι (σ ⊓ τ)) U ⊤
              (by show ⊤ ≤ (Φ.affineToricChartι (σ ⊓ τ)) ⁻¹ᵁ
                (Scheme.Hom.opensRange (Φ.affineToricChartι σ)); rw [← eq_top_iff]; ext x; simp only [← TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι hfaceσ, TopologicalSpace.Opens.mem_map, Scheme.Hom.mem_opensRange, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply]; exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩) =
            Scheme.Hom.appLE (Φ.affineToricChartι σ)
                (Scheme.Hom.opensRange (Φ.affineToricChartι σ)) ⊤
                (by rw [← eq_top_iff]; ext x; simp) ≫
              (faceAffineToricSchemeMap Φ.lattice hfaceσ).appTop := by
          calc Scheme.Hom.appLE (Φ.affineToricChartι (σ ⊓ τ)) U ⊤ _
              = Scheme.Hom.appLE (faceAffineToricSchemeMap Φ.lattice hfaceσ ≫
                  Φ.affineToricChartι σ) U ⊤ _ := by
                congr 1
                exact (TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι
                  hfaceσ).symm
            _ = Scheme.Hom.appLE (Φ.affineToricChartι σ)
                  (Scheme.Hom.opensRange (Φ.affineToricChartι σ))
                  ((faceAffineToricSchemeMap Φ.lattice hfaceσ).opensRange) _ ≫
                Scheme.Hom.appLE (faceAffineToricSchemeMap Φ.lattice hfaceσ)
                  ((faceAffineToricSchemeMap Φ.lattice hfaceσ).opensRange) ⊤ _ :=
                (Scheme.Hom.appLE_comp_appLE (faceAffineToricSchemeMap Φ.lattice hfaceσ)
                  (Φ.affineToricChartι σ) _
                  ((faceAffineToricSchemeMap Φ.lattice hfaceσ).opensRange) ⊤ _ _).symm
            _ = Scheme.Hom.appLE (Φ.affineToricChartι σ)
                  (Scheme.Hom.opensRange (Φ.affineToricChartι σ)) ⊤ _ ≫
                (faceAffineToricSchemeMap Φ.lattice hfaceσ).appTop := by
                rw [←Scheme.Hom.appLE_map (Φ.affineToricChartι σ) _ (homOfLE le_top).op]
                have hinner : (Φ.affineToricChart σ).presheaf.map (homOfLE le_top).op ≫
                      Scheme.Hom.appLE (faceAffineToricSchemeMap Φ.lattice hfaceσ)
                        ((faceAffineToricSchemeMap Φ.lattice hfaceσ).opensRange) ⊤
                        (by rw [← eq_top_iff, ← Scheme.Hom.image_top_eq_opensRange,
                          Scheme.Hom.preimage_image_eq]) =
                    (faceAffineToricSchemeMap Φ.lattice hfaceσ).appTop := by
                  simp only [Scheme.Hom.appLE, Scheme.Hom.naturality,
                    Scheme.Hom.naturality_assoc, Category.assoc, ←Functor.map_comp]
                  exact (congrArg (fun m => (faceAffineToricSchemeMap Φ.lattice hfaceσ).app ⊤ ≫ m)
                    ((congrArg (Φ.affineToricChart (σ ⊓ τ)).presheaf.map
                      (Subsingleton.elim _ _)).trans
                      (CategoryTheory.Functor.map_id _ _))).trans
                    (CategoryTheory.Category.comp_id _)
                rw [Category.assoc]
                exact congrArg _ hinner
        rw [← Category.assoc (Scheme.Hom.appLE (Φ.affineToricChartι σ)
          (Scheme.Hom.opensRange (Φ.affineToricChartι σ)) ⊤ _)
          (faceAffineToricSchemeMap Φ.lattice hfaceσ).appTop (Scheme.ΓSpecIso (CommRingCat.of (affineCoordinateRing Φ.lattice (σ.val ⊓ τ.val)))).hom]
        exact congrArg (· ≫ (Scheme.ΓSpecIso _).hom) happLE
      have hnat : (faceAffineToricSchemeMap Φ.lattice hfaceσ).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of
              (affineCoordinateRing Φ.lattice (σ ⊓ τ).val))).hom =
          (Scheme.ΓSpecIso (CommRingCat.of
              (affineCoordinateRing Φ.lattice σ.val))).hom ≫
            CommRingCat.ofHom (faceAffineCoordinateRingMap Φ.lattice hfaceσ).toRingHom := by
        rw [faceAffineToricSchemeMap_def]
        exact Scheme.ΓSpecIso_naturality _
      calc eUV (Φ.algebraicRealization.presheaf.map (homOfLE inf_le_left).op a)
          = (Scheme.ΓSpecIso _).hom ((faceAffineToricSchemeMap Φ.lattice hfaceσ).appTop
              ((Scheme.ΓSpecIso _).inv.hom (eσiso.hom.hom a))) :=
            ConcreteCategory.congr_hom hhom a
        _ = faceAffineCoordinateRingMap Φ.lattice hfaceσ
              ((Scheme.ΓSpecIso _).hom ((Scheme.ΓSpecIso _).inv.hom (eσiso.hom.hom a))) :=
            ConcreteCategory.congr_hom hnat _
        _ = faceAffineCoordinateRingMap Φ.lattice hfaceσ (eσ a) := by
            congr 1
            exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso
              (CommRingCat.of (affineCoordinateRing Φ.lattice σ.val))).inv_hom_id _
    have hcompatτ : ∀ b : Γ(Φ.algebraicRealization, V),
        eUV (Φ.algebraicRealization.presheaf.map (homOfLE inf_le_right).op b) =
          faceAffineCoordinateRingMap Φ.lattice hfaceτ (eτ b) := by
      intro b
      have hhom : (Φ.algebraicRealization.presheaf.map (homOfLE inf_le_right).op) ≫
            eUViso.hom =
          eτiso.hom ≫ (Scheme.ΓSpecIso _).inv ≫
            (faceAffineToricSchemeMap Φ.lattice hfaceτ).appTop ≫
            (Scheme.ΓSpecIso _).hom := by
        simp only [eUViso, eτiso, Iso.trans_hom, asIso_hom, Category.assoc,
          Scheme.Hom.appIso_hom', ← Functor.map_comp,
          ← TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ) (τ := (σ ⊓ τ)) (σ := τ)
            hfaceτ, ← Scheme.Hom.appLE_comp_appLE, Scheme.Hom.map_appLE,
          Scheme.Hom.appLE_map, Scheme.Hom.comp_appTop, CategoryTheory.Iso.hom_inv_id,
          Scheme.Hom.image_top_eq_opensRange, CategoryTheory.Category.id_comp]
        simp [hUV, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.image_top_eq_opensRange]
        have : IsOpenImmersion (faceAffineToricSchemeMap Φ.lattice hfaceτ) :=
          (Φ.isToricCone τ.property).rational.isOpenImmersion_faceAffineToricSchemeMap
            Φ.lattice hfaceτ
        have happLE : Scheme.Hom.appLE (Φ.affineToricChartι (σ ⊓ τ)) V ⊤
              (by show ⊤ ≤ (Φ.affineToricChartι (σ ⊓ τ)) ⁻¹ᵁ
                (Scheme.Hom.opensRange (Φ.affineToricChartι τ)); rw [← eq_top_iff]; ext x; simp only [← TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι hfaceτ, TopologicalSpace.Opens.mem_map, Scheme.Hom.mem_opensRange, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply]; exact ⟨fun _ => trivial, fun _ => ⟨_, rfl⟩⟩) =
            Scheme.Hom.appLE (Φ.affineToricChartι τ)
                (Scheme.Hom.opensRange (Φ.affineToricChartι τ)) ⊤
                (by rw [← eq_top_iff]; ext x; simp) ≫
              (faceAffineToricSchemeMap Φ.lattice hfaceτ).appTop := by
          calc Scheme.Hom.appLE (Φ.affineToricChartι (σ ⊓ τ)) V ⊤ _
              = Scheme.Hom.appLE (faceAffineToricSchemeMap Φ.lattice hfaceτ ≫
                  Φ.affineToricChartι τ) V ⊤ _ := by
                congr 1
                exact (TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι
                  hfaceτ).symm
            _ = Scheme.Hom.appLE (Φ.affineToricChartι τ)
                  (Scheme.Hom.opensRange (Φ.affineToricChartι τ))
                  ((faceAffineToricSchemeMap Φ.lattice hfaceτ).opensRange) _ ≫
                Scheme.Hom.appLE (faceAffineToricSchemeMap Φ.lattice hfaceτ)
                  ((faceAffineToricSchemeMap Φ.lattice hfaceτ).opensRange) ⊤ _ :=
                (Scheme.Hom.appLE_comp_appLE (faceAffineToricSchemeMap Φ.lattice hfaceτ)
                  (Φ.affineToricChartι τ) _
                  ((faceAffineToricSchemeMap Φ.lattice hfaceτ).opensRange) ⊤ _ _).symm
            _ = Scheme.Hom.appLE (Φ.affineToricChartι τ)
                  (Scheme.Hom.opensRange (Φ.affineToricChartι τ)) ⊤ _ ≫
                (faceAffineToricSchemeMap Φ.lattice hfaceτ).appTop := by
                rw [←Scheme.Hom.appLE_map (Φ.affineToricChartι τ) _ (homOfLE le_top).op]
                have hinner : (Φ.affineToricChart τ).presheaf.map (homOfLE le_top).op ≫
                      Scheme.Hom.appLE (faceAffineToricSchemeMap Φ.lattice hfaceτ)
                        ((faceAffineToricSchemeMap Φ.lattice hfaceτ).opensRange) ⊤
                        (by rw [← eq_top_iff, ← Scheme.Hom.image_top_eq_opensRange,
                          Scheme.Hom.preimage_image_eq]) =
                    (faceAffineToricSchemeMap Φ.lattice hfaceτ).appTop := by
                  simp only [Scheme.Hom.appLE, Scheme.Hom.naturality,
                    Scheme.Hom.naturality_assoc, Category.assoc, ←Functor.map_comp]
                  exact (congrArg (fun m => (faceAffineToricSchemeMap Φ.lattice hfaceτ).app ⊤ ≫ m)
                    ((congrArg (Φ.affineToricChart (σ ⊓ τ)).presheaf.map
                      (Subsingleton.elim _ _)).trans
                      (CategoryTheory.Functor.map_id _ _))).trans
                    (CategoryTheory.Category.comp_id _)
                rw [Category.assoc]
                exact congrArg _ hinner
        rw [← Category.assoc (Scheme.Hom.appLE (Φ.affineToricChartι τ)
          (Scheme.Hom.opensRange (Φ.affineToricChartι τ)) ⊤ _)
          (faceAffineToricSchemeMap Φ.lattice hfaceτ).appTop (Scheme.ΓSpecIso (CommRingCat.of (affineCoordinateRing Φ.lattice (σ.val ⊓ τ.val)))).hom]
        exact congrArg (· ≫ (Scheme.ΓSpecIso _).hom) happLE
      have hnat : (faceAffineToricSchemeMap Φ.lattice hfaceτ).appTop ≫
            (Scheme.ΓSpecIso (CommRingCat.of
              (affineCoordinateRing Φ.lattice (σ ⊓ τ).val))).hom =
          (Scheme.ΓSpecIso (CommRingCat.of
              (affineCoordinateRing Φ.lattice τ.val))).hom ≫
            CommRingCat.ofHom (faceAffineCoordinateRingMap Φ.lattice hfaceτ).toRingHom := by
        rw [faceAffineToricSchemeMap_def]
        exact Scheme.ΓSpecIso_naturality _
      calc eUV (Φ.algebraicRealization.presheaf.map (homOfLE inf_le_right).op b)
          = (Scheme.ΓSpecIso _).hom ((faceAffineToricSchemeMap Φ.lattice hfaceτ).appTop
              ((Scheme.ΓSpecIso _).inv.hom (eτiso.hom.hom b))) :=
            ConcreteCategory.congr_hom hhom b
        _ = faceAffineCoordinateRingMap Φ.lattice hfaceτ
              ((Scheme.ΓSpecIso _).hom ((Scheme.ΓSpecIso _).inv.hom (eτiso.hom.hom b))) :=
            ConcreteCategory.congr_hom hnat _
        _ = faceAffineCoordinateRingMap Φ.lattice hfaceτ (eτ b) := by
            congr 1
            exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso
              (CommRingCat.of (affineCoordinateRing Φ.lattice τ.val))).inv_hom_id _
    intro w
    have key : ∀ z : affineCoordinateRing Φ.lattice (σ ⊓ τ).val,
        ∃ t : Γ(Φ.algebraicRealization, U) ⊗[ℤ] Γ(Φ.algebraicRealization, V),
          eUV (Stacks.AlgebraicGeometry.sectionTensorMap Φ.algebraicRealization U V t) = z := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | single m c =>
        obtain ⟨mσ, hmσ, mτ, hmτ, hm⟩ :
            ∃ mσ ∈ dualSemigroup Φ.lattice σ.val, ∃ mτ ∈ dualSemigroup Φ.lattice τ.val,
              (mσ : N →+ ℤ) + (mτ : N →+ ℤ) =
                ((Multiplicative.toAdd m : dualSemigroup Φ.lattice (σ ⊓ τ).val) : N →+ ℤ) := by
          have hm' : ((Multiplicative.toAdd m : dualSemigroup Φ.lattice (σ ⊓ τ).val) :
                N →+ ℤ) ∈ dualSemigroup Φ.lattice σ.val ⊔ dualSemigroup Φ.lattice τ.val :=
            Φ.dualSemigroup_inf_eq_sup σ.property τ.property ▸
              (Multiplicative.toAdd m).property
          rw [AddSubmonoid.sup_eq_closure] at hm'
          generalize ((Multiplicative.toAdd m : dualSemigroup Φ.lattice (σ ⊓ τ).val) :
            N →+ ℤ) = x at hm' ⊢
          induction hm' using AddSubmonoid.closure_induction with
          | mem x hx =>
            rcases hx with hx | hx
            · exact ⟨x, hx, 0, AddSubmonoid.zero_mem _, by simp⟩
            · exact ⟨0, AddSubmonoid.zero_mem _, x, hx, by simp⟩
          | zero => exact ⟨0, AddSubmonoid.zero_mem _, 0, AddSubmonoid.zero_mem _, by simp⟩
          | add x y _ _ ihx ihy =>
            obtain ⟨a, ha, b, hb, rfl⟩ := ihx
            obtain ⟨c, hc, d, hd, rfl⟩ := ihy
            exact ⟨a + c, add_mem ha hc, b + d, add_mem hb hd,
              by simp [add_add_add_comm]⟩
        refine ⟨(eσ.symm (MonoidAlgebra.single (Multiplicative.ofAdd ⟨mσ, hmσ⟩) c)) ⊗ₜ[ℤ]
          (eτ.symm (MonoidAlgebra.single (Multiplicative.ofAdd ⟨mτ, hmτ⟩) 1)), ?_⟩
        have hsum : (⟨mσ, dualSemigroup_anti Φ.lattice (σ := σ.val ⊓ τ.val) (τ := σ.val) inf_le_left hmσ⟩ +
            ⟨mτ, dualSemigroup_anti Φ.lattice (σ := σ.val ⊓ τ.val) (τ := τ.val) inf_le_right hmτ⟩ :
            dualSemigroup Φ.lattice (σ ⊓ τ).val) =
            Multiplicative.toAdd m := Subtype.ext hm
        simp only [Stacks.AlgebraicGeometry.sectionTensorMap, Algebra.TensorProduct.lift_tmul]
        change eUV ((Φ.algebraicRealization.presheaf.map (homOfLE inf_le_left).op
            (eσ.symm (MonoidAlgebra.single (Multiplicative.ofAdd ⟨mσ, hmσ⟩) c))) *
          (Φ.algebraicRealization.presheaf.map (homOfLE inf_le_right).op
            (eτ.symm (MonoidAlgebra.single (Multiplicative.ofAdd ⟨mτ, hmτ⟩) 1)))) = _
        rw [map_mul, hcompatσ, hcompatτ, RingEquiv.apply_symm_apply,
          RingEquiv.apply_symm_apply, faceAffineCoordinateRingMap_single,
          faceAffineCoordinateRingMap_single, MonoidAlgebra.single_mul_single]
        rw [← ofAdd_add, hsum, ofAdd_toAdd, mul_one]
      | add z₁ z₂ ih₁ ih₂ =>
        obtain ⟨t₁, ht₁⟩ := ih₁
        obtain ⟨t₂, ht₂⟩ := ih₂
        exact ⟨t₁ + t₂, by simp [ht₁, ht₂]⟩
    obtain ⟨t, ht⟩ := key (eUV w)
    exact ⟨t, eUV.injective ht⟩

end FanProperties

end HodgeAtoms

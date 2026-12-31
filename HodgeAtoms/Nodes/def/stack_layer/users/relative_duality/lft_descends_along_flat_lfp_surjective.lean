module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_presentation.ring_source_descent_finite_presentation.faithfully_flat_finite_presentation_approximation

/-! # Locally of finite type descends along flat surjective morphisms

If `e : X ⟶ Y` is flat, locally of finite presentation and surjective, and the composition
`e ≫ f : X ⟶ Z` is locally of finite type, then `f : Y ⟶ Z` is locally of finite type.
No quasi-compactness of `e` is needed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- Locally of finite type descends along a flat, locally of finite presentation,
surjective morphism of schemes. -/
@[blueprint "lft_descends_along_flat_lfp_surjective"]
theorem lft_descends_along_flat_lfp_surjective {X Y Z : Scheme.{u}} (e : X ⟶ Y) (f : Y ⟶ Z)
    [Flat e] [LocallyOfFinitePresentation e] [Surjective e] (h : LocallyOfFiniteType (e ≫ f)) :
    LocallyOfFiniteType f := by
  classical
  have := h
  have flatGeneralizing : ∀ {X Y : Scheme.{u}} (g : X ⟶ Y) [Flat g], GeneralizingMap g := by
    intro X Y g _
    have hRingHomGeneralizing :=
      HasRingHomProperty.of_isZariskiLocalAtSource_of_isZariskiLocalAtTarget
        (topologically GeneralizingMap)
    change topologically GeneralizingMap g
    rw [HasRingHomProperty.iff_appLE (P := topologically GeneralizingMap)]
    intro U' V' h'
    algebraize [(g.appLE U' V' h').hom]
    apply Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp
    convert! Algebra.HasGoingDown.of_flat
    exact HasRingHomProperty.appLE @Flat g ‹_› U' V' h'
  have openMapAffine : ∀ {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
      (g : X ⟶ Y) [Flat g] [LocallyOfFinitePresentation g], IsOpenMap g := by
    intro X Y _ _ g _ _
    let g' := X.isoSpec.inv ≫ g ≫ Y.isoSpec.hom
    have hFlat' : Flat g' := by infer_instance
    have hLFP' : LocallyOfFinitePresentation g' := by infer_instance
    have hOpen' : IsOpenMap g' := by
      obtain ⟨φ, hφ⟩ := Spec.map_surjective g'
      have hFlatSpec : Flat (Spec.map φ) := by rw [hφ]; exact hFlat'
      have hLFPspec : LocallyOfFinitePresentation (Spec.map φ) := by rw [hφ]; exact hLFP'
      algebraize [φ.hom]
      rw [← hφ]
      convert! PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      · rw [Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap]
        exact flatGeneralizing (Spec.map φ)
      · apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp hLFPspec
    have hIsoX : IsOpenMap X.isoSpec.hom := X.isoSpec.hom.homeomorph.isOpenMap
    have hIsoY : IsOpenMap Y.isoSpec.inv := Y.isoSpec.inv.homeomorph.isOpenMap
    have hOpenComp : IsOpenMap (X.isoSpec.hom ≫ g') :=
      IsOpenMap.comp (f := X.isoSpec.hom) (g := g') hOpen' hIsoX
    have hOpenFull : IsOpenMap (X.isoSpec.hom ≫ g' ≫ Y.isoSpec.inv) :=
      IsOpenMap.comp (f := X.isoSpec.hom ≫ g') (g := Y.isoSpec.inv) hIsoY hOpenComp
    have hEq : X.isoSpec.hom ≫ g' ≫ Y.isoSpec.inv = g := by simp [g']
    rwa [hEq] at hOpenFull
  have affineDescent : ∀ {X Y Z : Scheme.{u}} [IsAffine X] [IsAffine Y] [IsAffine Z]
      (e : X ⟶ Y) (f : Y ⟶ Z) [Flat e] [LocallyOfFinitePresentation e] [Surjective e]
      [LocallyOfFiniteType (e ≫ f)], LocallyOfFiniteType f := by
    intro X Y Z _ _ _ e f _ _ _ _
    rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
    let R := Γ(Z, ⊤)
    let S' := Γ(Y, ⊤)
    let T := Γ(X, ⊤)
    let φ : R ⟶ S' := f.appTop
    let ψ : S' ⟶ T := e.appTop
    have hfp : ψ.hom.FinitePresentation :=
      HasRingHomProperty.appTop (P := @LocallyOfFinitePresentation) (f := e) inferInstance
    have hft_comp : (φ ≫ ψ).hom.FiniteType := by
      have heq : (e ≫ f).appTop = φ ≫ ψ := by simp [φ, ψ, Scheme.Hom.appTop]
      rw [← heq]
      exact HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (f := e ≫ f) inferInstance
    have hff : ψ.hom.FaithfullyFlat :=
      (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine (f := e)).mp
        ⟨inferInstance, inferInstance⟩
    obtain ⟨A₀, B₀, f₀, i, j, k, hfi, hjk, hf₀_fp, hj_ff, _, eAlg, _⟩ :=
      faithfully_flat_finite_presentation_approximation R S' T φ ψ hff hfp
    have hk_ft : k.hom.FiniteType := by
      have hcomp_eq : (f₀ ≫ j) ≫ k = φ ≫ ψ := by
        rw [Category.assoc, hjk, ← Category.assoc, hfi]
      rw [← hcomp_eq] at hft_comp
      exact RingHom.FiniteType.of_comp_finiteType hft_comp
    let : Algebra A₀ B₀ := j.hom.toAlgebra
    let : Algebra A₀ S' := i.hom.toAlgebra
    let : Algebra B₀ T := k.hom.toAlgebra
    have hBT : Algebra.FiniteType B₀ T := by
      rwa [← RingHom.finiteType_algebraMap]
    have hBtensor : Algebra.FiniteType B₀ (B₀ ⊗[A₀] S') :=
      Algebra.FiniteType.equiv hBT eAlg.symm
    have hff_alg : Module.FaithfullyFlat A₀ B₀ :=
      (RingHom.faithfullyFlat_algebraMap_iff (R := A₀) (S := B₀)).mp hj_ff
    have hAS : Algebra.FiniteType A₀ S' :=
      Algebra.FiniteType.of_finiteType_tensorProduct_of_faithfullyFlat B₀
    have hi_ft : i.hom.FiniteType :=
      (RingHom.finiteType_algebraMap (A := A₀) (B := S')).mpr hAS
    have hf₀_ft : f₀.hom.FiniteType := by
      let : Algebra R A₀ := f₀.hom.toAlgebra
      have : Algebra.FinitePresentation R A₀ := hf₀_fp
      exact (RingHom.finiteType_algebraMap (A := R) (B := A₀)).mpr inferInstance
    have hφ_ft : φ.hom.FiniteType := by
      rw [← hfi]
      exact hi_ft.comp hf₀_ft
    exact hφ_ft
  have : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
  have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType)
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFiniteType)
  have affineTargetSource : ∀ {X Y Z : Scheme.{u}} [IsAffine Y] [IsAffine Z]
      (e : X ⟶ Y) (f : Y ⟶ Z) [Flat e] [LocallyOfFinitePresentation e] [Surjective e]
      [LocallyOfFiniteType (e ≫ f)], LocallyOfFiniteType f := by
    intro X Y Z _ _ e f _ _ hs hp
    let 𝒰 := X.affineCover
    let g (i : 𝒰.I₀) : 𝒰.X i ⟶ Y := 𝒰.f i ≫ e
    have hopen (i : 𝒰.I₀) : IsOpen (Set.range (g i)) := by
      have : Flat (g i) := by dsimp [g]; infer_instance
      have : LocallyOfFinitePresentation (g i) := by dsimp [g]; infer_instance
      exact (openMapAffine (g i)).isOpen_range
    have hcover' : Set.univ ⊆ ⋃ i, Set.range (g i) := by
      intro x _
      obtain ⟨w, hw⟩ := hs.surj x
      obtain ⟨i, y, hy⟩ := 𝒰.exists_eq w
      refine Set.mem_iUnion.mpr ⟨i, ⟨y, ?_⟩⟩
      change e (𝒰.f i y) = x
      rw [hy, hw]
    obtain ⟨t, ht⟩ :=
      isCompact_univ.elim_finite_subcover (fun i : 𝒰.I₀ => Set.range (g i)) hopen hcover'
    let J := {i : 𝒰.I₀ // i ∈ t}
    have hFiniteJ : Finite J := inferInstance
    let a : (∐ fun i : J => 𝒰.X i.1) ⟶ Y :=
      Limits.Sigma.desc fun i : J => g i.1
    have hAffineA : IsAffine (∐ fun i : J => 𝒰.X i.1) := inferInstance
    have hrange : ⋃ i : J, Set.range (g i.1) = Set.univ := by
      apply Set.eq_univ_iff_forall.mpr
      intro x
      have hx := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨i, hi, y, hy⟩
      exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
    have haS : Surjective a := Surjective.sigmaDesc_of_union_range_eq_univ hrange
    have haFlat : Flat a := by
      apply IsZariskiLocalAtSource.sigmaDesc
      intro i
      dsimp [g]; infer_instance
    have haLFP : LocallyOfFinitePresentation a := by
      apply IsZariskiLocalAtSource.sigmaDesc
      intro i
      dsimp [g]; infer_instance
    have haLFT : LocallyOfFiniteType (a ≫ f) := by
      have hSigma : LocallyOfFiniteType (Limits.Sigma.desc fun i : J => g i.1 ≫ f) := by
        apply IsZariskiLocalAtSource.sigmaDesc
        intro i
        exact IsZariskiLocalAtSource.comp hp (𝒰.f i.1)
      have hEq : a ≫ f = Limits.Sigma.desc (fun i : J => g i.1 ≫ f) := by
        apply CategoryTheory.Limits.Sigma.hom_ext
        intro i
        simp [a, g, Category.assoc]
      rwa [hEq]
    exact affineDescent a f
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @LocallyOfFiniteType)
    (fun i : Z.affineOpens => i.1) (iSup_affineOpens_eq_top Z)]
  intro v
  let f₁ := f ∣_ v.1
  let e₁ := e ∣_ (f ⁻¹ᵁ v.1)
  have he₁_flat : Flat e₁ := by dsimp [e₁]; infer_instance
  have he₁_lfp : LocallyOfFinitePresentation e₁ := by dsimp [e₁]; infer_instance
  have hs₁ : Surjective e₁ := IsZariskiLocalAtTarget.restrict ‹Surjective e› (f ⁻¹ᵁ v.1)
  have hp₁ : LocallyOfFiniteType (e₁ ≫ f₁) := by
    have hcomp' : (e ≫ f) ∣_ v.1 = e₁ ≫ f₁ := by
      dsimp [e₁, f₁]
      rw [morphismRestrict_comp]
    rw [← hcomp']
    exact IsZariskiLocalAtTarget.restrict ‹LocallyOfFiniteType (e ≫ f)› v.1
  let X₀ := (f ⁻¹ᵁ v.1).toScheme
  have : LocallyOfFiniteType (e₁ ≫ f₁) := hp₁
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) X₀.affineCover]
  intro i
  let j := X₀.affineCover.f i
  let U₂ := j.opensRange
  let e₂ := e₁ ∣_ U₂
  let f₂ := U₂.ι ≫ f₁
  have he₂_flat : Flat e₂ := by dsimp [e₂]; infer_instance
  have he₂_lfp : LocallyOfFinitePresentation e₂ := by dsimp [e₂]; infer_instance
  have hs₂ : Surjective e₂ := IsZariskiLocalAtTarget.restrict hs₁ U₂
  have hAff₂ : IsAffine U₂.toScheme := isAffineOpen_opensRange j
  have hp₂ : LocallyOfFiniteType (e₂ ≫ f₂) := by
    have hcomp' : e₂ ≫ f₂ = (e₁ ⁻¹ᵁ U₂).ι ≫ e₁ ≫ f₁ := by
      calc e₂ ≫ f₂ = (e₁ ∣_ U₂ ≫ U₂.ι) ≫ f₁ := by simp [e₂, f₂, Category.assoc]
        _ = ((e₁ ⁻¹ᵁ U₂).ι ≫ e₁) ≫ f₁ := by rw [morphismRestrict_ι]
        _ = (e₁ ⁻¹ᵁ U₂).ι ≫ e₁ ≫ f₁ := by simp [Category.assoc]
    rw [hcomp']
    simpa [Category.assoc] using (IsZariskiLocalAtSource.comp hp₁ (e₁ ⁻¹ᵁ U₂).ι)
  have hP₂ : LocallyOfFiniteType f₂ := by
    haveI := hs₂
    exact affineTargetSource e₂ f₂
  have hrange : Set.range j = Set.range U₂.ι := by
    rw [Scheme.Opens.range_ι]
    rfl
  let k := IsOpenImmersion.isoOfRangeEq j U₂.ι hrange
  have hj : j = k.hom ≫ U₂.ι := by simp [k]
  change LocallyOfFiniteType (j ≫ f₁)
  rw [hj]
  haveI := hP₂
  simpa [f₂, Category.assoc] using IsZariskiLocalAtSource.comp hP₂ k.hom

end HodgeAtoms.Stack

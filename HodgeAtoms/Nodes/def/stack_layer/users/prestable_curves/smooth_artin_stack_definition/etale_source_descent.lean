module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Unramified.LocalStructure

/-! # Étaleness source descent for locally of finite type and locally of finite presentation

Helper lemmas for `HodgeAtoms.Stack.holdsViaSome_iff_holdsViaEvery`:
1. Given an étale surjective morphism `e : W ⟶ U` and `f : U ⟶ V`, near any point `u : U` there
   exist affine opens `V_T ⊆ V`, `u ∈ U₁ ⊆ f⁻¹ V_T`, and `W₁ ⊆ e⁻¹ U₁` such that
   `Γ(U, U₁) → Γ(W, W₁)` is faithfully flat and standard étale.
2. Faithfully flat étale source descent for `RingHom.FiniteType`.
3. Faithfully flat standard-étale source descent for `RingHom.FinitePresentation`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open scoped TensorProduct

universe u

namespace HodgeAtoms.Stack

/-- Near any point `u : U` for an étale surjective morphism `e : W ⟶ U` and any morphism
`f : U ⟶ V`, there exist affine opens `V_T ⊆ V`, `u ∈ U₁ ⊆ f ⁻¹ᵁ V_T`, and `W₁ ⊆ e ⁻¹ᵁ U₁`
such that the induced ring map `Γ(U, U₁) →+* Γ(W, W₁)` is faithfully flat and standard étale. -/
theorem etale_source_affine_chart {W U V : Scheme.{u}} (e : W ⟶ U) (f : U ⟶ V)
    [Etale e] [Surjective e] (u : U) :
    ∃ (V_T : V.affineOpens) (U₁ : U.affineOpens) (W₁ : W.affineOpens)
      (_ : u ∈ U₁.1) (_ : U₁.1 ≤ f ⁻¹ᵁ V_T.1) (hWU : W₁.1 ≤ e ⁻¹ᵁ U₁.1),
      (e.appLE U₁.1 W₁.1 hWU).hom.FaithfullyFlat ∧
      @Algebra.IsStandardEtale Γ(U, U₁.1) Γ(W, W₁.1) _ _ (e.appLE U₁.1 W₁.1 hWU).hom.toAlgebra := by
  obtain ⟨V_T, hV_T, hfu, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top (f u))
  obtain ⟨U₀, hU₀, hu₀, hU₀V⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp U.isBasis_affineOpens (U := f ⁻¹ᵁ V_T) hfu
  obtain ⟨w, hw_eq⟩ := e.surjective u
  obtain ⟨W₀, hW₀, hw₀, hW₀U₀⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens (U := e ⁻¹ᵁ U₀) (x := w)
      (by simpa [hw_eq] using hu₀)
  have het₀ : (e.appLE U₀ W₀ hW₀U₀).hom.Etale :=
    HasRingHomProperty.appLE @Etale e inferInstance ⟨U₀, hU₀⟩ ⟨W₀, hW₀⟩ hW₀U₀
  obtain ⟨t, ht_notMem, hstd_loc⟩ :
      let _ : Algebra Γ(U, U₀) Γ(W, W₀) := (e.appLE U₀ W₀ hW₀U₀).hom.toAlgebra
      ∃ t : Γ(W, W₀), t ∉ (hW₀.primeIdealOf ⟨w, hw₀⟩).asIdeal ∧
        Algebra.IsStandardEtale Γ(U, U₀) (Localization.Away t) := by
    let _ : Algebra Γ(U, U₀) Γ(W, W₀) := (e.appLE U₀ W₀ hW₀U₀).hom.toAlgebra
    have _ : Algebra.Etale Γ(U, U₀) Γ(W, W₀) := RingHom.etale_algebraMap.mp het₀
    have _ : Algebra.IsEtaleAt Γ(U, U₀) (hW₀.primeIdealOf ⟨w, hw₀⟩).asIdeal := inferInstance
    exact Algebra.IsEtaleAt.exists_isStandardEtale (R := Γ(U, U₀))
      (hW₀.primeIdealOf ⟨w, hw₀⟩).asIdeal
  let W₀' : W.Opens := W.basicOpen t
  have hW₀' : IsAffineOpen W₀' := hW₀.basicOpen t
  have hW₀'_le : W₀' ≤ W₀ := W.basicOpen_le t
  have hw₀' : w ∈ W₀' := (hW₀.mem_basicOpen_iff_notMem_primeIdealOf ⟨w, hw₀⟩ t).mpr ht_notMem
  have hW₀'U₀ : W₀' ≤ e ⁻¹ᵁ U₀ := hW₀'_le.trans hW₀U₀
  have hstd₀' :
      @Algebra.IsStandardEtale Γ(U, U₀) Γ(W, W₀') _ _ (e.appLE U₀ W₀' hW₀'U₀).hom.toAlgebra := by
    let _ : Algebra Γ(U, U₀) Γ(W, W₀) := (e.appLE U₀ W₀ hW₀U₀).hom.toAlgebra
    let _ : Algebra Γ(W, W₀) Γ(W, W₀') := (W.presheaf.map (homOfLE hW₀'_le).op).hom.toAlgebra
    let _ : Algebra Γ(U, U₀) Γ(W, W₀') := (e.appLE U₀ W₀' hW₀'U₀).hom.toAlgebra
    have _ : IsScalarTower Γ(U, U₀) Γ(W, W₀) Γ(W, W₀') := by
      refine IsScalarTower.of_algebraMap_eq' ?_
      have hcomp_hom : e.appLE U₀ W₀' hW₀'U₀ =
          e.appLE U₀ W₀ hW₀U₀ ≫ W.presheaf.map (homOfLE hW₀'_le).op := by
        rw [Scheme.Hom.appLE, Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp]
        rfl
      ext x
      exact congrArg (fun φ : Γ(U, U₀) ⟶ Γ(W, W₀') => φ.hom x) hcomp_hom
    have _ : IsLocalization.Away t Γ(W, W₀') := hW₀.isLocalization_basicOpen t
    let eqv : Localization.Away t ≃ₐ[Γ(U, U₀)] Γ(W, W₀') :=
      (IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) Γ(W, W₀')).restrictScalars Γ(U, U₀)
    exact Algebra.IsStandardEtale.of_equiv eqv
  have : Flat e := inferInstance
  have : Smooth e := inferInstance
  have : LocallyOfFinitePresentation e := instLocallyOfFinitePresentationOfSmooth e
  have : UniversallyOpen e := inferInstance
  let O : U.Opens := ⟨e '' (W₀' : Set W), e.isOpenMap _ W₀'.isOpen⟩
  have huO : u ∈ O := ⟨w, hw₀', hw_eq⟩
  have hu_pre : hU₀.primeIdealOf ⟨u, hu₀⟩ ∈ hU₀.fromSpec ⁻¹ᵁ (O ⊓ U₀) := by
    change hU₀.fromSpec (hU₀.primeIdealOf ⟨u, hu₀⟩) ∈ O ⊓ U₀
    rw [hU₀.fromSpec_primeIdealOf]
    exact ⟨huO, hu₀⟩
  obtain ⟨_, ⟨s, rfl⟩, hus, hs_le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens hu_pre
  let U₁ : U.Opens := U.basicOpen s
  have hU₁ : IsAffineOpen U₁ := hU₀.basicOpen s
  have hU₁_le : U₁ ≤ U₀ := U.basicOpen_le s
  have hu₁ : u ∈ U₁ := by
    have : hU₀.fromSpec (hU₀.primeIdealOf ⟨u, hu₀⟩) ∈ U₁ := by
      rw [← hU₀.fromSpec_preimage_basicOpen s] at hus
      exact hus
    rwa [hU₀.fromSpec_primeIdealOf] at this
  have hU₁O : U₁ ≤ O := by
    intro x hx
    have hx₀ : x ∈ U₀ := hU₁_le hx
    have hp : hU₀.primeIdealOf ⟨x, hx₀⟩ ∈ PrimeSpectrum.basicOpen s := by
      rw [← hU₀.fromSpec_preimage_basicOpen s]
      change hU₀.fromSpec (hU₀.primeIdealOf ⟨x, hx₀⟩) ∈ U₁
      rwa [hU₀.fromSpec_primeIdealOf]
    have hmem := hs_le hp
    change hU₀.fromSpec (hU₀.primeIdealOf ⟨x, hx₀⟩) ∈ O ⊓ U₀ at hmem
    rw [hU₀.fromSpec_primeIdealOf] at hmem
    exact hmem.1
  let s' : Γ(W, W₀') := e.appLE U₀ W₀' hW₀'U₀ s
  let W₁ : W.Opens := W.basicOpen s'
  have hW₁ : IsAffineOpen W₁ := hW₀'.basicOpen s'
  have hW₁_eq : W₁ = W₀' ⊓ e ⁻¹ᵁ U₁ := by
    change W.basicOpen (W.presheaf.map (homOfLE hW₀'U₀).op (e.app U₀ s)) = _
    rw [Scheme.basicOpen_res, ← e.preimage_basicOpen s]
  have hW₁_le : W₁ ≤ W₀' := W.basicOpen_le s'
  have hW₁U₁ : W₁ ≤ e ⁻¹ᵁ U₁ := by rw [hW₁_eq]; exact inf_le_right
  have hcomap_surj : Function.Surjective (PrimeSpectrum.comap (e.appLE U₁ W₁ hW₁U₁).hom) := by
    intro p
    let xU₁ : U₁ := hU₁.isoSpec.inv p
    have hxO : (xU₁ : U) ∈ O := hU₁O xU₁.2
    obtain ⟨y, hyW₀', hy_eq⟩ := hxO
    have hyW₁ : y ∈ W₁ := by
      rw [hW₁_eq]
      exact ⟨hyW₀', by change e y ∈ U₁; rw [hy_eq]; exact xU₁.2⟩
    refine ⟨hW₁.primeIdealOf ⟨y, hyW₁⟩, ?_⟩
    rw [IsAffineOpen.comap_primeIdealOf_appLE U₁ hU₁ W₁ hW₁ hW₁U₁ hyW₁]
    have hsub : (⟨e y, hW₁U₁ hyW₁⟩ : U₁) = xU₁ := Subtype.ext hy_eq
    rw [hsub, hU₁.primeIdealOf_eq_map_closedPoint, ← hU₁.isoSpec_hom_apply]
    change (hU₁.isoSpec.inv ≫ hU₁.isoSpec.hom) p = p
    rw [Iso.inv_hom_id]
    rfl
  have het₁ : (e.appLE U₁ W₁ hW₁U₁).hom.Etale :=
    HasRingHomProperty.appLE @Etale e inferInstance ⟨U₁, hU₁⟩ ⟨W₁, hW₁⟩ hW₁U₁
  have hflat₁ : (e.appLE U₁ W₁ hW₁U₁).hom.Flat := by
    let _ : Algebra Γ(U, U₁) Γ(W, W₁) := (e.appLE U₁ W₁ hW₁U₁).hom.toAlgebra
    have _ : Algebra.Etale Γ(U, U₁) Γ(W, W₁) := RingHom.etale_algebraMap.mp het₁
    have _ : Algebra.Smooth Γ(U, U₁) Γ(W, W₁) := inferInstance
    change (algebraMap Γ(U, U₁) Γ(W, W₁)).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hff₁ : (e.appLE U₁ W₁ hW₁U₁).hom.FaithfullyFlat :=
    RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hflat₁, hcomap_surj⟩
  have hstd₁ :
      @Algebra.IsStandardEtale Γ(U, U₁) Γ(W, W₁) _ _ (e.appLE U₁ W₁ hW₁U₁).hom.toAlgebra := by
    let _ : Algebra Γ(U, U₀) Γ(W, W₀') := (e.appLE U₀ W₀' hW₀'U₀).hom.toAlgebra
    let _ : Algebra Γ(U, U₀) Γ(U, U₁) := (U.presheaf.map (homOfLE hU₁_le).op).hom.toAlgebra
    let _ : Algebra Γ(W, W₀') Γ(W, W₁) := (W.presheaf.map (homOfLE hW₁_le).op).hom.toAlgebra
    let _ : Algebra Γ(U, U₁) Γ(W, W₁) := (e.appLE U₁ W₁ hW₁U₁).hom.toAlgebra
    let _ : Algebra Γ(U, U₀) Γ(W, W₁) :=
      ((e.appLE U₁ W₁ hW₁U₁).hom.comp (U.presheaf.map (homOfLE hU₁_le).op).hom).toAlgebra
    have _ : IsScalarTower Γ(U, U₀) Γ(U, U₁) Γ(W, W₁) :=
      IsScalarTower.of_algebraMap_eq' rfl
    have _ : IsScalarTower Γ(U, U₀) Γ(W, W₀') Γ(W, W₁) := by
      refine IsScalarTower.of_algebraMap_eq' ?_
      have hcomp_hom : U.presheaf.map (homOfLE hU₁_le).op ≫ e.appLE U₁ W₁ hW₁U₁ =
          e.appLE U₀ W₀' hW₀'U₀ ≫ W.presheaf.map (homOfLE hW₁_le).op := by
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      ext x
      exact congrArg (fun φ : Γ(U, U₀) ⟶ Γ(W, W₁) => φ.hom x) hcomp_hom
    have _ : IsLocalization.Away s Γ(U, U₁) := hU₀.isLocalization_basicOpen s
    have _ : IsLocalization.Away s' Γ(W, W₁) := hW₀'.isLocalization_basicOpen s'
    have _ : Algebra.IsStandardEtale Γ(U, U₀) Γ(W, W₀') := hstd₀'
    let fwd : Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀') →ₐ[Γ(U, U₁)] Γ(W, W₁) :=
      Algebra.TensorProduct.lift (Algebra.ofId _ _)
        (IsScalarTower.toAlgHom Γ(U, U₀) Γ(W, W₀') Γ(W, W₁)) (fun _ _ => Commute.all _ _)
    have hs'_unit : IsUnit ((Algebra.TensorProduct.includeRight (R := Γ(U, U₀))
        (A := Γ(U, U₁)) (B := Γ(W, W₀'))) s') := by
      have h1 : (Algebra.TensorProduct.includeRight (R := Γ(U, U₀))
          (A := Γ(U, U₁)) (B := Γ(W, W₀'))) s' =
          (algebraMap Γ(U, U₀) Γ(U, U₁) s) ⊗ₜ[Γ(U, U₀)] (1 : Γ(W, W₀')) := by
        change (1 : Γ(U, U₁)) ⊗ₜ[Γ(U, U₀)] (algebraMap Γ(U, U₀) Γ(W, W₀') s) = _
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def, mul_one]
      rw [h1]
      exact (IsLocalization.Away.algebraMap_isUnit s).map
        (Algebra.TensorProduct.includeLeftRingHom :
          Γ(U, U₁) →+* Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀'))
    let bwd₀ : Γ(W, W₁) →+* Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀') :=
      IsLocalization.Away.lift s' hs'_unit (g := Algebra.TensorProduct.includeRight.toRingHom)
    have hbwd₀_alg : ∀ b : Γ(W, W₀'),
        bwd₀ (algebraMap Γ(W, W₀') Γ(W, W₁) b) = (1 : Γ(U, U₁)) ⊗ₜ[Γ(U, U₀)] b := fun b =>
      IsLocalization.Away.lift_eq s' hs'_unit b
    have hbwd₀_base : ∀ r : Γ(U, U₀),
        bwd₀ (algebraMap Γ(U, U₀) Γ(W, W₁) r) =
          algebraMap Γ(U, U₁) (Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀')) (algebraMap Γ(U, U₀) Γ(U, U₁) r) := by
      intro r
      rw [IsScalarTower.algebraMap_apply Γ(U, U₀) Γ(W, W₀') Γ(W, W₁), hbwd₀_alg]
      change (1 : Γ(U, U₁)) ⊗ₜ[Γ(U, U₀)] (algebraMap Γ(U, U₀) Γ(W, W₀') r) =
        (algebraMap Γ(U, U₀) Γ(U, U₁) r) ⊗ₜ[Γ(U, U₀)] (1 : Γ(W, W₀'))
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
    let bwd : Γ(W, W₁) →ₐ[Γ(U, U₁)] Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀') :=
      { toRingHom := bwd₀
        commutes' := fun a => by
          change bwd₀ (algebraMap Γ(U, U₁) Γ(W, W₁) a) =
            algebraMap Γ(U, U₁) (Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀')) a
          obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers s) a
          have hsn : IsUnit (algebraMap Γ(U, U₀) Γ(U, U₁) s ^ n) :=
            (IsLocalization.Away.algebraMap_isUnit s).pow n
          apply (hsn.map (algebraMap Γ(U, U₁) (Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀')))).mul_right_cancel
          have hsn_bwd :
              algebraMap Γ(U, U₁) (Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀')) (algebraMap Γ(U, U₀) Γ(U, U₁) s ^ n) =
              bwd₀ (algebraMap Γ(U, U₁) Γ(W, W₁) (algebraMap Γ(U, U₀) Γ(U, U₁) s ^ n)) := by
            rw [map_pow, map_pow, map_pow,
              ← IsScalarTower.algebraMap_apply Γ(U, U₀) Γ(U, U₁) Γ(W, W₁), hbwd₀_base]
          conv_lhs => rw [hsn_bwd]
          rw [← map_mul, ← map_mul, ← map_mul]
          have h2 : a * algebraMap Γ(U, U₀) Γ(U, U₁) s ^ n = algebraMap Γ(U, U₀) Γ(U, U₁) r := by
            simpa [mul_comm] using ha
          rw [h2, ← IsScalarTower.algebraMap_apply Γ(U, U₀) Γ(U, U₁) Γ(W, W₁), hbwd₀_base] }
    let eqv : Γ(U, U₁) ⊗[Γ(U, U₀)] Γ(W, W₀') ≃ₐ[Γ(U, U₁)] Γ(W, W₁) :=
      AlgEquiv.ofAlgHom fwd bwd
        (by
          apply AlgHom.toRingHom_injective
          apply IsLocalization.ringHom_ext (Submonoid.powers s')
          ext b
          change fwd (bwd₀ (algebraMap Γ(W, W₀') Γ(W, W₁) b)) = algebraMap Γ(W, W₀') Γ(W, W₁) b
          rw [hbwd₀_alg]
          simp [fwd])
        (by
          apply Algebra.TensorProduct.ext'
          intro a b
          change bwd (fwd (a ⊗ₜ[Γ(U, U₀)] b)) = a ⊗ₜ[Γ(U, U₀)] b
          simp only [fwd, Algebra.TensorProduct.lift_tmul,
            Algebra.ofId_apply, IsScalarTower.coe_toAlgHom', map_mul, AlgHom.commutes]
          change algebraMap Γ(U, U₁) _ a * bwd₀ (algebraMap Γ(W, W₀') Γ(W, W₁) b) = _
          rw [hbwd₀_alg]
          simp [Algebra.TensorProduct.algebraMap_apply])
    exact Algebra.IsStandardEtale.of_equiv eqv
  exact ⟨⟨V_T, hV_T⟩, ⟨U₁, hU₁⟩, ⟨W₁, hW₁⟩, hu₁, hU₁_le.trans hU₀V, hW₁U₁, hff₁, hstd₁⟩

/-- For an étale algebra `B` over `A`, the induced map `PrimeSpectrum B → PrimeSpectrum A` has
open range. -/
theorem isOpen_range_comap_of_etale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] :
    IsOpen (Set.range (PrimeSpectrum.comap (algebraMap A B))) := by
  let ψ : CommRingCat.of A ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap A B)
  have _ : Etale (Spec.map ψ) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have _ : Smooth (Spec.map ψ) := inferInstance
  have _ : Flat (Spec.map ψ) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have _ : LocallyOfFinitePresentation (Spec.map ψ) :=
    instLocallyOfFinitePresentationOfSmooth (Spec.map ψ)
  have _ : UniversallyOpen (Spec.map ψ) := UniversallyOpen.of_flat (Spec.map ψ)
  have hfn : ⇑(Spec.map ψ) = PrimeSpectrum.comap (algebraMap A B) := rfl
  have hopen := (Spec.map ψ).isOpenMap Set.univ isOpen_univ
  rw [Set.image_univ, hfn] at hopen
  exact hopen

/-- If the image of `Spec B → Spec A` is contained in the image of `Spec C → Spec A`, then
`Spec (B ⊗[A] C) → Spec B` is surjective. -/
theorem surjective_comap_baseChange_of_range {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]
    (hmem : ∀ p : PrimeSpectrum B,
      p.comap (algebraMap A B) ∈ Set.range (PrimeSpectrum.comap (algebraMap A C))) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap B (B ⊗[A] C))) := by
  intro p
  obtain ⟨q, hq⟩ := hmem p
  obtain ⟨z, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (g := Spec.map (CommRingCat.ofHom (algebraMap A C))) p q hq.symm
  refine ⟨(pullbackSpecIso A B C).hom z, ?_⟩
  change (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] C))))
    ((pullbackSpecIso A B C).hom z) = p
  rw [← Scheme.Hom.comp_apply, pullbackSpecIso_hom_fst']
  exact hz₁

/-- If `B` is a faithfully flat `A`-algebra for a subalgebra `A ≤ S` and the canonical map
`B → S ⊗[A] B` (`b ↦ 1 ⊗ b`) is surjective, then `A = ⊤`. -/
theorem subalgebra_eq_top_of_faithfullyFlat_includeRight_surjective
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {A : Subalgebra R S} {B : Type u} [Ring B] [Algebra A B] [Module.FaithfullyFlat A B]
    (hsurj : Function.Surjective (Algebra.TensorProduct.includeRight (R := A) (A := S) (B := B))) :
    A = ⊤ := by
  let incl : A →ₗ[A] S := Algebra.linearMap A S
  have hlTensor_surj : Function.Surjective (TensorProduct.AlgebraTensorModule.lTensor B B incl) := by
    intro x
    let comm : B ⊗[A] S ≃ₗ[A] S ⊗[A] B := TensorProduct.comm A B S
    obtain ⟨b, hb⟩ := hsurj (comm x)
    refine ⟨b ⊗ₜ[A] (1 : A), ?_⟩
    apply comm.injective
    have hl : TensorProduct.AlgebraTensorModule.lTensor B B incl (b ⊗ₜ[A] (1 : A)) =
        b ⊗ₜ[A] (1 : S) := by
      simp [incl]
    rw [hl]
    exact hb
  have hincl_surj : Function.Surjective incl :=
    (Module.FaithfullyFlat.lTensor_surjective_iff_surjective A B incl).mp hlTensor_surj
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha⟩ := hincl_surj x
  exact ha ▸ a.2

/-- If `A₁ ≤ S` is a finitely generated `R`-subalgebra and `B₁` is an étale `A₁`-algebra such
that `S' ≃ₐ[S] S ⊗[A₁] B₁` with `S → S'` faithfully flat and `B₁ → S'` surjective, then `S` is
of finite type over `R`. -/
theorem finiteType_of_etale_surjective_model
    {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S']
    [Module.FaithfullyFlat S S']
    (A₁ : Subalgebra R S) (hA₁_fg : A₁.FG)
    (B₁ : Type u) [CommRing B₁] [Algebra A₁ B₁] [Algebra.Etale A₁ B₁]
    (e₁ : S' ≃ₐ[S] S ⊗[A₁] B₁)
    (hφ₁_surj : Function.Surjective
      ((e₁.symm.toAlgHom.restrictScalars A₁).comp Algebra.TensorProduct.includeRight)) :
    Algebra.FiniteType R S := by
  let φ₁ : B₁ →ₐ[A₁] S' :=
    (e₁.symm.toAlgHom.restrictScalars A₁).comp Algebra.TensorProduct.includeRight
  have hU₁_open : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap A₁ B₁))) :=
    isOpen_range_comap_of_etale (A := A₁) (B := B₁)
  obtain ⟨I₁, hI₁⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hU₁_open.isClosed_compl
  have hI₁_top : I₁.map (algebraMap A₁ S) = ⊤ := by
    by_contra hne
    obtain ⟨M, hMmax, hI₁M⟩ := Ideal.exists_le_maximal _ hne
    have _ : M.IsPrime := hMmax.isPrime
    obtain ⟨Q, hQ⟩ :=
      PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := S') ⟨M, inferInstance⟩
    have hmem_zero : (⟨M, inferInstance⟩ : PrimeSpectrum S).comap (algebraMap A₁ S) ∈
        PrimeSpectrum.zeroLocus (I₁ : Set A₁) := fun a ha => hI₁M (Ideal.mem_map_of_mem _ ha)
    have hmem_range : (⟨M, inferInstance⟩ : PrimeSpectrum S).comap (algebraMap A₁ S) ∈
        Set.range (PrimeSpectrum.comap (algebraMap A₁ B₁)) := by
      refine ⟨Q.comap φ₁.toRingHom, ?_⟩
      ext a
      have hcomp_eq : (φ₁.toRingHom.comp (algebraMap A₁ B₁)) a = algebraMap A₁ S' a := by
        simp
      have hQ' : Q.comap (algebraMap A₁ S') =
          (⟨M, inferInstance⟩ : PrimeSpectrum S).comap (algebraMap A₁ S) := by
        rw [← hQ]
        ext b
        simp [IsScalarTower.algebraMap_apply A₁ S S']
      simpa [PrimeSpectrum.comap, hcomp_eq] using
        congr_arg (fun P : PrimeSpectrum A₁ => a ∈ P.asIdeal) hQ'
    have hcompl : (⟨M, inferInstance⟩ : PrimeSpectrum S).comap (algebraMap A₁ S) ∈
        (Set.range (PrimeSpectrum.comap (algebraMap A₁ B₁)))ᶜ := by
      rw [hI₁]
      exact hmem_zero
    exact hcompl hmem_range
  have h1_mem : (1 : S) ∈ Ideal.span (algebraMap A₁ S '' (I₁ : Set A₁)) := by
    have h1 : (1 : S) ∈ I₁.map (algebraMap A₁ S) := by rw [hI₁_top]; exact Submodule.mem_top
    exact h1
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination S _ 1).mp h1_mem
  let T₂ : Set S := Set.range (fun a : c.support => c a.1)
  have hT₂_fin : T₂.Finite := Set.finite_range _
  let A₂ : Subalgebra R S := A₁ ⊔ Algebra.adjoin R T₂
  have hA₂_fg : A₂.FG := Subalgebra.FG.sup hA₁_fg (Subalgebra.fg_def.mpr ⟨T₂, hT₂_fin, rfl⟩)
  let _ : Algebra A₁ A₂ := (Subalgebra.inclusion (le_sup_left : A₁ ≤ A₂)).toAlgebra
  have _ : IsScalarTower A₁ A₂ S := IsScalarTower.of_algebraMap_eq' rfl
  have hI₁_A₂_top : I₁.map (algebraMap A₁ A₂) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have ha_mem : ∀ a : c.support, a.1.1 ∈ A₂ := fun a => by
      obtain ⟨r, -, hr⟩ := a.1.2
      rw [← hr]
      exact (le_sup_left : A₁ ≤ A₂) r.2
    have h1_eq : (1 : A₂) = ∑ a ∈ c.support.attach,
        (⟨c a.1, (le_sup_right : Algebra.adjoin R T₂ ≤ A₂)
          (Algebra.subset_adjoin ⟨⟨a.1, a.2⟩, rfl⟩)⟩ : A₂) *
          (⟨a.1.1, ha_mem a⟩ : A₂) := by
      apply Subtype.ext
      have hsum : (∑ a ∈ c.support, c a * a.1) = 1 := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul] using hc
      rw [← Finset.sum_attach (s := c.support) (f := fun a => c a * a.1)] at hsum
      simpa using hsum.symm
    rw [h1_eq]
    refine Ideal.sum_mem _ fun a _ => ?_
    obtain ⟨r, hrI, hra⟩ := a.1.2
    have hEq : (⟨a.1.1, ha_mem a⟩ : A₂) = algebraMap A₁ A₂ r := Subtype.ext hra.symm
    rw [hEq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hrI)
  let B₂ := A₂ ⊗[A₁] B₁
  have _ : Algebra.Etale A₂ B₂ := Algebra.Etale.baseChange A₁ B₁ A₂
  have _ : Module.Flat A₂ B₂ := inferInstance
  have hB₂_comap_surj : Function.Surjective (PrimeSpectrum.comap (algebraMap A₂ B₂)) := by
    refine surjective_comap_baseChange_of_range (A := A₁) (B := A₂) (C := B₁) fun p => ?_
    have hp_notZero : p.comap (algebraMap A₁ A₂) ∉ PrimeSpectrum.zeroLocus (I₁ : Set A₁) := by
      intro hmem
      have hle : I₁.map (algebraMap A₁ A₂) ≤ p.asIdeal := Ideal.map_le_iff_le_comap.mpr hmem
      rw [hI₁_A₂_top] at hle
      exact p.isPrime.ne_top (top_le_iff.mp hle)
    by_contra hnot
    exact hp_notZero (hI₁ ▸ hnot)
  have _ : Module.FaithfullyFlat A₂ B₂ := Module.FaithfullyFlat.of_comap_surjective hB₂_comap_surj
  let e₂ : S' ≃ₐ[S] S ⊗[A₂] B₂ :=
    e₁.trans (Algebra.TensorProduct.cancelBaseChange A₁ A₂ S S B₁).symm
  have hinc_surj : Function.Surjective (Algebra.TensorProduct.includeRight (R := A₂) (A := S) (B := B₂)) := by
    intro x
    obtain ⟨b₁, hb₁⟩ := hφ₁_surj (e₂.symm x)
    refine ⟨(1 : A₂) ⊗ₜ[A₁] b₁, ?_⟩
    apply e₂.symm.injective
    rw [← hb₁]
    change e₂.symm ((1 : S) ⊗ₜ[A₂] ((1 : A₂) ⊗ₜ[A₁] b₁)) = e₁.symm ((1 : S) ⊗ₜ[A₁] b₁)
    apply e₁.injective
    simp only [e₂, AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.symm_symm]
    rw [Algebra.TensorProduct.cancelBaseChange_tmul]
    simp [Algebra.smul_def]
  have hA₂_top : A₂ = ⊤ :=
    subalgebra_eq_top_of_faithfullyFlat_includeRight_surjective (B := B₂) hinc_surj
  exact ⟨hA₂_top ▸ hA₂_fg⟩

/-- Faithfully flat étale source descent for ring homomorphisms of finite type:
if `g : S →+* S'` is faithfully flat and étale and `g.comp f : R →+* S'` is of finite type,
then `f : R →+* S` is of finite type. -/
theorem ringHom_finiteType_of_etale_faithfullyFlat
    {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
    (f : R →+* S) (g : S →+* S')
    (hff : g.FaithfullyFlat) (hget : g.Etale) (hcomp : (g.comp f).FiniteType) :
    f.FiniteType := by
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra S S' := g.toAlgebra
  let _ : Algebra R S' := (g.comp f).toAlgebra
  have _ : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.Etale S S' := RingHom.etale_algebraMap.mp hget
  have _ : Module.FaithfullyFlat S S' := RingHom.faithfullyFlat_algebraMap_iff.mp hff
  have _ : Algebra.FiniteType R S' := RingHom.finiteType_algebraMap.mp hcomp
  change (algebraMap R S).FiniteType
  rw [RingHom.finiteType_algebraMap]
  obtain ⟨A₀, B₀, _, _, hA₀_fg, hB₀_et, ⟨e₀⟩⟩ := Algebra.Etale.exists_subalgebra_fg R S S'
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := R) (A := S')
  have hex : ∀ x : G, ∃ (k : ℕ) (s : Fin k → S) (b : Fin k → B₀),
      e₀ x.1 = ∑ i, s i ⊗ₜ[A₀] b i := fun x => TensorProduct.exists_sum_tmul_eq (e₀ x.1)
  choose k s b hsb using hex
  let T₁ : Set S := ⋃ x : G, Set.range (s x)
  have hT₁_fin : T₁.Finite := Set.finite_iUnion fun x => Set.finite_range (s x)
  let A₁ : Subalgebra R S := A₀ ⊔ Algebra.adjoin R T₁
  have hA₁_fg : A₁.FG := Subalgebra.FG.sup hA₀_fg (Subalgebra.fg_def.mpr ⟨T₁, hT₁_fin, rfl⟩)
  let _ : Algebra A₀ A₁ := (Subalgebra.inclusion (le_sup_left : A₀ ≤ A₁)).toAlgebra
  have _ : IsScalarTower A₀ A₁ S := IsScalarTower.of_algebraMap_eq' rfl
  let B₁ := A₁ ⊗[A₀] B₀
  have _ : Algebra.Etale A₁ B₁ := Algebra.Etale.baseChange A₀ B₀ A₁
  have hc₁ : ∀ (a' : A₁) (b : B₀),
      (Algebra.TensorProduct.cancelBaseChange A₀ A₁ S S B₀)
          ((1 : S) ⊗ₜ[A₁] (a' ⊗ₜ[A₀] b)) = algebraMap A₁ S a' ⊗ₜ[A₀] b := by
    intro a' b
    rw [Algebra.TensorProduct.cancelBaseChange_tmul]
    simp [Algebra.smul_def]
  let e₁ : S' ≃ₐ[S] S ⊗[A₁] B₁ :=
    e₀.trans (Algebra.TensorProduct.cancelBaseChange A₀ A₁ S S B₀).symm
  let φ₁ : B₁ →ₐ[A₁] S' :=
    (e₁.symm.toAlgHom.restrictScalars A₁).comp Algebra.TensorProduct.includeRight
  have hφ₁_surj : Function.Surjective φ₁ := by
    have htop : (φ₁.restrictScalars R).range = ⊤ := by
      rw [eq_top_iff, ← hG, Algebra.adjoin_le_iff]
      intro x hx
      let gx : G := ⟨x, hx⟩
      let y : B₁ := ∑ i : Fin (k gx),
        (⟨s gx i, (le_sup_right : Algebra.adjoin R T₁ ≤ A₁)
          (Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨gx, i, rfl⟩))⟩ : A₁)
          ⊗ₜ[A₀] b gx i
      refine ⟨y, ?_⟩
      apply e₀.injective
      change e₀ (e₁.symm ((1 : S) ⊗ₜ[A₁] y)) = e₀ x
      have hc₁_eq : e₀ (e₁.symm ((1 : S) ⊗ₜ[A₁] y)) =
          (Algebra.TensorProduct.cancelBaseChange A₀ A₁ S S B₀) ((1 : S) ⊗ₜ[A₁] y) := by
        simp [e₁]
      rw [hc₁_eq, hsb gx]
      simp only [y, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => hc₁ _ _
    intro z
    exact (htop.symm ▸ trivial : z ∈ (φ₁.restrictScalars R).range)
  exact finiteType_of_etale_surjective_model A₁ hA₁_fg B₁ e₁ hφ₁_surj

/-- Faithfully flat standard-étale source descent for ring homomorphisms of finite presentation:
if `g : S →+* S'` is faithfully flat and standard étale and `g.comp f : R →+* S'` is of finite
presentation, then `f : R →+* S` is of finite presentation. -/
theorem ringHom_finitePresentation_of_isStandardEtale_faithfullyFlat
    {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
    (f : R →+* S) (g : S →+* S')
    (hff : g.FaithfullyFlat)
    (hstd : @Algebra.IsStandardEtale S S' _ _ g.toAlgebra)
    (hcomp : (g.comp f).FinitePresentation) :
    f.FinitePresentation := by
  classical
  let _ : Algebra R S := f.toAlgebra
  let _ : Algebra S S' := g.toAlgebra
  let _ : Algebra R S' := (g.comp f).toAlgebra
  have _ : IsScalarTower R S S' := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.IsStandardEtale S S' := hstd
  have _ : Algebra.Etale S S' := inferInstance
  have _ : Module.FaithfullyFlat S S' := RingHom.faithfullyFlat_algebraMap_iff.mp hff
  have _ : Algebra.FinitePresentation R S' := RingHom.finitePresentation_algebraMap.mp hcomp
  have _ : Algebra.FiniteType R S' := inferInstance
  have hft : f.FiniteType :=
    ringHom_finiteType_of_etale_faithfullyFlat f g hff (RingHom.etale_algebraMap.mpr inferInstance)
      (RingHom.finiteType_algebraMap.mpr inferInstance)
  have _ : Algebra.FiniteType R S := RingHom.finiteType_algebraMap.mp hft
  change (algebraMap R S).FinitePresentation
  rw [RingHom.finitePresentation_algebraMap]
  -- Present `S` as a quotient of `P := MvPolynomial (Fin n) R` by `K`.
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType R S›
  let P := MvPolynomial (Fin n) R
  let K : Ideal P := RingHom.ker π.toRingHom
  refine Algebra.FinitePresentation.of_surjective hπ ?_
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · refine ⟨∅, ?_⟩
    ext x
    simp [Subsingleton.elim x 0]
  -- Extract a `StandardEtalePresentation` of `S'` over `S`.
  obtain ⟨E⟩ := hstd.nonempty_standardEtalePresentation
  let _ : Algebra R E.P.Ring := ((algebraMap S E.P.Ring).comp (algebraMap R S)).toAlgebra
  have _ : IsScalarTower R S E.P.Ring := IsScalarTower.of_algebraMap_eq' rfl
  have _ : Algebra.FinitePresentation R E.P.Ring :=
    Algebra.FinitePresentation.equiv (E.equivRing.restrictScalars R)
  obtain ⟨p₁, p₂, d, hcond⟩ := E.P.cond
  -- Lift `E.P.f` (keeping it monic), `E.P.g`, `p₁`, `p₂` from `S[X]` to `P[X]`.
  obtain ⟨liftElem, hliftElem⟩ := Classical.axiomOfChoice hπ
  let F : Polynomial P :=
    (∑ i ∈ Finset.range E.P.f.natDegree, Polynomial.monomial i (liftElem (E.P.f.coeff i))) +
      Polynomial.X ^ E.P.f.natDegree
  have hF_monic : F.Monic := by
    refine Polynomial.Monic.add_of_right (Polynomial.monic_X_pow E.P.f.natDegree) ?_
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Polynomial.degree_X_pow]
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    refine lt_of_le_of_lt (Polynomial.degree_monomial_le i _) ?_
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)
  have hF_map : F.map π.toRingHom = E.P.f := by
    ext i
    rw [Polynomial.coeff_map]
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_X_pow, map_add]
    have hsum_coeff :
        (∑ j ∈ Finset.range E.P.f.natDegree,
          Polynomial.monomial j (liftElem (E.P.f.coeff j))).coeff i =
        ∑ j ∈ Finset.range E.P.f.natDegree, if j = i then liftElem (E.P.f.coeff j) else 0 := by
      change (Polynomial.lcoeff P i) (∑ j ∈ Finset.range E.P.f.natDegree,
          Polynomial.monomial j (liftElem (E.P.f.coeff j))) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => by
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [hsum_coeff, map_sum]
    by_cases hi : i < E.P.f.natDegree
    · have hne : i ≠ E.P.f.natDegree := ne_of_lt hi
      rw [ite_eq_right (fun h => absurd h hne), map_zero, add_zero]
      rw [Finset.sum_eq_single i]
      · simp [hliftElem]
      · intro j _ hji; simp [hji]
      · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    · rw [Finset.sum_eq_zero (fun j hj => by
        have hji : j ≠ i := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) (not_lt.mp hi))
        simp [hji]), zero_add]
      by_cases heq : i = E.P.f.natDegree
      · subst heq; simp [E.P.monic_f.leadingCoeff]
      · rw [ite_eq_right (fun h => absurd h heq), map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heq))).symm
  obtain ⟨G, hG_map⟩ := Polynomial.map_surjective π.toRingHom hπ E.P.g
  obtain ⟨Q₁, hQ₁_map⟩ := Polynomial.map_surjective π.toRingHom hπ p₁
  obtain ⟨Q₂, hQ₂_map⟩ := Polynomial.map_surjective π.toRingHom hπ p₂
  -- Surjection `Φ : P[X][Y] →ₐ[R] E.P.Ring` with finitely generated kernel `J`.
  let π₁ : Polynomial P →+* Polynomial S := Polynomial.mapRingHom π.toRingHom
  have hπ₁_surj : Function.Surjective π₁ := Polynomial.map_surjective π.toRingHom hπ
  let π₂ : Polynomial (Polynomial P) →+* Polynomial (Polynomial S) := Polynomial.mapRingHom π₁
  have hπ₂_surj : Function.Surjective π₂ := Polynomial.map_surjective π₁ hπ₁_surj
  let Φ : Polynomial (Polynomial P) →ₐ[R] E.P.Ring :=
    { toRingHom := (Ideal.Quotient.mk _).comp π₂
      commutes' := fun r => by
        change Ideal.Quotient.mk _ ((Polynomial.C (Polynomial.C (algebraMap R P r))).map π₁) =
          algebraMap S E.P.Ring (algebraMap R S r)
        simp only [Polynomial.map_C, π₁, Polynomial.coe_mapRingHom, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, AlgHom.commutes]
        rfl }
  have hΦ_surj : Function.Surjective Φ := Ideal.Quotient.mk_surjective.comp hπ₂_surj
  let J : Ideal (Polynomial (Polynomial P)) := RingHom.ker Φ.toRingHom
  -- Identify `P[X][Y]` with `MvPolynomial (Fin (2 + n)) R` to deduce `J.FG`.
  have hJ_fg : J.FG := by
    let eBiv : Polynomial (Polynomial P) ≃ₐ[P] MvPolynomial (Fin 2) P :=
      Polynomial.Bivariate.equivMvPolynomial P
    let eSum : MvPolynomial (Fin 2) (MvPolynomial (Fin n) R) ≃ₐ[R]
        MvPolynomial (Fin 2 ⊕ Fin n) R :=
      (MvPolynomial.sumAlgEquiv R (Fin 2) (Fin n)).symm
    let eFin : MvPolynomial (Fin 2 ⊕ Fin n) R ≃ₐ[R] MvPolynomial (Fin (2 + n)) R :=
      MvPolynomial.renameEquiv R finSumFinEquiv
    let eAll : Polynomial (Polynomial P) ≃ₐ[R] MvPolynomial (Fin (2 + n)) R :=
      ((eBiv.restrictScalars R).trans eSum).trans eFin
    have hker_fg : (RingHom.ker (Φ.comp eAll.symm.toAlgHom).toRingHom).FG :=
      Algebra.FinitePresentation.ker_fg_of_mvPolynomial (Φ.comp eAll.symm.toAlgHom)
        (hΦ_surj.comp eAll.symm.surjective)
    have hJ_eq : J = (RingHom.ker (Φ.comp eAll.symm.toAlgHom).toRingHom).map eAll.symm.toRingHom := by
      ext u
      simp only [J, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      constructor
      · intro hu
        have hu' : eAll u ∈ RingHom.ker (Φ.comp eAll.symm.toAlgHom).toRingHom := by
          simp [hu]
        have hmem := Ideal.mem_map_of_mem eAll.symm.toRingHom hu'
        simpa using hmem
      · intro hu
        rw [Ideal.mem_map_iff_of_surjective eAll.symm.toRingHom eAll.symm.surjective] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        simpa using hv
    rw [hJ_eq]
    exact hker_fg.map _
  -- Compute `J = K.map liftBase ⊔ Ideal.span {C F, X * C G - 1}`.
  let liftBase : P →+* Polynomial (Polynomial P) := Polynomial.C.comp Polynomial.C
  let Irel : Ideal (Polynomial (Polynomial P)) :=
    Ideal.span {Polynomial.C F, Polynomial.X * Polynomial.C G - 1}
  have hJ_eq_sup : J = K.map liftBase ⊔ Irel := by
    apply le_antisymm
    · intro u hu
      have hu' : π₂ u ∈ Ideal.span {Polynomial.C E.P.f, Polynomial.X * Polynomial.C E.P.g - 1} :=
        Ideal.Quotient.eq_zero_iff_mem.mp hu
      rw [Ideal.mem_span_pair] at hu'
      obtain ⟨a, b, hab⟩ := hu'
      obtain ⟨A, rfl⟩ := hπ₂_surj a
      obtain ⟨B, rfl⟩ := hπ₂_surj b
      let v : Polynomial (Polynomial P) :=
        A * Polynomial.C F + B * (Polynomial.X * Polynomial.C G - 1)
      have hv_mem : v ∈ Irel := by
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      have hw_ker : π₂ (u - v) = 0 := by
        have hv_map : π₂ v = π₂ A * Polynomial.C E.P.f +
            π₂ B * (Polynomial.X * Polynomial.C E.P.g - 1) := by
          have hF' : F.map (π : P →+* S) = E.P.f := hF_map
          have hG' : G.map (π : P →+* S) = E.P.g := hG_map
          simp [v, π₂, π₁, Polynomial.coe_mapRingHom, Polynomial.map_C, hF', hG']
        rw [map_sub, hv_map, hab, sub_self]
      have hw_mem : u - v ∈ K.map liftBase := by
        have hcoeff_mem : ∀ (i j : ℕ), ((u - v).coeff i).coeff j ∈ K := fun i j => by
          change π (((u - v).coeff i).coeff j) = 0
          have h1 : (π₂ (u - v)).coeff i = 0 := by rw [hw_ker]; simp
          have h2 : ((π₂ (u - v)).coeff i).coeff j = 0 := by rw [h1]; simp
          simpa [π₂, π₁, Polynomial.coe_mapRingHom, Polynomial.coeff_map] using h2
        have hdecomp : u - v = ∑ i ∈ (u - v).support,
            Polynomial.X ^ i * (∑ j ∈ ((u - v).coeff i).support,
              Polynomial.C (Polynomial.X ^ j) * liftBase (((u - v).coeff i).coeff j)) := by
          conv_lhs => rw [(u - v).as_sum_support_C_mul_X_pow]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (Polynomial.C ((u - v).coeff i)) (Polynomial.X ^ i)]
          congr 1
          conv_lhs => rw [((u - v).coeff i).as_sum_support_C_mul_X_pow]
          simp [liftBase, Polynomial.C_mul, map_sum, mul_comm]
        rw [hdecomp]
        refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ => ?_)
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hcoeff_mem i j))
      have hu_eq : u = (u - v) + v := by ring
      rw [hu_eq]
      exact Submodule.add_mem_sup hw_mem hv_mem
    · refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro k hk
        change Ideal.Quotient.mk _ (π₂ (Polynomial.C (Polynomial.C k))) = 0
        have hk0 : π k = 0 := hk
        simp [π₂, π₁, Polynomial.coe_mapRingHom, Polynomial.map_C, hk0]
      · rw [Ideal.span_le]
        rintro x (rfl | rfl)
        · change Ideal.Quotient.mk _ (π₂ (Polynomial.C F)) = 0
          simp only [π₂, π₁, Polynomial.coe_mapRingHom, Polynomial.map_C, hF_map]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
        · change Ideal.Quotient.mk _ (π₂ (Polynomial.X * Polynomial.C G - 1)) = 0
          simp only [π₂, π₁, map_sub, map_mul, map_one, Polynomial.coe_mapRingHom,
            Polynomial.map_X, Polynomial.map_C, hG_map]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  -- Pick a finitely generated subideal `K₂ ≤ K` generating `J` together with `Irel` and
  -- containing all coefficients of `Δ := derivative F * Q₁ + F * Q₂ - G ^ d`.
  obtain ⟨SJ, hSJ⟩ := hJ_fg
  have hgen_split : ∀ u : SJ, ∃ (c : (liftBase '' (K : Set P)) →₀ Polynomial (Polynomial P)),
      Finsupp.linearCombination (Polynomial (Polynomial P)) Subtype.val c ∈ K.map liftBase ∧
      u.1 - Finsupp.linearCombination (Polynomial (Polynomial P)) Subtype.val c ∈ Irel := by
    intro u
    have hu : u.1 ∈ K.map liftBase ⊔ Irel := hJ_eq_sup ▸ hSJ ▸ Ideal.subset_span u.2
    obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination _ _ w).mp hw
    refine ⟨c, hc ▸ hw, ?_⟩
    rw [hc, ← hwv]
    have hsub : w + v - w = v := by ring
    rwa [hsub]
  choose cJ hcJ_mem hcJ_rel using hgen_split
  let K₁ : Ideal P :=
    ⨆ u : SJ, ⨆ x : (cJ u).support, Ideal.span {Classical.choose x.1.2}
  have hK₁_fg : K₁.FG := by
    refine Submodule.fg_iSup _ fun u => Submodule.fg_iSup _ fun x => ?_
    exact Submodule.fg_span (Set.finite_singleton _)
  have hK₁_le : K₁ ≤ K := by
    refine iSup_le fun u => iSup_le fun x => ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (Classical.choose_spec x.1.2).1
  have hJ_le_K₁ : J ≤ K₁.map liftBase ⊔ Irel := by
    rw [← hSJ, Ideal.span_le]
    intro u hu
    let u' : SJ := ⟨u, hu⟩
    have hw_in : Finsupp.linearCombination (Polynomial (Polynomial P)) Subtype.val (cJ u') ∈
        K₁.map liftBase := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
      have hx_eq : x.1 = liftBase (Classical.choose x.2) := (Classical.choose_spec x.2).2.symm
      rw [hx_eq]
      refine Ideal.mem_map_of_mem liftBase ?_
      have hle : Ideal.span {Classical.choose x.2} ≤ K₁ :=
        le_iSup_of_le u' (le_iSup_of_le (⟨x, hx⟩ : (cJ u').support) le_rfl)
      exact hle (Ideal.subset_span rfl)
    have hu_eq : u = Finsupp.linearCombination (Polynomial (Polynomial P)) Subtype.val (cJ u') +
        (u - Finsupp.linearCombination (Polynomial (Polynomial P)) Subtype.val (cJ u')) := by ring
    rw [hu_eq]
    exact Submodule.add_mem_sup hw_in (hcJ_rel u')
  let Δ : Polynomial P := Polynomial.derivative F * Q₁ + F * Q₂ - G ^ d
  have hΔ_coeffs : ∀ i : ℕ, Δ.coeff i ∈ K := fun i => by
    change π (Δ.coeff i) = 0
    have hΔ_map : Δ.map π.toRingHom = 0 := by
      simp only [Δ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        ← Polynomial.derivative_map, hF_map, hG_map, hQ₁_map, hQ₂_map, hcond, sub_self]
    have := congrArg (fun q : Polynomial S => q.coeff i) hΔ_map
    simpa [Polynomial.coeff_map] using this
  let KΔ : Ideal P := Ideal.span (Δ.support.image Δ.coeff : Set P)
  have hKΔ_fg : KΔ.FG := Submodule.fg_span (Finset.finite_toSet _)
  have hKΔ_le : KΔ ≤ K := by
    rw [Ideal.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨i, -, rfl⟩
    exact hΔ_coeffs i
  let K₂ : Ideal P := K₁ ⊔ KΔ
  have hK₂_fg : K₂.FG := Submodule.FG.sup hK₁_fg hKΔ_fg
  have hK₂_le : K₂ ≤ K := sup_le hK₁_le hKΔ_le
  -- Over `S₂ := P ⧸ K₂`, `(F₂, G₂)` is a `StandardEtalePair`.
  let S₂ := P ⧸ K₂
  let q₂ : P →+* S₂ := Ideal.Quotient.mk K₂
  have hΔ_map₂ : Δ.map q₂ = 0 := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i ∈ Δ.support
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr
        ((le_sup_right : KΔ ≤ K₂) (Ideal.subset_span (Finset.mem_image_of_mem _ hi)))
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]
  let P₂ : StandardEtalePair S₂ :=
    { f := F.map q₂
      monic_f := hF_monic.map q₂
      g := G.map q₂
      cond := ⟨Q₁.map q₂, Q₂.map q₂, d, by
        have := hΔ_map₂
        simp only [Δ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
          ← Polynomial.derivative_map, sub_eq_zero] at this
        exact this⟩ }
  let π₂_hom : S₂ →+* S := Ideal.Quotient.lift K₂ π.toRingHom (fun a ha => hK₂_le ha)
  have hπ₂_hom_comp : π₂_hom.comp q₂ = π.toRingHom := RingHom.ext fun _ => rfl
  have hπ₂_hom_surj : Function.Surjective π₂_hom := fun y => by
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨q₂ x, rfl⟩
  have hP₂_map_f : P₂.f.map π₂_hom = E.P.f := by
    dsimp only [P₂]
    rw [Polynomial.map_map, hπ₂_hom_comp, hF_map]
  have hP₂_map_g : P₂.g.map π₂_hom = E.P.g := by
    dsimp only [P₂]
    rw [Polynomial.map_map, hπ₂_hom_comp, hG_map]
  let _ : Algebra S₂ E.P.Ring := ((algebraMap S E.P.Ring).comp π₂_hom).toAlgebra
  have hP₂_hasMap : P₂.HasMap E.P.X := by
    refine ⟨?_, ?_⟩
    · change Polynomial.eval₂ ((algebraMap S E.P.Ring).comp π₂_hom) E.P.X P₂.f = 0
      rw [← Polynomial.eval₂_map, hP₂_map_f]
      exact E.P.hasMap_X.1
    · change IsUnit (Polynomial.eval₂ ((algebraMap S E.P.Ring).comp π₂_hom) E.P.X P₂.g)
      rw [← Polynomial.eval₂_map, hP₂_map_g]
      exact E.P.hasMap_X.2
  let γ₂_alg : P₂.Ring →ₐ[S₂] E.P.Ring := P₂.lift E.P.X hP₂_hasMap
  let γ₂ : P₂.Ring →+* E.P.Ring := γ₂_alg.toRingHom
  have hγ₂_comm : ∀ a : S₂, γ₂ (algebraMap S₂ P₂.Ring a) = algebraMap S E.P.Ring (π₂_hom a) :=
    fun a => γ₂_alg.commutes a
  -- Enlarge `K₂` by a single element `k_* ∈ K` so `Spec P₃.Ring → Spec S₃` is surjective.
  have hU₂_open : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap S₂ P₂.Ring))) :=
    isOpen_range_comap_of_etale (A := S₂) (B := P₂.Ring)
  obtain ⟨I₂, hI₂⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hU₂_open.isClosed_compl
  have hI₂_top : I₂.map π₂_hom = ⊤ := by
    by_contra hne
    obtain ⟨M, hMmax, hI₂M⟩ := Ideal.exists_le_maximal _ hne
    have _ : M.IsPrime := hMmax.isPrime
    obtain ⟨Q, hQ⟩ :=
      PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := S') ⟨M, inferInstance⟩
    let Q' : PrimeSpectrum E.P.Ring := Q.comap E.equivRing.symm.toRingHom
    have hQ'_comap : Q'.comap (algebraMap S E.P.Ring) = ⟨M, inferInstance⟩ := by
      rw [← hQ]
      ext b
      simp [Q', PrimeSpectrum.comap, E.equivRing.symm.commutes]
    have hmem_zero : (⟨M, inferInstance⟩ : PrimeSpectrum S).comap π₂_hom ∈
        PrimeSpectrum.zeroLocus (I₂ : Set S₂) := fun a ha => hI₂M (Ideal.mem_map_of_mem _ ha)
    have hmem_range : (⟨M, inferInstance⟩ : PrimeSpectrum S).comap π₂_hom ∈
        Set.range (PrimeSpectrum.comap (algebraMap S₂ P₂.Ring)) := by
      refine ⟨Q'.comap γ₂, ?_⟩
      ext a
      have := congr_arg (fun P : PrimeSpectrum S => π₂_hom a ∈ P.asIdeal) hQ'_comap
      simpa [PrimeSpectrum.comap, hγ₂_comm] using this
    have hcompl : (⟨M, inferInstance⟩ : PrimeSpectrum S).comap π₂_hom ∈
        (Set.range (PrimeSpectrum.comap (algebraMap S₂ P₂.Ring)))ᶜ := by
      rw [hI₂]
      exact hmem_zero
    exact hcompl hmem_range
  -- Since `π₂_hom` is surjective and `1 ∈ I₂.map π₂_hom`, there is a single `r ∈ I₂` with `π₂_hom r = 1`.
  have hex_r : ∃ r ∈ I₂, π₂_hom r = 1 := by
    have h1 : (1 : S) ∈ I₂.map π₂_hom := by rw [hI₂_top]; exact Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective π₂_hom hπ₂_hom_surj] at h1
    exact h1
  obtain ⟨r, hrI₂, hr_map⟩ := hex_r
  obtain ⟨k_star, hk_star⟩ := Ideal.Quotient.mk_surjective (I := K₂) (1 - r)
  have hk_star_mem : k_star ∈ K := by
    change π k_star = 0
    have : π k_star = π₂_hom (q₂ k_star) := rfl
    rw [this, hk_star, map_sub, map_one, hr_map, sub_self]
  let K₃ : Ideal P := K₂ ⊔ Ideal.span {k_star}
  have hK₃_fg : K₃.FG := Submodule.FG.sup hK₂_fg (Submodule.fg_span (Set.finite_singleton _))
  have hK₃_le : K₃ ≤ K := sup_le hK₂_le (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hk_star_mem)
  -- Over `S₃ := P ⧸ K₃`, `P₃ := P₂.map q₂₃` is faithfully flat and maps injectively into `E.P.Ring`.
  let S₃ := P ⧸ K₃
  let q₃ : P →+* S₃ := Ideal.Quotient.mk K₃
  let q₂₃ : S₂ →+* S₃ := Ideal.Quotient.factor (le_sup_left : K₂ ≤ K₃)
  let π₃_hom : S₃ →+* S := Ideal.Quotient.lift K₃ π.toRingHom (fun a ha => hK₃_le ha)
  have hI₂_S₃_top : I₂.map q₂₃ = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have hr_eq : q₂₃ r = 1 := by
      have hsub : q₂₃ (1 - r) = 0 := by
        rw [← hk_star]
        change q₃ k_star = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          ((le_sup_right : Ideal.span {k_star} ≤ K₃) (Ideal.subset_span rfl))
      rw [map_sub, map_one, sub_eq_zero] at hsub
      exact hsub.symm
    rw [← hr_eq]
    exact Ideal.mem_map_of_mem _ hrI₂
  let _ : Algebra S₂ S₃ := q₂₃.toAlgebra
  let P₃ : StandardEtalePair S₃ := P₂.map q₂₃
  have hP₃_equiv : P₃.Ring ≃ₐ[S₃] S₃ ⊗[S₂] P₂.Ring := by
    let pres₂ : StandardEtalePresentation S₂ P₂.Ring :=
      ⟨P₂, P₂.X, P₂.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩
    exact (pres₂.baseChange (T := S₃)).equivRing.symm
  have hP₃_comap_surj : Function.Surjective (PrimeSpectrum.comap (algebraMap S₃ P₃.Ring)) := by
    have hten_surj := surjective_comap_baseChange_of_range (A := S₂) (B := S₃) (C := P₂.Ring)
      (fun p => by
        have hp_notZero : p.comap q₂₃ ∉ PrimeSpectrum.zeroLocus (I₂ : Set S₂) := by
          intro hmem
          have hle : I₂.map q₂₃ ≤ p.asIdeal := Ideal.map_le_iff_le_comap.mpr hmem
          rw [hI₂_S₃_top] at hle
          exact p.isPrime.ne_top (top_le_iff.mp hle)
        by_contra hnot
        exact hp_notZero (hI₂ ▸ hnot))
    intro p
    obtain ⟨q, hq⟩ := hten_surj p
    refine ⟨q.comap hP₃_equiv.toRingHom, ?_⟩
    rw [← hq]
    ext a
    simp [PrimeSpectrum.comap, hP₃_equiv.commutes]
  have _ : Module.Flat S₃ P₃.Ring := inferInstance
  have _ : Module.FaithfullyFlat S₃ P₃.Ring :=
    Module.FaithfullyFlat.of_comap_surjective hP₃_comap_surj
  have halg₃_inj : Function.Injective (algebraMap S₃ P₃.Ring) :=
    FaithfulSMul.algebraMap_injective S₃ P₃.Ring
  -- Map `γ₃ : P₃.Ring →+* E.P.Ring` is injective because `J ≤ K₃·P[X][Y] ⊔ Irel`.
  have hcomp₃ : (π₃_hom.comp q₂₃).comp q₂ = π.toRingHom := RingHom.ext fun _ => rfl
  have hq₂₃_comp : q₂₃.comp q₂ = q₃ := RingHom.ext fun _ => rfl
  have hπ₃_comp : π₃_hom.comp q₃ = π.toRingHom := RingHom.ext fun _ => rfl
  have hP₃_map_f : P₃.f.map π₃_hom = E.P.f := by
    change (P₂.map q₂₃).f.map π₃_hom = E.P.f
    rw [StandardEtalePair.map_f]
    dsimp only [P₂]
    rw [Polynomial.map_map, Polynomial.map_map, hcomp₃, hF_map]
  have hP₃_map_g : P₃.g.map π₃_hom = E.P.g := by
    change (P₂.map q₂₃).g.map π₃_hom = E.P.g
    rw [StandardEtalePair.map_g]
    dsimp only [P₂]
    rw [Polynomial.map_map, Polynomial.map_map, hcomp₃, hG_map]
  let _ : Algebra S₃ E.P.Ring := ((algebraMap S E.P.Ring).comp π₃_hom).toAlgebra
  have hP₃_hasMap : P₃.HasMap E.P.X := by
    refine ⟨?_, ?_⟩
    · change Polynomial.eval₂ ((algebraMap S E.P.Ring).comp π₃_hom) E.P.X P₃.f = 0
      rw [← Polynomial.eval₂_map, hP₃_map_f]
      exact E.P.hasMap_X.1
    · change IsUnit (Polynomial.eval₂ ((algebraMap S E.P.Ring).comp π₃_hom) E.P.X P₃.g)
      rw [← Polynomial.eval₂_map, hP₃_map_g]
      exact E.P.hasMap_X.2
  let γ₃_alg : P₃.Ring →ₐ[S₃] E.P.Ring := P₃.lift E.P.X hP₃_hasMap
  let γ₃ : P₃.Ring →+* E.P.Ring := γ₃_alg.toRingHom
  have hγ₃_inj : Function.Injective γ₃ := by
    let I₃ : Ideal (Polynomial (Polynomial S₃)) :=
      Ideal.span {Polynomial.C P₃.f, Polynomial.X * Polynomial.C P₃.g - 1}
    have htwoSided : ∀ {A : Type u} [CommRing A] (I : Ideal (Polynomial (Polynomial A))),
        I.IsTwoSided := fun _ => inferInstance
    have _ : I₃.IsTwoSided := htwoSided I₃
    let q₃Map : Polynomial (Polynomial P) →+* P₃.Ring :=
      P₃.equivPolynomialQuotient.symm.toRingHom.comp
        ((Ideal.Quotient.mk I₃).comp (Polynomial.mapRingHom (Polynomial.mapRingHom q₃)))
    have hq₃_surj : Function.Surjective (Polynomial.mapRingHom q₃) :=
      Polynomial.map_surjective q₃ Ideal.Quotient.mk_surjective
    have hq₃_surj2 : Function.Surjective (Polynomial.mapRingHom (Polynomial.mapRingHom q₃)) :=
      Polynomial.map_surjective (Polynomial.mapRingHom q₃) hq₃_surj
    have hq₃Map_surj : Function.Surjective q₃Map :=
      P₃.equivPolynomialQuotient.symm.surjective.comp
        (Ideal.Quotient.mk_surjective.comp hq₃_surj2)
    have hγ₃_comp : γ₃.comp q₃Map = Φ.toRingHom := by
      -- Both sides are ring homomorphisms `P[X][Y] →+* E.P.Ring`; check on `C (C p)`, `C X`, `X`.
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · refine RingHom.ext fun p => ?_
          change γ₃ (P₃.equivPolynomialQuotient.symm (Ideal.Quotient.mk I₃
              ((Polynomial.C (Polynomial.C p)).map (Polynomial.mapRingHom q₃)))) =
            Ideal.Quotient.mk _ ((Polynomial.C (Polynomial.C p)).map π₁)
          simp only [Polynomial.map_C, Polynomial.coe_mapRingHom, π₁]
          have hL : P₃.equivPolynomialQuotient.symm
              (Ideal.Quotient.mk I₃ (Polynomial.C (Polynomial.C (q₃ p)))) =
              algebraMap S₃ P₃.Ring (q₃ p) :=
            P₃.equivPolynomialQuotient.symm.commutes (q₃ p)
          rw [hL]
          change γ₃_alg (algebraMap S₃ P₃.Ring (q₃ p)) = _
          rw [γ₃_alg.commutes]
          change algebraMap S E.P.Ring (π₃_hom (q₃ p)) = _
          have hp : π₃_hom (q₃ p) = π p := congrArg (fun φ : P →+* S => φ p) hπ₃_comp
          rw [hp]
          rfl
        · change γ₃ (P₃.equivPolynomialQuotient.symm (Ideal.Quotient.mk I₃
              ((Polynomial.C Polynomial.X).map (Polynomial.mapRingHom q₃)))) =
            Ideal.Quotient.mk _ ((Polynomial.C Polynomial.X).map π₁)
          simp only [Polynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X, π₁]
          exact P₃.lift_X E.P.X hP₃_hasMap
      · -- Value on `Y` (the outer `Polynomial.X`): the inverse of `aeval X g`.
        have hY₃ : q₃Map Polynomial.X = ↑P₃.hasMap_X.2.unit⁻¹ := by
          have : q₃Map Polynomial.X =
              P₃.equivPolynomialQuotient.symm (Ideal.Quotient.mk I₃ Polynomial.X) := by
            simp [q₃Map, Polynomial.coe_mapRingHom]
          rw [this]
          exact P₃.inv_aeval_X_g.symm
        have hYE : Φ Polynomial.X = ↑E.P.hasMap_X.2.unit⁻¹ := by
          change Ideal.Quotient.mk _ (Polynomial.X.map π₁) = _
          rw [Polynomial.map_X]
          exact E.P.inv_aeval_X_g.symm
        change γ₃ (q₃Map Polynomial.X) = Φ Polynomial.X
        rw [hY₃, hYE]
        apply E.P.hasMap_X.2.mul_left_cancel
        rw [IsUnit.mul_val_inv]
        have hmul : Polynomial.aeval E.P.X E.P.g * γ₃ ↑P₃.hasMap_X.2.unit⁻¹ =
            γ₃ (Polynomial.aeval P₃.X P₃.g * ↑P₃.hasMap_X.2.unit⁻¹) := by
          rw [map_mul]
          congr 1
          change Polynomial.aeval E.P.X E.P.g = γ₃_alg (Polynomial.aeval P₃.X P₃.g)
          rw [← Polynomial.aeval_algHom_apply, P₃.lift_X]
          change Polynomial.eval₂ (algebraMap S E.P.Ring) E.P.X E.P.g =
            Polynomial.eval₂ ((algebraMap S E.P.Ring).comp π₃_hom) E.P.X P₃.g
          rw [← Polynomial.eval₂_map, hP₃_map_g]
        rw [hmul, IsUnit.mul_val_inv, map_one]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨u, rfl⟩ := hq₃Map_surj x
    have huJ : u ∈ J := by
      change Φ u = 0
      have h1 : γ₃ (q₃Map u) = Φ u :=
        congrArg (fun φ : Polynomial (Polynomial P) →+* E.P.Ring => φ u) hγ₃_comp
      rw [← h1]
      exact hx
    have hu_mem : u ∈ K₁.map liftBase ⊔ Irel := hJ_le_K₁ huJ
    have hle_ker : K₁.map liftBase ⊔ Irel ≤ RingHom.ker q₃Map := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro k hk
        change P₃.equivPolynomialQuotient.symm
            (Ideal.Quotient.mk I₃ ((Polynomial.C (Polynomial.C k)).map (Polynomial.mapRingHom q₃))) = 0
        have hk3 : q₃ k = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr
            ((le_sup_left : K₂ ≤ K₃) ((le_sup_left : K₁ ≤ K₂) hk))
        simp [Polynomial.map_C, hk3]
      · rw [Ideal.span_le]
        rintro _ (rfl | rfl)
        · change P₃.equivPolynomialQuotient.symm
              (Ideal.Quotient.mk I₃ ((Polynomial.C F).map (Polynomial.mapRingHom q₃))) = 0
          have hFq : F.map q₃ = P₃.f := by
            change F.map q₃ = (P₂.map q₂₃).f
            rw [StandardEtalePair.map_f]
            dsimp only [P₂]
            rw [Polynomial.map_map, hq₂₃_comp]
          simp only [Polynomial.map_C, Polynomial.coe_mapRingHom, hFq]
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _)), map_zero]
        · change P₃.equivPolynomialQuotient.symm
              (Ideal.Quotient.mk I₃ ((Polynomial.X * Polynomial.C G - 1).map (Polynomial.mapRingHom q₃))) = 0
          have hGq : G.map q₃ = P₃.g := by
            change G.map q₃ = (P₂.map q₂₃).g
            rw [StandardEtalePair.map_g]
            dsimp only [P₂]
            rw [Polynomial.map_map, hq₂₃_comp]
          simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
            Polynomial.map_X, Polynomial.map_C, Polynomial.coe_mapRingHom, hGq]
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)),
            map_zero]
    exact hle_ker hu_mem
  -- Therefore `π₃_hom : S₃ →+* S` is injective, so `K = K₃` is finitely generated!
  have hπ₃_inj : Function.Injective π₃_hom := by
    have hsq : γ₃.comp (algebraMap S₃ P₃.Ring) = (algebraMap S E.P.Ring).comp π₃_hom :=
      RingHom.ext fun a => γ₃_alg.commutes a
    have hcomp_inj : Function.Injective ((algebraMap S E.P.Ring).comp π₃_hom) := by
      rw [← hsq]
      exact hγ₃_inj.comp halg₃_inj
    exact Function.Injective.of_comp (f := algebraMap S E.P.Ring) hcomp_inj
  have hK_eq : K = K₃ := by
    refine le_antisymm (fun k hk => ?_) hK₃_le
    have h0 : π₃_hom (q₃ k) = π₃_hom 0 := by
      rw [map_zero]
      exact hk
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hπ₃_inj h0)
  change K.FG
  rw [hK_eq]
  exact hK₃_fg

end HodgeAtoms.Stack

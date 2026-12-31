module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.cartier_and_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Properties

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private lemma irreducibleSpace_proj_of_isDomain {A σ : Type*} [CommRing A] [IsDomain A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {d : ℕ} (hd : 0 < d) {s : A} (hs : s ∈ 𝒜 d) (hs0 : s ≠ 0) :
    IrreducibleSpace (Proj 𝒜) := by
  let η : ProjectiveSpectrum 𝒜 :=
    ⟨⊥, Ideal.isPrime_bot, fun h => hs0 (h (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hd hs))⟩
  have hmem : ∀ {U : Set (ProjectiveSpectrum 𝒜)}, IsOpen U → U.Nonempty → η ∈ U := by
    intro U hU ⟨x, hx⟩
    rw [← isClosed_compl_iff, ProjectiveSpectrum.isClosed_iff_zeroLocus] at hU
    obtain ⟨I, hI⟩ := hU
    by_contra hη
    have hη' : η ∈ ProjectiveSpectrum.zeroLocus 𝒜 I := by
      rw [← hI]
      exact hη
    have hsub : (I : Set A) ⊆ (⊥ : HomogeneousIdeal 𝒜) := hη'
    have hx' : x ∈ ProjectiveSpectrum.zeroLocus 𝒜 I := by
      intro f hf
      have hf0 : f = 0 := hsub hf
      rw [hf0]
      exact zero_mem _
    have hx_compl : x ∈ Uᶜ := by
      rw [hI]
      exact hx'
    exact hx_compl hx
  have hIrr : IrreducibleSpace (ProjectiveSpectrum 𝒜) :=
    { isPreirreducible_univ := fun U V hU hV hU' hV' => by
        refine ⟨η, Set.mem_univ η, ?_, ?_⟩
        · exact hmem hU (by simpa using hU')
        · exact hmem hV (by simpa using hV')
      toNonempty := ⟨η⟩ }
  exact hIrr

private lemma isDomain_symmetricAlgebra_fin (R : Type*) [CommRing R] [IsDomain R] (r : ℕ) :
    IsDomain (SymmetricAlgebra R (Fin r → R)) := by
  let e : SymmetricAlgebra R (Fin r → R) ≃ₐ[R] MvPolynomial (Fin r) R :=
    SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin r))
  exact e.toRingEquiv.toMulEquiv.isDomain (MvPolynomial (Fin r) R)

private lemma exists_point_mapsTo_bot_affineProjectiveBundle (R : Type 0) [CommRing R] [IsDomain R]
    (r : ℕ) (hr : 0 < r) :
    ∃ x : affineProjectiveBundle R (Fin r → R),
      (affineProjectiveBundle.π R (Fin r → R)) x = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) := by
  have : IsDomain (SymmetricAlgebra R (Fin r → R)) := isDomain_symmetricAlgebra_fin R r
  let i₀ : Fin r := ⟨0, hr⟩
  let s : SymmetricAlgebra R (Fin r → R) := SymmetricAlgebra.ι R (Fin r → R) (Pi.single i₀ 1)
  have hs : s ∈ _root_.SymmetricAlgebra.grading R (Fin r → R) 1 := by
    change s ∈ LinearMap.range (SymmetricAlgebra.ι R (Fin r → R)) ^ 1
    rw [pow_one]
    exact ⟨Pi.single i₀ 1, rfl⟩
  have hs0 : s ≠ 0 := by
    intro h
    let e := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin r))
    have h1 : e s = MvPolynomial.X i₀ := by
      have h' := SymmetricAlgebra.equivMvPolynomial_symm_X (Pi.basisFun R (Fin r)) i₀
      have hb : (Pi.basisFun R (Fin r)) i₀ = Pi.single i₀ 1 := by simp
      rw [hb] at h'
      change e (SymmetricAlgebra.ι R (Fin r → R) (Pi.single i₀ 1)) = MvPolynomial.X i₀
      rw [← h', e.apply_symm_apply]
    rw [h, map_zero] at h1
    exact MvPolynomial.X_ne_zero i₀ h1.symm
  let 𝒜 := _root_.SymmetricAlgebra.grading R (Fin r → R)
  have hle : Submonoid.powers s ≤ nonZeroDivisors (SymmetricAlgebra R (Fin r → R)) :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hs0)
  have : IsDomain (Localization (Submonoid.powers s)) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  have hval_inj : Function.Injective
      (algebraMap (HomogeneousLocalization.Away 𝒜 s) (Localization (Submonoid.powers s))) := by
    intro a b hab
    rw [HomogeneousLocalization.ext_iff_val]
    simpa [HomogeneousLocalization.algebraMap_apply] using hab
  have : IsDomain (HomogeneousLocalization.Away 𝒜 s) :=
    Function.Injective.isDomain
      (algebraMap (HomogeneousLocalization.Away 𝒜 s) (Localization (Submonoid.powers s)))
      hval_inj
  let f₀ : R →+* HomogeneousLocalization.Away 𝒜 s :=
    (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s)).comp
      (SymmetricAlgebra.gradingZeroEquiv R (Fin r → R)).toRingHom
  have hf₀_inj : Function.Injective f₀ := by
    intro a b hab
    have h1 := congrArg
      (algebraMap (HomogeneousLocalization.Away 𝒜 s) (Localization (Submonoid.powers s))) hab
    have hval_fromZero : ∀ y : 𝒜 0,
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers s) y).val =
          algebraMap (SymmetricAlgebra R (Fin r → R)) (Localization (Submonoid.powers s)) y.1 := by
      intro y
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk]
      exact Localization.mk_one_eq_algebraMap y.1
    have h2 : algebraMap (SymmetricAlgebra R (Fin r → R)) (Localization (Submonoid.powers s))
        ((SymmetricAlgebra.gradingZeroEquiv R (Fin r → R) a).1) =
        algebraMap (SymmetricAlgebra R (Fin r → R)) (Localization (Submonoid.powers s))
        ((SymmetricAlgebra.gradingZeroEquiv R (Fin r → R) b).1) := by
      rw [← hval_fromZero, ← hval_fromZero]
      simpa [f₀, HomogeneousLocalization.algebraMap_apply] using h1
    have h3 : (SymmetricAlgebra.gradingZeroEquiv R (Fin r → R) a).1 =
        (SymmetricAlgebra.gradingZeroEquiv R (Fin r → R) b).1 :=
      IsLocalization.injective (Localization (Submonoid.powers s)) hle h2
    exact (SymmetricAlgebra.gradingZeroEquiv R (Fin r → R)).injective (Subtype.ext h3)
  let p₀ : Spec ↧(HomogeneousLocalization.Away 𝒜 s) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)
  refine ⟨Proj.awayι 𝒜 s hs zero_lt_one p₀, ?_⟩
  have hcomp : Proj.awayι 𝒜 s hs zero_lt_one ≫ affineProjectiveBundle.π R (Fin r → R) =
      Spec.map (CommRingCat.ofHom f₀) := by
    rw [affineProjectiveBundle.π, ← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have hpt : (affineProjectiveBundle.π R (Fin r → R)) (Proj.awayι 𝒜 s hs zero_lt_one p₀) =
      (Spec.map (CommRingCat.ofHom f₀)) p₀ := by
    simpa [Scheme.Hom.comp_apply] using congrArg (fun φ => φ p₀) hcomp
  rw [hpt]
  apply PrimeSpectrum.ext
  ext r
  change f₀ r ∈ (⊥ : Ideal _) ↔ r ∈ (⊥ : Ideal R)
  simp [map_eq_zero_iff f₀ hf₀_inj]

private lemma irreducibleSpace_of_open_cover_pairwise_inter {Y : Type*} [TopologicalSpace Y]
    {ι : Type*} [Nonempty ι] (W : ι → Set Y)
    (hopen : ∀ i, IsOpen (W i))
    (hcover : ∀ y : Y, ∃ i, y ∈ W i)
    (hirr : ∀ i, IsIrreducible (W i))
    (hinter : ∀ i j, (W i ∩ W j).Nonempty) :
    IrreducibleSpace Y := by
  have : Nonempty Y := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨y, _⟩ := (hirr i).nonempty
    exact ⟨y⟩
  refine { toPreirreducibleSpace := ⟨fun U V hU hV hU' hV' => ?_⟩, toNonempty := inferInstance }
  obtain ⟨x, -, hxU⟩ := hU'
  obtain ⟨y, -, hyV⟩ := hV'
  obtain ⟨i, hxi⟩ := hcover x
  obtain ⟨j, hyj⟩ := hcover y
  have hUi : (W i ∩ (U ∩ W j)).Nonempty := by
    have h1 := (hirr i).isPreirreducible U (W j) hU (hopen j) ⟨x, hxi, hxU⟩ (hinter i j)
    simpa [Set.inter_assoc] using h1
  obtain ⟨z, -, hzU, hzj⟩ := hUi
  have hUVj := (hirr j).isPreirreducible U V hU hV ⟨z, hzj, hzU⟩ ⟨y, hyj, hyV⟩
  obtain ⟨w, -, hwU, hwV⟩ := hUVj
  exact ⟨w, Set.mem_univ w, hwU, hwV⟩

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral"]
theorem HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.exceptional_divisor_nonempty_integral
    (X : SmoothProjectiveComplexVariety)
    (n r : ℕ)
    [ConnectedSpace X.scheme]
    [IsSeparated X.structureMap]
    [FiniteType X.structureMap]
    [SmoothOfRelativeDimension n X.structureMap]
    (hXdim : topologicalKrullDim X.scheme = (n : WithBot ℕ∞))
    (Z : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral Z.subscheme]
    [ConnectedSpace Z.subscheme]
    [Nonempty Z.subscheme]
    [SmoothOfRelativeDimension (n - r) (Z.subschemeι ≫ X.structureMap)]
    (hZdim : topologicalKrullDim Z.subscheme = ((n - r : ℕ) : WithBot ℕ∞))
    (hr : 2 ≤ r)
    (hrn : r ≤ n)
    (hZX : Z ≠ ⊥) :
    Nonempty Z.exceptionalDivisor.subscheme ∧ AlgebraicGeometry.IsIntegral Z.exceptionalDivisor.subscheme := by
  have : IsGrothendieckProjective X.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective X
  have hDivisorSmooth :
      Smooth (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap) :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.cartier_and_smooth
      (X := X.scheme) X.structureMap n r Z hr hrn hZX).2
  have : Smooth (Z.subschemeι ≫ X.structureMap) :=
    SmoothOfRelativeDimension.smooth (n - r) (Z.subschemeι ≫ X.structureMap)
  obtain ⟨_, _, _, _, hQC, e, _, hlocal⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle.{0}
      (X := X.scheme) Z X.structureMap (Z.subschemeι ≫ X.structureMap) rfl n r
      hXdim hZdim hr hrn
  set F : Z.subscheme.Modules := (Scheme.Hom.conormal Z.subschemeι).obj
  have : F.IsQuasicoherent := hQC
  set P : Scheme.{0} := Scheme.Modules.projectiveBundle F
  set π : P ⟶ Z.subscheme := Scheme.Modules.projectiveBundleπ F
  choose U hzU _ eU heU using hlocal
  have hZirr : IrreducibleSpace Z.subscheme :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced Z.subscheme).mp
      inferInstance).1
  have hW_irr : ∀ z : Z.subscheme, IsIrreducible (π ⁻¹' ((U z : Z.subscheme.Opens) : Set Z.subscheme)) := by
    intro z
    have : Nonempty (U z : Z.subscheme.Opens) := ⟨⟨z, hzU z⟩⟩
    have : IsDomain Γ(Z.subscheme, (U z : Z.subscheme.Opens)) :=
      IsIntegral.component_integral (U := (U z : Z.subscheme.Opens))
    have : IsDomain (SymmetricAlgebra Γ(Z.subscheme, (U z : Z.subscheme.Opens))
        (Fin r → Γ(Z.subscheme, (U z : Z.subscheme.Opens)))) :=
      isDomain_symmetricAlgebra_fin _ r
    let i₀ : Fin r := ⟨0, by omega⟩
    let s : SymmetricAlgebra Γ(Z.subscheme, (U z : Z.subscheme.Opens))
        (Fin r → Γ(Z.subscheme, (U z : Z.subscheme.Opens))) :=
      SymmetricAlgebra.ι _ _ (Pi.single i₀ 1)
    have hs : s ∈ _root_.SymmetricAlgebra.grading _ _ 1 := by
      change s ∈ LinearMap.range (SymmetricAlgebra.ι _ _) ^ 1
      rw [pow_one]
      exact ⟨Pi.single i₀ 1, rfl⟩
    have hs0 : s ≠ 0 := by
      intro h
      let eqv := SymmetricAlgebra.equivMvPolynomial
        (Pi.basisFun Γ(Z.subscheme, (U z : Z.subscheme.Opens)) (Fin r))
      have h1 : eqv s = MvPolynomial.X i₀ := by
        have h' := SymmetricAlgebra.equivMvPolynomial_symm_X
          (Pi.basisFun Γ(Z.subscheme, (U z : Z.subscheme.Opens)) (Fin r)) i₀
        have hb : (Pi.basisFun Γ(Z.subscheme, (U z : Z.subscheme.Opens)) (Fin r)) i₀ =
            Pi.single i₀ 1 := by simp
        rw [hb] at h'
        change eqv (SymmetricAlgebra.ι _ _ (Pi.single i₀ 1)) = MvPolynomial.X i₀
        rw [← h', eqv.apply_symm_apply]
      rw [h, map_zero] at h1
      exact MvPolynomial.X_ne_zero i₀ h1.symm
    have : IrreducibleSpace (affineProjectiveBundle Γ(Z.subscheme, (U z : Z.subscheme.Opens))
        (Fin r → Γ(Z.subscheme, (U z : Z.subscheme.Opens)))) :=
      irreducibleSpace_proj_of_isDomain _ zero_lt_one hs hs0
    have h₁ : IsPullback ((projectiveBundleGluingData F).natTrans.app (U z))
        (colimit.ι (projectiveBundleGluingData F).functor (U z))
        (U z : Z.subscheme.Opens).ι π :=
      (projectiveBundleGluingData F).isPullback_natTrans_ι_toBase (U z)
    have h₂ := isPullback_morphismRestrict π (U z : Z.subscheme.Opens)
    let g : (projectiveBundleFunctor F).obj (U z) ≅ (π ⁻¹ᵁ (U z : Z.subscheme.Opens)).toScheme :=
      h₁.flip.isoIsPullback _ _ h₂.flip
    have hrange : Set.range ((eU z).inv ≫ g.hom ≫ (π ⁻¹ᵁ (U z : Z.subscheme.Opens)).ι) =
        (π ⁻¹' ((U z : Z.subscheme.Opens) : Set Z.subscheme)) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        exact (g.hom ((eU z).inv q)).2
      · intro hp
        let p' : (π ⁻¹ᵁ (U z : Z.subscheme.Opens)).toScheme := ⟨p, hp⟩
        refine ⟨(eU z).hom (g.inv p'), ?_⟩
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        have h1 : (eU z).inv ((eU z).hom (g.inv p')) = g.inv p' := by simp
        have h2 : g.hom (g.inv p') = p' := by simp
        rw [h1, h2]
        rfl
    rw [← hrange, ← Set.image_univ]
    exact IsIrreducible.image (IrreducibleSpace.isIrreducible_univ _) _
      ((eU z).inv ≫ g.hom ≫ (π ⁻¹ᵁ (U z : Z.subscheme.Opens)).ι).continuous.continuousOn
  have hW_inter : ∀ z₁ z₂ : Z.subscheme,
      ((π ⁻¹' ((U z₁ : Z.subscheme.Opens) : Set Z.subscheme)) ∩
        (π ⁻¹' ((U z₂ : Z.subscheme.Opens) : Set Z.subscheme))).Nonempty := by
    intro z₁ z₂
    have : Nonempty (U z₁ : Z.subscheme.Opens) := ⟨⟨z₁, hzU z₁⟩⟩
    have : IsDomain Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens)) :=
      IsIntegral.component_integral (U := (U z₁ : Z.subscheme.Opens))
    obtain ⟨x₀, hx₀⟩ := exists_point_mapsTo_bot_affineProjectiveBundle
      Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens)) r (by omega)
    let ι₁ : (projectiveBundleFunctor F).obj (U z₁) ⟶ P :=
      colimit.ι (projectiveBundleGluingData F).functor (U z₁)
    let y : P := ι₁ ((eU z₁).inv x₀)
    have hsq : IsPullback ((projectiveBundleGluingData F).natTrans.app (U z₁))
        ι₁ (U z₁ : Z.subscheme.Opens).ι π :=
      (projectiveBundleGluingData F).isPullback_natTrans_ι_toBase (U z₁)
    have hπy : π y = (U z₁ : Z.subscheme.Opens).ι
        ((U z₁).2.isoSpec.inv
          ((⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))))) := by
      have hw : ι₁ ≫ π =
          (projectiveBundleGluingData F).natTrans.app (U z₁) ≫ (U z₁ : Z.subscheme.Opens).ι :=
        hsq.w.symm
      have hnat : (eU z₁).inv ≫ (projectiveBundleGluingData F).natTrans.app (U z₁) =
          affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
            (Fin r → Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) ≫ (U z₁).2.isoSpec.inv := by
        have h1 : (eU z₁).inv ≫
            affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
              Γ(F, (U z₁ : Z.subscheme.Opens)) =
            affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
              (Fin r → Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) := by
          rw [← heU z₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        calc
          (eU z₁).inv ≫ (projectiveBundleGluingData F).natTrans.app (U z₁)
            = (eU z₁).inv ≫ (affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
                Γ(F, (U z₁ : Z.subscheme.Opens)) ≫ (U z₁).2.isoSpec.inv) := rfl
          _ = ((eU z₁).inv ≫ affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
                Γ(F, (U z₁ : Z.subscheme.Opens))) ≫ (U z₁).2.isoSpec.inv :=
              (Category.assoc _ _ _).symm
          _ = affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
                (Fin r → Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) ≫ (U z₁).2.isoSpec.inv :=
              congrArg (· ≫ (U z₁).2.isoSpec.inv) h1
      have htotal : (eU z₁).inv ≫ ι₁ ≫ π =
          affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
            (Fin r → Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) ≫
            (U z₁).2.isoSpec.inv ≫ (U z₁ : Z.subscheme.Opens).ι := by
        calc
          (eU z₁).inv ≫ ι₁ ≫ π
            = (eU z₁).inv ≫ ((projectiveBundleGluingData F).natTrans.app (U z₁) ≫
                (U z₁ : Z.subscheme.Opens).ι) := congrArg ((eU z₁).inv ≫ ·) hw
          _ = ((eU z₁).inv ≫ (projectiveBundleGluingData F).natTrans.app (U z₁)) ≫
                (U z₁ : Z.subscheme.Opens).ι := (Category.assoc _ _ _).symm
          _ = (affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
                (Fin r → Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) ≫ (U z₁).2.isoSpec.inv) ≫
                (U z₁ : Z.subscheme.Opens).ι := congrArg (· ≫ (U z₁ : Z.subscheme.Opens).ι) hnat
          _ = affineProjectiveBundle.π Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))
                (Fin r → Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) ≫
                (U z₁).2.isoSpec.inv ≫ (U z₁ : Z.subscheme.Opens).ι := Category.assoc _ _ _
      have hpt := congrArg (fun φ => φ x₀) htotal
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply, hx₀] at hpt
      exact hpt
    refine ⟨y, ?_, ?_⟩
    · change π y ∈ ((U z₁ : Z.subscheme.Opens) : Set Z.subscheme)
      rw [hπy]
      exact ((U z₁).2.isoSpec.inv (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum _)).2
    · change π y ∈ ((U z₂ : Z.subscheme.Opens) : Set Z.subscheme)
      rw [hπy]
      have h12 : (((U z₁ : Z.subscheme.Opens) : Set Z.subscheme) ∩
          ((U z₂ : Z.subscheme.Opens) : Set Z.subscheme)).Nonempty :=
        hZirr.isPreirreducible_univ _ _ (U z₁ : Z.subscheme.Opens).isOpen
          (U z₂ : Z.subscheme.Opens).isOpen ⟨z₁, Set.mem_univ _, hzU z₁⟩ ⟨z₂, Set.mem_univ _, hzU z₂⟩
        |> fun ⟨w, _, hw1, hw2⟩ => ⟨w, hw1, hw2⟩
      obtain ⟨w, hw1, hw2⟩ := h12
      let V : Set (PrimeSpectrum Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) :=
        ((U z₁).2.isoSpec.inv ≫ (U z₁ : Z.subscheme.Opens).ι) ⁻¹'
          ((U z₂ : Z.subscheme.Opens) : Set Z.subscheme)
      have hVopen : IsOpen V :=
        (U z₂ : Z.subscheme.Opens).isOpen.preimage
          ((U z₁).2.isoSpec.inv ≫ (U z₁ : Z.subscheme.Opens).ι).continuous
      have hVne : V.Nonempty := by
        let iso : (U z₁ : Z.subscheme.Opens).toScheme ≅
            Spec Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens)) := (U z₁).2.isoSpec
        let w' : (U z₁ : Z.subscheme.Opens).toScheme := ⟨w, hw1⟩
        refine ⟨iso.hom w', ?_⟩
        change (iso.inv ≫ (U z₁ : Z.subscheme.Opens).ι) (iso.hom w') ∈
            ((U z₂ : Z.subscheme.Opens) : Set Z.subscheme)
        rw [Scheme.Hom.comp_apply]
        have hinv : iso.inv (iso.hom w') = w' := by simp
        rw [hinv]
        exact hw2
      have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) ∈ V := by
        rw [← isClosed_compl_iff, PrimeSpectrum.isClosed_iff_zeroLocus] at hVopen
        obtain ⟨I, hI⟩ := hVopen
        obtain ⟨q, hq⟩ := hVne
        by_contra hbot'
        have hbot'' : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) ∈ Vᶜ :=
          hbot'
        rw [hI] at hbot''
        have hsub : (I : Set ↑Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) ⊆
            ((⊥ : Ideal ↑Γ(Z.subscheme, (U z₁ : Z.subscheme.Opens))) : Set _) := hbot''
        have hq' : q ∈ PrimeSpectrum.zeroLocus (I : Set _) := fun f hf => by
          rw [show f = 0 from hsub hf]
          exact zero_mem _
        have hqc : q ∈ Vᶜ := by
          rw [hI]
          exact hq'
        exact hqc hq
      exact hbot
  have hPirr : IrreducibleSpace P :=
    irreducibleSpace_of_open_cover_pairwise_inter
      (fun z => π ⁻¹' ((U z : Z.subscheme.Opens) : Set Z.subscheme))
      (fun z => (U z : Z.subscheme.Opens).isOpen.preimage π.continuous)
      (fun p => ⟨π p, hzU (π p)⟩)
      hW_irr
      hW_inter
  have hDirr : IrreducibleSpace Z.exceptionalDivisor.subscheme :=
    (Homeomorph.irreducibleSpace_iff (Scheme.Hom.homeomorph e.hom)).mpr hPirr
  have : Nonempty Z.exceptionalDivisor.subscheme := hDirr.toNonempty
  have : ConnectedSpace Z.exceptionalDivisor.subscheme :=
    IrreducibleSpace.connectedSpace Z.exceptionalDivisor.subscheme
  have : IsLocallyNoetherian Z.exceptionalDivisor.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian
      (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap)
  have : ∀ x : Z.exceptionalDivisor.subscheme,
      IsRegularLocalRing (Z.exceptionalDivisor.subscheme.presheaf.stalk x) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth
      (Z.exceptionalDivisor.subschemeι ≫ Z.blowUpπ ≫ X.structureMap)
  exact ⟨inferInstance,
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk
      Z.exceptionalDivisor.subscheme⟩

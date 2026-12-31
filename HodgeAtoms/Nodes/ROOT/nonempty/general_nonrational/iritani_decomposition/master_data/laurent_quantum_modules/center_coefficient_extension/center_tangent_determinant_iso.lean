module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeConjecture.Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.short_exact_dual_of_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.fixed_rank_determinant_short_exact_iso

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.source_map_injective

set_option backward.isDefEq.respectTransparency.types false in
/-- The determinant line of the tangent bundle restricts to the product of the center's tangent
determinant and the determinant of its normal bundle. -/
@[blueprint "center_tangent_determinant_iso"]
theorem centerTangentDeterminantIso
    (X Z : SmoothProjectiveComplexVariety)
    (i : Z.scheme ⟶ X.scheme) [IsClosedImmersion i]
    (r : ℕ)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual i.conormal.obj)) :
    letI : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
    letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨Z.structureMap⟩
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
        (X.scheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
        (Z.scheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap)
    Nonempty (
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
        (tangentDeterminant (R := ℂ) (X := X.scheme)
          (TopologicalSpace.dim X.over.left)) ≅
      TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
        (tangentDeterminant (R := ℂ) (X := Z.scheme)
          (TopologicalSpace.dim Z.over.left))
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)) := by
  let instOverX : X.scheme.Over (Spec (.of ℂ)) := ⟨X.structureMap⟩
  let instOverZ : Z.scheme.Over (Spec (.of ℂ)) := ⟨Z.structureMap⟩
  have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left)
      (X.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.structureMap)
  have : SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left)
      (Z.scheme ↘ Spec (.of ℂ)) :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.structureMap)
  let dX : ℕ := TopologicalSpace.dim X.over.left
  let dZ : ℕ := TopologicalSpace.dim Z.over.left
  -- Step 1: Align the Spec ℂ structure maps up to a field automorphism of ℂ.
  have hAut : ∃ σ : ℂ ≃+* ℂ,
      i ≫ X.structureMap = Z.structureMap ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
    have : UniversallyClosed (i ≫ X.structureMap) := inferInstance
    have : UniversallyClosed Z.structureMap := inferInstance
    let γ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    let f₁ : ℂ →+* Γ(Z.scheme, ⊤) := ((i ≫ X.structureMap).appTop).hom.comp γ
    let f₂ : ℂ →+* Γ(Z.scheme, ⊤) := (Z.structureMap.appTop).hom.comp γ
    have hf₁_int : f₁.IsIntegral :=
      RingHom.IsIntegral.trans _ _
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.isIntegral_of_surjective
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).2)
        (AlgebraicGeometry.isIntegral_appTop_of_universallyClosed (i ≫ X.structureMap))
    have hf₂_int : f₂.IsIntegral :=
      RingHom.IsIntegral.trans _ _
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom.isIntegral_of_surjective
          (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).2)
        (AlgebraicGeometry.isIntegral_appTop_of_universallyClosed Z.structureMap)
    have hf₁ : Function.Bijective f₁ := IsAlgClosed.ringHom_bijective_of_isIntegral f₁ hf₁_int
    have hf₂ : Function.Bijective f₂ := IsAlgClosed.ringHom_bijective_of_isIntegral f₂ hf₂_int
    let e₁ : ℂ ≃+* Γ(Z.scheme, ⊤) := RingEquiv.ofBijective f₁ hf₁
    let e₂ : ℂ ≃+* Γ(Z.scheme, ⊤) := RingEquiv.ofBijective f₂ hf₂
    let σ : ℂ ≃+* ℂ := e₁.trans e₂.symm
    refine ⟨σ, ?_⟩
    refine (ΓSpec.adjunction.homEquiv Z.scheme (.op (CommRingCat.of ℂ))).symm.injective ?_
    apply Quiver.Hom.unop_inj
    have hcomp : ∀ (g : Z.scheme ⟶ Spec (.of ℂ)),
        ((ΓSpec.adjunction.homEquiv Z.scheme (.op (CommRingCat.of ℂ))).symm g).unop =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ g.appTop := by
      intro g
      rw [ΓSpec.adjunction_homEquiv_symm_apply]
      rfl
    rw [hcomp, hcomp]
    ext c
    have happ : (Z.structureMap ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop =
        (Spec.map (CommRingCat.ofHom σ.toRingHom)).appTop ≫ Z.structureMap.appTop := by
      simp [Scheme.Hom.appTop]
    rw [happ, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
    change f₁ c = f₂ (σ c)
    change e₁ c = e₂ (e₂.symm (e₁ c))
    rw [e₂.apply_symm_apply]
  obtain ⟨σ, hσ⟩ := hAut
  let pZ' : Z.scheme ⟶ Spec (.of ℂ) := i ≫ X.structureMap
  have hIsoSpec : IsIso (Spec.map (CommRingCat.ofHom σ.toRingHom)) := by
    let eR : CommRingCat.of ℂ ≅ CommRingCat.of ℂ :=
      { hom := CommRingCat.ofHom σ.toRingHom
        inv := CommRingCat.ofHom σ.symm.toRingHom
        hom_inv_id := by ext x; exact σ.symm_apply_apply x
        inv_hom_id := by ext x; exact σ.apply_symm_apply x }
    exact ⟨⟨Spec.map eR.inv,
      by rw [← Spec.map_comp, eR.inv_hom_id, Spec.map_id],
      by rw [← Spec.map_comp, eR.hom_inv_id, Spec.map_id]⟩⟩
  have : Smooth pZ' := by
    change Smooth (i ≫ X.structureMap)
    rw [hσ]
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  have : QuasiCompact pZ' := by
    change QuasiCompact (i ≫ X.structureMap)
    rw [hσ]
    infer_instance
  have : LocallyOfFiniteType pZ' := by
    change LocallyOfFiniteType (i ≫ X.structureMap)
    rw [hσ]
    infer_instance
  have : QuasiCompact X.structureMap := inferInstance
  have : LocallyOfFiniteType X.structureMap := inferInstance
  -- Step 2: Compare relative differentials for pZ' and Z.structureMap.
  have hΩZ : Nonempty ((letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨pZ'⟩;
      Z.scheme.relativeDifferentials ℂ) ≅ Z.scheme.relativeDifferentials ℂ) := by
    let instAlg : Algebra ℂ ℂ := σ.toRingHom.toAlgebra
    let instOverZ' : Z.scheme.Over (Spec (.of ℂ)) := ⟨pZ'⟩
    have hpb : IsPullback (𝟙 Z.scheme) Z.structureMap pZ'
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ))) := by
      refine IsPullback.of_horiz_isIso ⟨?_⟩
      simpa [pZ', RingHom.algebraMap_toAlgebra] using hσ
    have ebc := @relativeDifferentialsBaseChangeIso ℂ ℂ _ _ instAlg Z.scheme Z.scheme
      instOverZ' instOverZ (𝟙 Z.scheme) hpb
    exact ⟨((Scheme.Modules.pullbackId Z.scheme).app _).symm ≪≫ ebc⟩
  -- Step 3: Pure dimensionality and dimension inequality dZ ≤ dX.
  have hPureX' : TauCeti.IsPureDimensional dX X.scheme :=
    ((pureRelativeDimension_iff_of_field X.structureMap).mp
      ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension X.structureMap).mp
        inferInstance).2).2
  have hPureZ : TauCeti.IsPureDimensional dZ Z.scheme :=
    ((pureRelativeDimension_iff_of_field Z.structureMap).mp
      ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension Z.structureMap).mp
        inferInstance).2).2
  have hKrullOfPure : ∀ {T : Type} [TopologicalSpace T] [IrreducibleSpace T] {d : ℕ},
      TauCeti.IsPureDimensional d T → topologicalKrullDim T = (d : WithBot ℕ∞) := by
    intro T _ _ d hPure
    have huniv : (Set.univ : Set T) ∈ irreducibleComponents T := by
      rw [irreducibleComponents_eq_maximals_closed]
      refine ⟨⟨isClosed_univ, IrreducibleSpace.isIrreducible_univ T⟩, fun s _ _ => Set.subset_univ _⟩
    have h1 := (TauCeti.isPureDimensional_iff.mp hPure) Set.univ huniv
    exact ((Homeomorph.Set.univ T).isHomeomorph.topologicalKrullDim_eq.symm).trans h1
  have hd : dZ ≤ dX := by
    have hkrull : topologicalKrullDim Z.scheme ≤ topologicalKrullDim X.scheme :=
      calc topologicalKrullDim Z.scheme
          = topologicalKrullDim (Set.range i.base) :=
            i.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
        _ ≤ topologicalKrullDim X.scheme :=
            topologicalKrullDim_subspace_le X.scheme (Set.range i.base)
    rw [hKrullOfPure hPureZ, hKrullOfPure hPureX'] at hkrull
    exact_mod_cast hkrull
  let c : ℕ := dX - dZ
  have hdc : dZ + c = dX := Nat.add_sub_of_le hd
  have hPureX : TauCeti.IsPureDimensional (dZ + c) X.scheme := by
    rwa [hdc]
  -- Step 4: Conormal short exact sequence and rank matching r = c.
  obtain ⟨hzero, hSES_conormal, hC_flf, qC, hqC, hqCRank⟩ :=
    HodgeAtoms.conormal_sequence Z.scheme X.scheme X.structureMap pZ' i rfl dZ c hPureX hPureZ
  have hDualRank : ∀ (Y : Scheme.{0}) (E : FiniteLocallyFreeSheaf Y) (y : Y),
      E.dual.rank y = E.rank y := by
    intro Y E y
    obtain ⟨U, hy, σE, hσE, hI⟩ := E.exists_generatingSections y
    let e : SheafOfModules.free (R := Y.ringCatSheaf.over U) σE.I ≅ E.obj.over U := {
      hom := σE.π
      inv := @CategoryTheory.inv _ _ _ _ σE.π hσE
      hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σE.π hσE
      inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σE.π hσE }
    let _ : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
    let _ : MonoidalClosed (SheafOfModules (Y.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalClosed (Y.sheaf.over U)
    let h : E.dual.obj.over U ≅ SheafOfModules.free (R := Y.ringCatSheaf.over U) σE.I :=
      (SheafOfModules.overDualIso Y.sheaf U E.obj) ≪≫
        ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
          (SheafOfModules.unit (Y.ringCatSheaf.over U)) ≪≫
        TauCeti.SheafOfModules.dualFreeIso (R := Y.sheaf.over U) σE.I
    let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
      (SheafOfModules.free.generatingSections (R := Y.ringCatSheaf.over U) σE.I)
    have hτ : IsIso τ.π := SheafOfModules.GeneratingSections.isIso_equivOfIso_π h.symm _
    have hτI : Finite τ.I := by
      rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
      infer_instance
    rw [E.dual.rank_apply_eq_natCard hy τ, E.rank_apply_eq_natCard hy σE,
      SheafOfModules.GeneratingSections.equivOfIso_apply_I,
      SheafOfModules.free.generatingSections_I]
  let C_flf : FiniteLocallyFreeSheaf Z.scheme := ⟨i.conormal.obj, hC_flf⟩
  have hrc : dX = dZ + r := by
    obtain ⟨z₀⟩ := (inferInstance : Nonempty Z.scheme)
    have hCrank : C_flf.rank z₀ = c := by
      obtain ⟨j, hj⟩ : ∃ j, z₀ ∈ qC.X j := by
        obtain ⟨U, hU, hmem, hzU⟩ := (qC.coversTop (⊤ : Z.scheme.Opens)) z₀ trivial
        rcases hmem with ⟨j, ⟨hle⟩⟩
        exact ⟨j, hle.le hzU⟩
      have : IsIso (qC.generators j).π := hqC.isIso j
      obtain ⟨ej⟩ := hqCRank j
      have : Finite (qC.generators j).I := (Equiv.finite_iff ej).mpr inferInstance
      rw [C_flf.rank_apply_eq_natCard hj (qC.generators j), Nat.card_congr ej,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    obtain ⟨eN⟩ := hN
    have hNrank : N.1.rank z₀ = C_flf.dual.rank z₀ :=
      congrArg (fun q : LocallyConstant Z.scheme ℕ => q z₀)
        (FiniteLocallyFreeSheaf.rank_eq_of_iso eN)
    have hr_eq_c : r = c := by
      calc r = N.1.rank z₀ := (FiniteLocallyFreeSheaf.FixedRank.rank_apply N z₀).symm
        _ = C_flf.dual.rank z₀ := hNrank
        _ = C_flf.rank z₀ := hDualRank Z.scheme C_flf z₀
        _ = c := hCrank
    rw [← hdc, hr_eq_c]
  -- Step 5: Assemble the tangent-normal short exact sequence on Z.
  have : Smooth (X.scheme ↘ Spec (.of ℂ)) :=
    SmoothOfRelativeDimension.smooth dX (X.scheme ↘ Spec (.of ℂ))
  have : Smooth (Z.scheme ↘ Spec (.of ℂ)) :=
    SmoothOfRelativeDimension.smooth dZ (Z.scheme ↘ Spec (.of ℂ))
  let ΩX := FiniteLocallyFreeSheaf.relativeDifferentials ℂ X.scheme
  let TX := FiniteLocallyFreeSheaf.dual ΩX
  let ΩZ := FiniteLocallyFreeSheaf.relativeDifferentials ℂ Z.scheme
  let TZ := FiniteLocallyFreeSheaf.dual ΩZ
  have hTXrank : FiniteLocallyFreeSheaf.isConstantRank X.scheme dX TX :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff TX dX).2 fun x =>
      (hDualRank X.scheme ΩX x).trans
        (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ dX x)
  have hTZrank : FiniteLocallyFreeSheaf.isConstantRank Z.scheme dZ TZ :=
    (FiniteLocallyFreeSheaf.isConstantRank_iff TZ dZ).2 fun z =>
      (hDualRank Z.scheme ΩZ z).trans
        (FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ dZ z)
  let TX_fixed : FiniteLocallyFreeSheaf.FixedRank X.scheme dX := ⟨TX, hTXrank⟩
  let TZ_fixed : FiniteLocallyFreeSheaf.FixedRank Z.scheme dZ := ⟨TZ, hTZrank⟩
  let iTX_fixed : FiniteLocallyFreeSheaf.FixedRank Z.scheme dX :=
    (FiniteLocallyFreeSheaf.FixedRank.pullback i).obj TX_fixed
  have hSES_tangent : ∃ (f : TZ_fixed.1.obj ⟶ iTX_fixed.1.obj) (g : iTX_fixed.1.obj ⟶ N.1.obj)
      (hfg : f ≫ g = 0), (ShortComplex.mk f g hfg).ShortExact := by
    have hΩZ'_flf : Scheme.Modules.isFiniteLocallyFree Z.scheme
        (letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨pZ'⟩; Z.scheme.relativeDifferentials ℂ) :=
      @isFiniteLocallyFree_relativeDifferentials ℂ _ Z.scheme ⟨pZ'⟩
        (inferInstanceAs (Smooth pZ'))
    have : (letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨pZ'⟩;
        Z.scheme.relativeDifferentials ℂ).IsLocallyFree := hΩZ'_flf.1
    have : (letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨pZ'⟩;
        Z.scheme.relativeDifferentials ℂ).IsFiniteType :=
      letI : SheafOfModules.isFinitePresentation Z.scheme.ringCatSheaf
          (letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨pZ'⟩; Z.scheme.relativeDifferentials ℂ) :=
        hΩZ'_flf.2
      inferInstance
    obtain ⟨hzero', hSES_dual⟩ := shortExactDualOfLocallyFree
      (conormalToPullbackDifferentialsMap Z.scheme X.scheme X.structureMap i)
      ((letI : Z.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨pZ'⟩;
        letI : X.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨X.structureMap⟩;
        letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩;
        TauCeti.AlgebraicGeometry.cotangentMap ℂ i))
      hzero hSES_conormal
    obtain ⟨eΩZ⟩ := hΩZ
    obtain ⟨eN⟩ := hN
    let e₁ : TZ_fixed.1.obj ≅
        SheafOfModules.dual (R := Z.scheme.sheaf)
          (letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨pZ'⟩; Z.scheme.relativeDifferentials ℂ) :=
      eqToIso (congrArg (SheafOfModules.dual (R := Z.scheme.sheaf))
        (FiniteLocallyFreeSheaf.relativeDifferentials_obj ℂ Z.scheme)) ≪≫
      ((MonoidalClosed.internalHom).mapIso eΩZ.op).app (SheafOfModules.unit Z.scheme.ringCatSheaf)
    let e₂ : iTX_fixed.1.obj ≅
        SheafOfModules.dual (R := Z.scheme.sheaf)
          ((Scheme.Modules.pullback i).obj (X.scheme.relativeDifferentials ℂ)) :=
      eqToIso (congrArg ObjectProperty.FullSubcategory.obj
        (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj i TX_fixed)) ≪≫
      (Scheme.Modules.isFiniteLocallyFree Z.scheme).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso i ΩX) ≪≫
      eqToIso (congrArg (SheafOfModules.dual (R := Z.scheme.sheaf))
        ((FiniteLocallyFreeSheaf.pullback_obj_obj i ΩX).trans
          (congrArg (Scheme.Modules.pullback i).obj
            (FiniteLocallyFreeSheaf.relativeDifferentials_obj ℂ X.scheme))))
    let S := ShortComplex.mk
      ((MonoidalClosed.pre ((letI : Z.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨pZ'⟩;
        letI : X.scheme.Over (Spec (CommRingCat.of ℂ)) := ⟨X.structureMap⟩;
        letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩;
        TauCeti.AlgebraicGeometry.cotangentMap ℂ i))).app
        (SheafOfModules.unit Z.scheme.ringCatSheaf) :
        SheafOfModules.dual (R := Z.scheme.sheaf) (letI : Z.scheme.Over (Spec (.of ℂ)) := ⟨pZ'⟩;
          Z.scheme.relativeDifferentials ℂ) ⟶
        SheafOfModules.dual (R := Z.scheme.sheaf)
          ((Scheme.Modules.pullback i).obj (X.scheme.relativeDifferentials ℂ)))
      ((MonoidalClosed.pre (conormalToPullbackDifferentialsMap Z.scheme X.scheme X.structureMap i)).app
        (SheafOfModules.unit Z.scheme.ringCatSheaf) :
        SheafOfModules.dual (R := Z.scheme.sheaf)
          ((Scheme.Modules.pullback i).obj (X.scheme.relativeDifferentials ℂ)) ⟶
        SheafOfModules.dual (R := Z.scheme.sheaf) i.conormal.obj)
      hzero'
    have hTransport : ∀ {𝒞 : Type 1} [Category.{0} 𝒞] [Limits.HasZeroMorphisms 𝒞]
        {T : ShortComplex 𝒞} (_ : T.ShortExact)
        {Y₁ Y₂ Y₃ : 𝒞} (i₁ : Y₁ ≅ T.X₁) (i₂ : Y₂ ≅ T.X₂) (i₃ : Y₃ ≅ T.X₃),
        ∃ (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) (hfg : f ≫ g = 0),
          (ShortComplex.mk f g hfg).ShortExact := by
      intro 𝒞 _ _ T hT Y₁ Y₂ Y₃ i₁ i₂ i₃
      refine ⟨i₁.hom ≫ T.f ≫ i₂.inv, i₂.hom ≫ T.g ≫ i₃.inv, by simp [T.zero_assoc], ?_⟩
      have eT : ShortComplex.mk (i₁.hom ≫ T.f ≫ i₂.inv) (i₂.hom ≫ T.g ≫ i₃.inv)
          (by simp [T.zero_assoc]) ≅ T :=
        ShortComplex.isoMk i₁ i₂ i₃ (by simp) (by simp)
      exact ShortComplex.shortExact_of_iso eT.symm hT
    exact hTransport (𝒞 := Z.scheme.Modules) (T := S) hSES_dual e₁ e₂ eN
  -- Step 6: Determinant multiplicativity + pullback comparison.
  obtain ⟨fT, gT, hfgT, hSEST⟩ := hSES_tangent
  have hDetMul : Nonempty (
      (FiniteLocallyFreeSheaf.determinant Z.scheme dX).obj iTX_fixed ≅
      InvertibleSheaf.tensorProduct
        ((FiniteLocallyFreeSheaf.determinant Z.scheme dZ).obj TZ_fixed)
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)) :=
    fixedRankDeterminantShortExactIso hrc TZ_fixed iTX_fixed N fT gT hfgT hSEST
  obtain ⟨eDet⟩ := hDetMul
  have hPull :
      (InvertibleSheaf.pullback i).obj
        ((FiniteLocallyFreeSheaf.determinant X.scheme dX).obj TX_fixed) ≅
      (FiniteLocallyFreeSheaf.determinant Z.scheme dX).obj iTX_fixed :=
    (FiniteLocallyFreeSheaf.pullbackDeterminantIso i dX).app TX_fixed
  exact ⟨hPull ≪≫ eDet⟩

end HodgeAtoms

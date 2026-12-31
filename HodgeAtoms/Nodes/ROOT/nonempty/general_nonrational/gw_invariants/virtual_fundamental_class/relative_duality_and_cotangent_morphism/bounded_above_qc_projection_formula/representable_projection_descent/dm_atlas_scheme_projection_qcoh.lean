module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.tensor_preserves_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_qcoh_tensor
import Mathlib.CategoryTheory.Localization.Equivalence

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u v w₁ w₂

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))


/-- Two incarnations of the derived category of an abelian category (for two choices of
`HasDerivedCategory` instance) are equivalent, compatibly with localization and homology. -/
private theorem derivedEquivOfInstances {C : Type u} [Category.{v} C] [Abelian C]
    (i₁ : HasDerivedCategory.{w₁} C) (i₂ : HasDerivedCategory.{w₂} C) :
    ∃ ε : @DerivedCategory.{w₁} C _ _ i₁ ≌ @DerivedCategory.{w₂} C _ _ i₂,
      Nonempty ((@DerivedCategory.Q.{w₁} C _ _ i₁ ⋙ ε.functor) ≅ @DerivedCategory.Q.{w₂} C _ _ i₂) ∧
      ∀ (i : ℤ),
        Nonempty ((ε.functor ⋙ @DerivedCategory.homologyFunctor.{w₂} C _ _ i₂ i) ≅
          @DerivedCategory.homologyFunctor.{w₁} C _ _ i₁ i) := by
  letI := i₁
  letI := i₂
  let L₁ := @DerivedCategory.Q.{w₁} C _ _ i₁
  let L₂ := @DerivedCategory.Q.{w₂} C _ _ i₂
  let W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
  haveI : L₁.IsLocalization W := inferInstanceAs ((@DerivedCategory.Q.{w₁} C _ _ i₁).IsLocalization W)
  haveI : L₂.IsLocalization W := inferInstanceAs ((@DerivedCategory.Q.{w₂} C _ _ i₂).IsLocalization W)
  let G' : @DerivedCategory.{w₁} C _ _ i₁ ⥤ @DerivedCategory.{w₂} C _ _ i₂ :=
    Localization.lift L₂ (Localization.inverts L₂ W) L₁
  let F' : @DerivedCategory.{w₂} C _ _ i₂ ⥤ @DerivedCategory.{w₁} C _ _ i₁ :=
    Localization.lift L₁ (Localization.inverts L₁ W) L₂
  let β : L₁ ⋙ G' ≅ L₂ := Localization.Lifting.iso L₁ W L₂ G'
  let α : L₂ ⋙ F' ≅ L₁ := Localization.Lifting.iso L₂ W L₁ F'
  let ε : @DerivedCategory.{w₁} C _ _ i₁ ≌ @DerivedCategory.{w₂} C _ _ i₂ :=
    Localization.equivalence L₁ W L₂ W L₂ G' L₁ F' α β
  refine ⟨ε, ⟨β⟩, fun i => ⟨?_⟩⟩
  -- Precomposing with the localization `L₁`, both homology functors correspond to the
  -- homology functor on cochain complexes; whiskering by a localization reflects this
  -- natural isomorphism to one between the functors on the derived category itself.
  have hcomp : L₁ ⋙ (ε.functor ⋙ @DerivedCategory.homologyFunctor.{w₂} C _ _ i₂ i) ≅
      L₁ ⋙ @DerivedCategory.homologyFunctor.{w₁} C _ _ i₁ i :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight β _ ≪≫
      (@DerivedCategory.homologyFunctorFactors C _ _ i₂ i) ≪≫
      (@DerivedCategory.homologyFunctorFactors C _ _ i₁ i).symm
  exact (Localization.fullyFaithfulWhiskeringLeft L₁ W C).preimageIso hcomp

/-- The two direct-image complexes appearing in atlas projection comparison have
quasi-coherent cohomology, for any quasi-coherent source module `H`. -/
theorem dmAtlasSchemeProjectionQcoh_of_isQuasicoherent
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_Xdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_Sdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (_hproper : IsProperStack f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hscheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) S),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (H : SheafOfModules.{u + 1} (Oet X))
    (hH : (SheafOfModules.isQuasicoherent (Oet X)) H)
    (m : ℤ)
    (K : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S)))
    (_hK : ∃ n, K.IsLE n)
    (_hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) :
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let Lφ := ringedToposTotalLeftPullback.{u + 1} _ _ φ
    let A := ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0).obj H)⟦m⟧
    let F := unboundedTotalDirectImage φ
    (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (F.obj A ⊗ K)).IsQuasicoherent) ∧
    (∀ i : ℤ,
      ((DerivedCategory.homologyFunctor _ i).obj (F.obj (A ⊗ Lφ.obj K))).IsQuasicoherent) := by
  intro φ Lφ A F
  -- Tensor step (to prove): quasi-coherent cohomology is closed under the derived tensor
  -- product on each stack.
  have hTensX : ∀ (U V : DerivedCategory (SheafOfModules.{u + 1} (Oet X))),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj U).IsQuasicoherent) →
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj V).IsQuasicoherent) →
      ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (U ⊗ V)).IsQuasicoherent :=
    fun U V hU hV => dmAtlasSchemeProjectionQcohTensor hX U V hU hV
  have hTensS : ∀ (U V : DerivedCategory (SheafOfModules.{u + 1} (Oet S))),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj U).IsQuasicoherent) →
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj V).IsQuasicoherent) →
      ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (U ⊗ V)).IsQuasicoherent :=
    fun U V hU hV => dmAtlasSchemeProjectionQcohTensor hS U V hU hV
  -- `A` has quasi-coherent cohomology: `H` is quasi-coherent.
  have hAqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj A).IsQuasicoherent := by
    have hzq : ∀ {M : SheafOfModules (Oet X)}, CategoryTheory.Limits.IsZero M →
        M.IsQuasicoherent := by
      intro M hzM
      refine (({ I := AlgebraicSpaceEtaleObject X.toSchPseudofunctor, X := (fun a => a), coversTop := ?_, presentation := fun i => ?_ } : M.QuasicoherentData).isQuasicoherent)
      · intro W
        change Sieve.ofObjects id W ∈ _
        rw [Sieve.ofObjects_id]
        exact (etaleTopology X.toSchPseudofunctor).top_mem W
      have hzOver : CategoryTheory.Limits.IsZero (M.over i) := by
        rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
        show (SheafOfModules.overFunctor (Oet X) i).map (𝟙 _) = 0
        rw [hzM.eq_of_src (𝟙 _) 0]
        exact Functor.map_zero _ _ _
      refine { generators := { I := PEmpty.{u + 2}, s := fun j => j.rec, epi := hzOver.epi _ },
               relations := { I := PEmpty.{u + 2}, s := fun j => j.rec, epi := ?_ } }
      have hzFree : CategoryTheory.Limits.IsZero
          (SheafOfModules.free (R := (Oet X).over i) PEmpty.{u + 2}) := by
        rw [CategoryTheory.Limits.IsZero.iff_id_eq_zero]
        have hsub : Subsingleton (SheafOfModules.free (R := (Oet X).over i) PEmpty.{u + 2} ⟶
            SheafOfModules.free (R := (Oet X).over i) PEmpty.{u + 2}) :=
          (SheafOfModules.freeHomEquiv _).injective.subsingleton
        exact Subsingleton.elim _ _
      have hπ0 : ((M.over i).freeHomEquiv.symm (fun j : PEmpty.{u + 2} => j.rec)) = 0 :=
        hzOver.eq_of_tgt _ _
      have hker : CategoryTheory.Limits.IsZero (CategoryTheory.Limits.kernel
          ((M.over i).freeHomEquiv.symm (fun j : PEmpty.{u + 2} => j.rec))) :=
        CategoryTheory.Limits.IsZero.of_iso hzFree
          ((CategoryTheory.Limits.kernelIsoOfEq hπ0) ≪≫ CategoryTheory.Limits.kernelZeroIsoSource)
      exact hker.epi _
    intro i
    refine (SheafOfModules.isQuasicoherent (Oet X)).prop_of_iso
      (((DerivedCategory.homologyFunctor _ 0).shiftIso m i (m + i) rfl).app _).symm ?_
    by_cases h : i + m = 0
    · rw [show m + i = 0 by omega]
      exact (SheafOfModules.isQuasicoherent (Oet X)).prop_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app H).symm hH
    · have h0 : m + i ≠ 0 := by omega
      exact hzq ((HomologicalComplex.isZero_single_obj_homology _ _ H (m + i) (by
        omega)).of_iso ((DerivedCategory.homologyFunctor _ (m + i)).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app H) ≪≫
        (DerivedCategory.homologyFunctorFactors _ (m + i)).app _))
  -- The pullback `Lφ.obj K` has quasi-coherent cohomology.
  have hLKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (Lφ.obj K)).IsQuasicoherent :=
    stacksTag08F4DerivedPullbackQcoh f hS hX K _hKqc
  -- Proper direct image preserves quasi-coherent cohomology.
  have hF : ∀ (W : DerivedCategory (SheafOfModules.{u + 1} (Oet X))),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj W).IsQuasicoherent) →
      ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (F.obj W)).IsQuasicoherent := by
    -- Two incarnations of the derived categories: the target instance (small) and the
    -- standard instance used by the providers.
    letI i₁X : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet X)) :=
      smallSheafModuleDerivedCategory_dm_derived_base_change_comparison (Oet X)
    letI i₁S : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S)) :=
      smallSheafModuleDerivedCategory_dm_derived_base_change_comparison (Oet S)
    letI i₂X : HasDerivedCategory.{u + 2} (SheafOfModules.{u + 1} (Oet X)) := HasDerivedCategory.standard _
    letI i₂S : HasDerivedCategory.{u + 2} (SheafOfModules.{u + 1} (Oet S)) := HasDerivedCategory.standard _
    obtain ⟨εX, ⟨hQX⟩, hHX⟩ := derivedEquivOfInstances i₁X i₂X
    obtain ⟨εS, ⟨hQS⟩, hHS⟩ := derivedEquivOfInstances i₁S i₂S
    -- The direct-image statement at the standard instance, from the proper direct image provider.
    have hFstd : ∀ (W₂ : @DerivedCategory (SheafOfModules (Oet X)) _ _ i₂X),
        (∀ j : ℤ, ((@DerivedCategory.homologyFunctor (SheafOfModules (Oet X)) _ _ i₂X j).obj W₂).IsQuasicoherent) →
        ∀ i : ℤ, ((@DerivedCategory.homologyFunctor (SheafOfModules (Oet S)) _ _ i₂S i).obj
          ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ i₂X i₂S _).obj W₂)).IsQuasicoherent := by
      intro W₂ hW₂ i
      have specS := Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (structureSheafDerivedModuleEquivalence S hS)))
      have specX := Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (structureSheafDerivedModuleEquivalence X hX)))
      let eX := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (structureSheafDerivedModuleEquivalence X hX)))
      let eS := Classical.choose (Classical.choose_spec
        (Classical.choose_spec (structureSheafDerivedModuleEquivalence S hS)))
      obtain ⟨-, -, hpres⟩ := properDirectImagePreservesQcoh f hX hS _Xdiagonal _Sdiagonal
        _hproper _hflat _hfp _hscheme
      have hE : qcDerivedSubcategory X.toSchPseudofunctor (eX.inverse.obj W₂) := by
        refine (specX.2 _).2 (fun j => ?_)
        refine (SheafOfModules.isQuasicoherent (Oet X)).prop_of_iso ?_ (hW₂ j)
        exact (@DerivedCategory.homologyFunctor (SheafOfModules (Oet X)) _ _ i₂X j).mapIso
          (eX.counitIso.app W₂).symm
      have h2 := (specS.2 _).1 (hpres _ hE) i
      refine (SheafOfModules.isQuasicoherent (Oet S)).prop_of_iso ?_ h2
      exact ((@DerivedCategory.homologyFunctor (SheafOfModules (Oet S)) _ _ i₂S i).mapIso
          (eS.counitIso.app _)) ≪≫
        (@DerivedCategory.homologyFunctor (SheafOfModules (Oet S)) _ _ i₂S i).mapIso
          ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ i₂X i₂S _).mapIso (eX.counitIso.app W₂))
    -- Compatibility of the two direct images under the equivalences, by uniqueness of
    -- right derived functors.
    let L₁X := @DerivedCategory.Q (SheafOfModules (Oet X)) _ _ i₁X
    let L₂X := @DerivedCategory.Q (SheafOfModules (Oet X)) _ _ i₂X
    let L₁S := @DerivedCategory.Q (SheafOfModules (Oet S)) _ _ i₁S
    let L₂S := @DerivedCategory.Q (SheafOfModules (Oet S)) _ _ i₂S
    let WX := HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (Oet X)) (ComplexShape.up ℤ)
    let F₀X := (CategoryTheory.Sheaf.moduleDirectImage φ).mapHomologicalComplex
      (ComplexShape.up ℤ)
    let F₁ : @DerivedCategory.{u + 1} (SheafOfModules (Oet X)) _ _ i₁X ⥤
        @DerivedCategory.{u + 1} (SheafOfModules (Oet S)) _ _ i₁S :=
      @unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ i₁X i₁S _
    let F₂ : @DerivedCategory (SheafOfModules (Oet X)) _ _ i₂X ⥤
        @DerivedCategory (SheafOfModules (Oet S)) _ _ i₂S :=
      @unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ i₂X i₂S _
    have hex1 : ∃ _ : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive,
        (F₀X ⋙ L₁S).HasRightDerivedFunctor WX :=
      @hasRightDerived_of_kInjectiveReplacement _ _ _ _ _ _ _ _ φ i₁X i₁S
        (fun Y => unbounded_k_injective_replacement _ _ (Oet X) Y)
    have hex2 : ∃ _ : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive,
        (F₀X ⋙ L₂S).HasRightDerivedFunctor WX :=
      @hasRightDerived_of_kInjectiveReplacement _ _ _ _ _ _ _ _ φ i₂X i₂S
        (fun Y => unbounded_k_injective_replacement _ _ (Oet X) Y)
    haveI : (F₀X ⋙ L₁S).HasRightDerivedFunctor WX := hex1.choose_spec
    haveI : (F₀X ⋙ L₂S).HasRightDerivedFunctor WX := hex2.choose_spec
    let α₁ := (F₀X ⋙ L₁S).totalRightDerivedUnit L₁X WX
    let α₂ := (F₀X ⋙ L₂S).totalRightDerivedUnit L₂X WX
    haveI : F₁.IsRightDerivedFunctor α₁ WX := inferInstanceAs
      (((F₀X ⋙ L₁S).totalRightDerived L₁X WX).IsRightDerivedFunctor α₁ WX)
    haveI : F₂.IsRightDerivedFunctor α₂ WX := inferInstanceAs
      (((F₀X ⋙ L₂S).totalRightDerived L₂X WX).IsRightDerivedFunctor α₂ WX)
    haveI : εS.functor.IsLeftAdjoint := εS.isLeftAdjoint_functor
    haveI : εX.functor.IsLeftAdjoint := εX.isLeftAdjoint_functor
    let Ga := F₁ ⋙ εS.functor
    let Gb := εX.functor ⋙ F₂
    let unit_a' := CategoryTheory.Functor.whiskerRight α₁ εS.functor ≫ (Functor.associator _ _ _).hom
    haveI : Ga.IsRightDerivedFunctor unit_a' WX := inferInstanceAs
      ((((F₀X ⋙ L₁S).totalRightDerived L₁X WX) ⋙ εS.functor).IsRightDerivedFunctor unit_a' WX)
    have hKan_a' : Ga.IsLeftKanExtension unit_a' :=
      Functor.IsRightDerivedFunctor.isLeftKanExtension Ga unit_a' WX
    haveI := hKan_a'
    let unit_a := (CategoryTheory.Functor.whiskerLeft F₀X hQS.inv ≫ (Functor.associator _ _ _).inv) ≫ unit_a'
    haveI : Ga.IsRightDerivedFunctor unit_a WX :=
      ⟨(CategoryTheory.Functor.isLeftKanExtension_iff_of_iso₂ unit_a unit_a'
        ((Functor.isoWhiskerLeft F₀X hQS).symm ≪≫ (Functor.associator _ _ _).symm)
        (Iso.refl Ga) (by
          show ((F₀X.whiskerLeft hQS.inv ≫ (Functor.associator _ _ _).inv) ≫ unit_a') ≫
              L₁X.whiskerLeft (Iso.refl Ga).hom =
            ((F₀X.isoWhiskerLeft hQS).symm ≪≫ (Functor.associator _ _ _).symm).hom ≫ unit_a'
          ext Y
          simp
          rw [← CategoryTheory.Category.assoc]
          exact CategoryTheory.Category.comp_id _)).mpr hKan_a'⟩
    let unit_b := α₂ ≫ CategoryTheory.Functor.whiskerRight hQX.inv F₂ ≫ (Functor.associator _ _ _).hom
    haveI : Gb.IsRightDerivedFunctor unit_b WX := ⟨(CategoryTheory.Functor.isLeftKanExtension_iff_precomp_equivalence
      unit_b α₂ ((Functor.leftUnitor L₂X) ≪≫ hQX.symm) (Functor.leftUnitor (F₀X ⋙ L₂S)).symm
      (Iso.refl _)).mp (Functor.IsRightDerivedFunctor.isLeftKanExtension F₂ α₂ WX)⟩
    let compat : Ga ≅ Gb := Functor.rightDerivedUnique Ga Gb unit_a unit_b WX
    intro W hW i
    have hW2 : ∀ j : ℤ,
        ((@DerivedCategory.homologyFunctor (SheafOfModules (Oet X)) _ _ i₂X j).obj
          (εX.functor.obj W)).IsQuasicoherent :=
      fun j => (SheafOfModules.isQuasicoherent (Oet X)).prop_of_iso
        ((hHX j).some.app W).symm (hW j)
    have h3 := hFstd (εX.functor.obj W) hW2 i
    have h4 : ((@DerivedCategory.homologyFunctor (SheafOfModules (Oet S)) _ _ i₂S i).obj
        (εS.functor.obj (F₁.obj W))).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent (Oet S)).prop_of_iso ((@DerivedCategory.homologyFunctor (SheafOfModules (Oet S)) _ _ i₂S i).mapIso ((compat.app W).symm)) h3
    exact (SheafOfModules.isQuasicoherent (Oet S)).prop_of_iso ((hHS i).some.app (F₁.obj W)) h4
  refine ⟨fun i => hTensS _ _ (hF A hAqc) _hKqc i, fun i => hF _ (hTensX _ _ hAqc hLKqc) i⟩

/-- The two direct-image complexes appearing in atlas projection comparison have
quasi-coherent cohomology. -/
@[blueprint "dm_atlas_scheme_projection_qcoh"]
theorem dmAtlasSchemeProjectionQcoh
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (_Xdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
    (_Sdiagonal : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
    (_hproper : IsProperStack f)
    (_hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (_hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (_hscheme : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) S),
      ∃ (R : SpaceRep f t) (U : Scheme.{u}), Nonempty (R.space ≅ yoneda.obj U))
    (H : SheafOfModules.{u + 1} (Oet X)) [TauCeti.SheafOfModules.IsInvertible (R := Oet X) H]
    (m : ℤ)
    (K : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Oet S)))
    (_hK : ∃ n, K.IsLE n)
    (_hKqc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) :
    let φ := inducedEtaleRingedToposMorphism f hS hX
    let Lφ := ringedToposTotalLeftPullback.{u + 1} _ _ φ
    let A := ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (Oet X)) 0).obj H)⟦m⟧
    let F := unboundedTotalDirectImage φ
    (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (F.obj A ⊗ K)).IsQuasicoherent) ∧
    (∀ i : ℤ,
      ((DerivedCategory.homologyFunctor _ i).obj (F.obj (A ⊗ Lφ.obj K))).IsQuasicoherent) :=
  dmAtlasSchemeProjectionQcoh_of_isQuasicoherent f hX hS _Xdiagonal _Sdiagonal _hproper _hflat
    _hfp _hscheme H inferInstance m K _hK _hKqc

end HodgeAtoms.Stack

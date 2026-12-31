module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_qc_affine_counit_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleRealizationCoverCoversTop
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import StacksFrontier.AlgebraicGeometry.Topologies.ModuleTypesOnSite
public import StacksFrontier.AlgebraicGeometry.Topologies.FiniteTypeFromGlobalGenerators
public import StacksFrontier.AlgebraicGeometry.Topologies.FiniteTypeOnSiteFromGeneratingSections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackGlobalPresentation
public import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningInjectiveBaseChange
public import StacksFrontier.AlgebraicGeometry.LocalCohomology.FiniteLocallyFreeComplementAffine
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import StacksFrontier.AlgebraicGeometry.Spaces.ReesTotalModuleComparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v

namespace HodgeAtoms.Stack

/-- The associated sheaf of a finitely generated module over the ring of global sections is of
finite type. -/
lemma isFiniteType_associatedSheafFunctor_of_moduleFinite
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
    [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (N : ModuleCat.{v} (R.obj.obj (op T))) [Module.Finite (R.obj.obj (op T)) N] :
    SheafOfModules.IsFiniteType.{v, v, v} ((associatedSheafFunctor R hT).obj N) := by
  classical
  let A := R.obj.obj (op T)
  let L := associatedSheafFunctor R hT
  haveI : L.IsLeftAdjoint := (associatedSheafAdjunction R hT).isLeftAdjoint
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (R := A) (M := N)
  let f' : (ULift.{v} (Fin n) → A) →ₗ[A] N :=
    f.comp (LinearMap.funLeft A A (fun i : Fin n => ULift.up i))
  have hf' : Function.Surjective f' := by
    intro x
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨fun i => y i.down, ?_⟩
    change f (fun i => y i) = f y
    rfl
  let e : (∐ fun _ : ULift.{v} (Fin n) => ModuleCat.of A A) ≅
      ModuleCat.of A (ULift.{v} (Fin n) → A) := by
    refine (ModuleCat.coprodIsoDirectSum
      (fun _ : ULift.{v} (Fin n) => ModuleCat.of A A)).trans ?_
    exact ((finsuppLEquivDirectSum A A (ULift.{v} (Fin n))).symm.trans
      (Finsupp.linearEquivFunOnFinite A A (ULift.{v} (Fin n)))).toModuleIso
  let p : (∐ fun _ : ULift.{v} (Fin n) => ModuleCat.of A A) ⟶ N :=
    e.hom ≫ ModuleCat.ofHom f'
  have hp : Epi p := by
    rw [ModuleCat.epi_iff_surjective]
    intro x
    obtain ⟨y, rfl⟩ := hf' x
    exact ⟨e.inv y, by simp [p]⟩
  have hp' : Epi (L.map p) := inferInstance
  let π : SheafOfModules.free (R := R) (ULift.{v} (Fin n)) ⟶ L.obj N :=
    (associatedSheafFreeIso R hT (ULift.{v} (Fin n))).inv ≫ L.map p
  have hπ : Epi π := epi_comp _ _
  let σ : (L.obj N).GeneratingSections :=
    { I := ULift.{v} (Fin n)
      s := (L.obj N).freeHomEquiv π
      epi := by rwa [(L.obj N).freeHomEquiv.symm_apply_apply] }
  haveI : σ.IsFiniteType := ⟨inferInstance⟩
  have hfg : (Stacks.SheafOfModules.HasFiniteGlobalGenerators (L.obj N)) :=
    Stacks.SheafOfModules.hasFiniteGlobalGenerators_of_generatingSections _ σ inferInstance
  exact Stacks.SheafOfModules.isFiniteType_of_isFiniteTypeOnSite (L.obj N)
    (Stacks.SheafOfModules.isFiniteTypeOnSite_of_hasFiniteGlobalGenerators (M := L.obj N) hfg)

end HodgeAtoms.Stack
namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

lemma moduleFinite_terminal_over_affine
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (hNft : SheafOfModules.IsFiniteType.{u, u, u} N)
    (W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hW : IsAffine W.U) :
    Module.Finite
      (((Sheaf.over (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
        Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1}) W).obj.obj
          (op (Over.mk (𝟙 W)))))
      (((etaleModuleRealization X Z g N hN).over W).val.obj (op (Over.mk (𝟙 W)))) := by
  classical
  let S := (ofAlgSpace X).toSchPseudofunctor
  let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let N_W := (Scheme.Modules.pullback (schemeChartToBase W gT)).obj N
  letI : N.IsFiniteType := hNft
  have hN_W_ft : SheafOfModules.IsFiniteType.{u, u, u} N_W :=
    Stacks.AlgebraicGeometry.isFiniteType_modulePullback (schemeChartToBase W gT) N
  haveI : N_W.IsQuasicoherent := inferInstance
  have hfin : Module.Finite Γ(W.U, ⊤) Γ(N_W, ⊤) :=
    (AlgebraicGeometry.Scheme.Modules.isFiniteType_iff_finite_sections N_W).mp hN_W_ft ⊤
      (isAffineOpen_top W.U)
  let β : globalFunctions W.object.V.obj →+* Γ(W.U, ⊤) :=
    (representedGlobalSectionsEvaluation W.U).toRingHom.comp
      (globalFunctionsMap W.chart.inv.hom)
  have hβbij : Function.Bijective β := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y =>
      globalFunctionsMap W.chart.hom.hom
        ((representedGlobalSectionsEvaluation W.U).symm y), ?_, ?_⟩
    · intro r
      have h1 : (representedGlobalSectionsEvaluation W.U).symm
          ((representedGlobalSectionsEvaluation W.U)
            (globalFunctionsMap W.chart.inv.hom r)) =
          globalFunctionsMap W.chart.inv.hom r :=
        (representedGlobalSectionsEvaluation W.U).symm_apply_apply _
      show globalFunctionsMap W.chart.hom.hom
          ((representedGlobalSectionsEvaluation W.U).symm
            ((representedGlobalSectionsEvaluation W.U)
              (globalFunctionsMap W.chart.inv.hom r))) = r
      rw [h1, globalFunctionsMap_comp_apply W.chart.hom.hom W.chart.inv.hom r]
      have hcomp : W.chart.hom.hom ≫ W.chart.inv.hom = 𝟙 _ := by
        have h := congrArg (fun φ => φ.hom) W.chart.hom_inv_id
        simpa [ObjectProperty.FullSubcategory.comp_hom] using h
      rw [hcomp]
      exact globalFunctionsMap_id_apply _
    · intro y
      show (representedGlobalSectionsEvaluation W.U)
          (globalFunctionsMap W.chart.inv.hom
            (globalFunctionsMap W.chart.hom.hom
              ((representedGlobalSectionsEvaluation W.U).symm y))) = y
      rw [globalFunctionsMap_comp_apply W.chart.inv.hom W.chart.hom.hom
        ((representedGlobalSectionsEvaluation W.U).symm y)]
      have hcomp : W.chart.inv.hom ≫ W.chart.hom.hom = 𝟙 _ := by
        have h := congrArg (fun φ => φ.hom) W.chart.inv_hom_id
        simpa [ObjectProperty.FullSubcategory.comp_hom] using h
      rw [hcomp]
      exact (congrArg (representedGlobalSectionsEvaluation W.U)
        (globalFunctionsMap_id_apply
          ((representedGlobalSectionsEvaluation W.U).symm y))).trans
        (RingEquiv.apply_symm_apply _ _)
  let e : globalFunctions W.object.V.obj ≃+* Γ(W.U, ⊤) := RingEquiv.ofBijective β hβbij
  have hfin' : Module.Finite (globalFunctions W.object.V.obj)
      ((ModuleCat.restrictScalars β).obj (ModuleCat.of Γ(W.U, ⊤) Γ(N_W, ⊤))) := by
    have h := Stacks.Module.Finite.of_restrictScalars_ringEquiv (g := RingHom.id Γ(W.U, ⊤)) e
      (ModuleCat.of Γ(W.U, ⊤) Γ(N_W, ⊤)) (hM := hfin)
    exact h
  haveI : Module.Finite (globalFunctions W.object.V.obj)
      ((ModuleCat.restrictScalars β).obj (ModuleCat.of Γ(W.U, ⊤) Γ(N_W, ⊤))) := hfin'
  have hfinU : Module.Finite (globalFunctions W.object.V.obj)
      (ULift.{u + 1} ((ModuleCat.restrictScalars β).obj
        (ModuleCat.of Γ(W.U, ⊤) Γ(N_W, ⊤)))) := inferInstance
  change Module.Finite (globalFunctions W.object.V.obj)
    (ULift.{u + 1} ((ModuleCat.restrictScalars β).obj
      (ModuleCat.of Γ(W.U, ⊤) Γ(N_W, ⊤))))
  exact hfinU

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

lemma coversTop_affineChartObjects (X : AlgSpace.{u}) :
    (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).CoversTop
      (fun A : {A : InducedCategory
          (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) //
          IsAffine A.U} => A.1) := by
  classical
  intro T
  let S := (ofAlgSpace X).toSchPseudofunctor
  let 𝒰 := T.U.affineCover
  have hiso : ∀ {A B : AlgSpace.{u}} (e : A ≅ B), IsEtaleSpaceHom e.hom := by
    intro A B e
    refine isEtaleSpaceHom_of_isPullback e.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ e.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  have htoX : IsRepresentableWith (HoldsViaSome @Etale) T.toX := by
    have h1 : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom T.chart.inv.hom) :=
      (isEtaleSpaceHom_iff _).mp (hiso T.chart.symm)
    exact compositionRepresentableEtale _ _ h1 T.object.isEtale
  let Wi : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object) := fun i =>
    { object := { V := AlgSpace.ofScheme.obj (𝒰.X i)
                  v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝒰.f i))).vcomp T.toX
                  isEtale := compositionRepresentableEtale _ _
                   ((isEtaleSpaceHom_iff _).mp
                     ((schemeYoneda_morphism_isEtale_iff T.U (𝒰.X i) (𝒰.f i)).1
                       inferInstance)) htoX }
      U := 𝒰.X i
      chart := Iso.refl _ }
  let ai : ∀ i, Wi i ⟶ T := fun i => InducedCategory.homMk
    (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map (𝒰.f i) ≫ T.chart.inv)
      (fun _ _ => Iso.refl _) (by intros; exact Subsingleton.elim _ _))
  have hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((Wi i).chart.inv ≫ (ai i).hom.φ ≫ T.chart.hom) =
        (show (Wi i).U = 𝒰.X i from rfl) ▸ (𝒰.f i) := by
    intro i
    have e1 : (Wi i).chart.inv ≫ (ai i).hom.φ ≫ T.chart.hom =
        AlgSpace.ofScheme.map (𝒰.f i) := by
      show (𝟙 _) ≫ (AlgSpace.ofScheme.map (𝒰.f i) ≫ T.chart.inv) ≫ T.chart.hom = _
      simp [Category.assoc]
    rw [e1]
    show AlgSpace.ofScheme.preimage (AlgSpace.ofScheme.map (𝒰.f i)) = 𝒰.f i
    apply AlgSpace.ofScheme.map_injective
    rw [AlgSpace.ofScheme.map_preimage]
  have hcover := etaleRealizationCover_coversTop X T 𝒰 Wi ai (fun i => rfl) hpre
  have hmem := hcover (Over.mk (𝟙 T))
  rw [GrothendieckTopology.mem_over_iff] at hmem
  refine (schemeObjectSite S).superset_covering ?_ hmem
  intro Z f hf
  rw [Sieve.overEquiv_iff] at hf
  rw [Sieve.mem_ofObjects_iff] at hf ⊢
  obtain ⟨p, ⟨hp⟩⟩ := hf
  refine ⟨⟨Wi p.1, ?_⟩, ⟨hp.left ≫ p.2.2.left⟩⟩
  exact (show IsAffine (𝒰.X p.1) from inferInstance)

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

lemma isFiniteType_of_counit_isIso_associatedSheaf
    {D : Type v} [SmallCategory D] {K : GrothendieckTopology D}
    (R : Sheaf K RingCat.{v}) {T : D} (hT : IsTerminal T)
    [HasSheafify K AddCommGrpCat.{v}] [K.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (M : SheafOfModules.{v} R)
    (hIso : IsIso ((associatedSheafAdjunction R hT).counit.app M))
    (hfin : Module.Finite (R.obj.obj (op T)) (M.val.obj (op T))) :
    M.IsFiniteType := by
  letI : Module.Finite _ _ := hfin
  have hAssoc : SheafOfModules.IsFiniteType.{v, v, v}
      ((associatedSheafFunctor R hT).obj (M.val.obj (op T))) :=
    isFiniteType_associatedSheafFunctor_of_moduleFinite R hT _
  let e : ((SheafOfModules.evaluation R (op T)) ⋙
      associatedSheafFunctor R hT).obj M ≅ M :=
    asIso ((associatedSheafAdjunction R hT).counit.app M)
  letI : (((SheafOfModules.evaluation R (op T)) ⋙
      associatedSheafFunctor R hT).obj M).IsFiniteType := hAssoc
  exact SheafOfModules.IsFiniteType.of_iso e

lemma etaleModuleRealization_over_affine_isFiniteType
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (hNft : SheafOfModules.IsFiniteType.{u, u, u} N)
    (W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hW : IsAffine W.U) :
    ((etaleModuleRealization X Z g N hN).over W).IsFiniteType := by
  classical
  let R_sheaf : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1} :=
    ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
  let M := etaleModuleRealization X Z g N hN
  exact isFiniteType_of_counit_isIso_associatedSheaf (R_sheaf.over W) Over.mkIdTerminal
    (M.over W) (etaleModuleRealizationOverAffineCounitIsIso X Z g N hN W hW)
    (moduleFinite_terminal_over_affine X Z g N hN hNft W hW)

lemma etaleModuleRealization_isFiniteType
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (hNft : SheafOfModules.IsFiniteType.{u, u, u} N) :
    SheafOfModules.IsFiniteType.{u + 1, u + 1, u + 1}
      (etaleModuleRealization X Z g N hN) := by
  classical
  letI : ∀ A : {A : InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) //
      IsAffine A.U}, ((etaleModuleRealization X Z g N hN).over A.1).IsFiniteType :=
    fun A => etaleModuleRealization_over_affine_isFiniteType X Z g N hN hNft A.1 A.2
  exact SheafOfModules.IsFiniteType.of_coversTop
    (M := etaleModuleRealization X Z g N hN)
    (J := schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
    (R := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
      Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1}))
    (fun A : {A : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) //
        IsAffine A.U} => A.1) (coversTop_affineChartObjects X)

end HodgeAtoms.Stack

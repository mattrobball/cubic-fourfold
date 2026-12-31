module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.CategoryTheory.Monoidal.Closed.Naturality
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.paste
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.BaseChangePastingOnRingedTopoi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullbackId.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemePullbackDualComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.totalLeftDerivedShiftIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullbackId
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeNodalCoefficientBaseChangeShifted
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeTraceCoefficientComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeTraceVectorBundleDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.schemeNodalTraceBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.TorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Duality.ProjectiveSpace.DualizingTwistChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeNodalTraceDualityBaseChange

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedPullbackStructureSheafIso)

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.instHasLeftDerivedFunctorHomologicalComplexIntModulesUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))


local notation "R[" f "]" => Stacks.Duality.derivedPushforward f






/-- Dualizing line of the underlying nodal morphism. The provider's base scheme
parameters are definitionally irrelevant to the line. -/
local notation "ω[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

local notation "single[" X "]" => DerivedCategory.singleFunctor (Scheme.Modules X) 0

/-- The coefficient sheaf used in relative duality. -/
local notation "W[" f ", " V "]" => SheafOfModules.dual V ⊗ ω[f]



/-- Symmetry of that derived tensor. -/
@[instance_reducible]
noncomputable def schemeDerivedSymmetric (S : Scheme.{0}) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    SymmetricCategory (DerivedCategory S.Modules) :=
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
    HasDerivedCategory.standard _
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  derived_symmetric_monoidal_tensor S.sheaf











/-- Transport the provider’s canonical trace-induced morphism along the
coefficient comparison and the pushforward shift isomorphism. -/
noncomputable def schemeTraceDualityMorphism
    {C S : Scheme.{0}} (f : C ⟶ S) [PrestableFamily f]
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V)
    (tr : R[f].obj ((DerivedCategory.singleFunctor C.Modules (-1)).obj ω[f]) ⟶
      derivedStructureSheaf S) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    (R[f].obj ((single[C]).obj W[f, V]))⟦(1 : ℤ)⟧ ⟶
      (ihom (R[f].obj ((single[C]).obj V))).obj (derivedStructureSheaf S) := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  let ω := ω[f]
  let hω := schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
  let hω' := ((InvertibleSheaf.toFiniteLocallyFree C).obj ⟨ω, hω⟩).property
  let T := (single[C]).obj W[f, V]
  exact (R[f].commShiftIso (1 : ℤ)).inv.app T ≫
    R[f].map (schemeTraceCoefficientComparison V ω hV hω') ≫
      schemeTraceVectorBundleDualityMorphism f V ω tr



/- The tensor and unit comparisons are separate localization steps. -/

private theorem schemeDerivedPullback_comp_id
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.derivedPullbackComp f (𝟙 Y)).hom ≫
        (eqToIso (congrArg (fun j : X ⟶ Y => L[j]) (Category.comp_id f))).hom =
      Functor.whiskerRight (schemeDerivedPullbackId Y).hom L[f] := by
  have hCongr : ∀ {A B : Scheme.{0}} {u v : A ⟶ B} (p : u = v)
      (K : CochainComplex B.Modules ℤ),
      (eqToIso (congrArg (fun j : A ⟶ B => L[j]) p)).hom.app (DerivedCategory.Q.obj K) ≫
          α[v].app K =
        α[u].app K ≫ DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (Scheme.Modules.pullbackCongr p)
            (ComplexShape.up ℤ)).hom.app K) := by
    intro A B u v p K
    subst p
    have hid : ((NatIso.mapHomologicalComplex (Scheme.Modules.pullbackCongr (rfl : u = u))
        (ComplexShape.up ℤ)).hom.app K) = 𝟙 _ := by
      ext n
      simp [Scheme.Modules.pullbackCongr]
    simp [hid]
  have hComp : ∀ (K : CochainComplex Y.Modules ℤ),
      (Scheme.Modules.derivedPullbackComp f (𝟙 Y)).hom.app (DerivedCategory.Q.obj K) ≫
          α[f ≫ 𝟙 Y].app K =
        L[f].map (α[𝟙 Y].app K) ≫
          α[f].app (((Scheme.Modules.pullback (𝟙 Y)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp f (𝟙 Y))
              (ComplexShape.up ℤ)).hom.app K) := by
    intro K
    simp [Scheme.Modules.derivedPullbackComp, Scheme.Modules.derivedPullbackCompComparison]
  apply Functor.leftDerived_ext L[f] α[f]
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Category.assoc]
  rw [hCongr (Category.comp_id f) K, reassoc_of% (hComp K),
    schemeDerivedPullbackId_hom_app_Q Y K, Functor.map_comp_assoc]
  have hnatα := α[f].naturality
    (((NatIso.mapHomologicalComplex (Scheme.Modules.pullbackId Y) (ComplexShape.up ℤ)) ≪≫
      Functor.mapHomologicalComplexIdIso Y.Modules (ComplexShape.up ℤ)).hom.app K)
  dsimp only [Functor.comp_map, Functor.id_obj] at hnatα
  rw [hnatα, ← Functor.map_comp]
  congr 2
  congr 1
  apply HomologicalComplex.hom_ext
  intro n
  simpa using Scheme.Modules.pullbackComp_id_hom f (K.X n)

private theorem schemeDerivedPullback_id_comp
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.derivedPullbackComp (𝟙 X) f).hom ≫
        (eqToIso (congrArg (fun j : X ⟶ Y => L[j]) (Category.id_comp f))).hom =
      Functor.whiskerLeft L[f] (schemeDerivedPullbackId X).hom := by
  have hCongr : ∀ {A B : Scheme.{0}} {u v : A ⟶ B} (p : u = v)
      (K : CochainComplex B.Modules ℤ),
      (eqToIso (congrArg (fun j : A ⟶ B => L[j]) p)).hom.app (DerivedCategory.Q.obj K) ≫
          α[v].app K =
        α[u].app K ≫ DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (Scheme.Modules.pullbackCongr p)
            (ComplexShape.up ℤ)).hom.app K) := by
    intro A B u v p K
    subst p
    have hid : ((NatIso.mapHomologicalComplex (Scheme.Modules.pullbackCongr (rfl : u = u))
        (ComplexShape.up ℤ)).hom.app K) = 𝟙 _ := by
      ext n
      simp [Scheme.Modules.pullbackCongr]
    simp [hid]
  have hComp : ∀ (K : CochainComplex Y.Modules ℤ),
      (Scheme.Modules.derivedPullbackComp (𝟙 X) f).hom.app (DerivedCategory.Q.obj K) ≫
          α[𝟙 X ≫ f].app K =
        L[𝟙 X].map (α[f].app K) ≫
          α[𝟙 X].app (((Scheme.Modules.pullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp (𝟙 X) f)
              (ComplexShape.up ℤ)).hom.app K) := by
    intro K
    simp [Scheme.Modules.derivedPullbackComp, Scheme.Modules.derivedPullbackCompComparison]
  apply Functor.leftDerived_ext L[f] α[f]
    (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ))
  ext K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_obj, Category.assoc]
  rw [hCongr (Category.id_comp f) K, reassoc_of% (hComp K)]
  have hnat := ((schemeDerivedPullbackId X).hom.naturality (α[f].app K)).symm
  dsimp only [Functor.id_map, Functor.comp_obj] at hnat
  rw [hnat, schemeDerivedPullbackId_hom_app_Q X _]
  simp only [← Functor.map_comp]
  congr 2
  congr 1
  apply HomologicalComplex.hom_ext
  intro n
  have hru := Scheme.Modules.pseudofunctor_right_unitality_app f (K.X n)
  apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 X) f).inv.app (K.X n))).1
  simpa [Scheme.Modules.pullbackCongr, Category.assoc] using hru.symm

private theorem schemeDerivedSheafBaseChange_naturality
    {C S C' S' : Scheme.{0}} (f : C ⟶ S) (f' : C' ⟶ S') (g : S' ⟶ S) (g' : C' ⟶ C)
    (w : g' ≫ f = f' ≫ g) {W Z : C.Modules} (φ : W ⟶ Z) :
    L[g].map (R[f].map ((single[C]).map φ)) ≫
        schemeDerivedSheafBaseChange f f' g g' w Z =
      schemeDerivedSheafBaseChange f f' g g' w W ≫
        R[f'].map ((single[C']).map ((Scheme.Modules.pullback g').map φ)) := by
  dsimp only [schemeDerivedSheafBaseChange]
  have h1 := (Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).naturality
    ((single[C]).map φ)
  dsimp only [Functor.comp_map] at h1
  rw [reassoc_of% h1, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  dsimp only [schemeDegreeZeroPullbackComparison, derivedSingleCochainComparison]
  have hnat1 := (DerivedCategory.singleFunctorIsoCompQ C.Modules 0).hom.naturality φ
  have hnat2 := α[g'].naturality ((CochainComplex.singleFunctor C.Modules 0).map φ)
  have hnat3 := (HomologicalComplex.singleMapHomologicalComplex
    (Scheme.Modules.pullback g') (ComplexShape.up ℤ) 0).hom.naturality φ
  have hnat4 := (DerivedCategory.singleFunctorIsoCompQ C'.Modules 0).inv.naturality
    ((Scheme.Modules.pullback g').map φ)
  dsimp only [Functor.comp_map] at hnat1 hnat2 hnat3 hnat4
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hnat1, Functor.map_comp_assoc, reassoc_of% hnat2,
    ← Functor.map_comp_assoc, hnat3, Functor.map_comp_assoc, hnat4]

private theorem schemeDegreeZeroPullbackComparison_comp
    {C C' C'' : Scheme.{0}} (g' : C' ⟶ C) (h' : C'' ⟶ C') (M : C.Modules) :
    (Scheme.Modules.derivedPullbackComp h' g').inv.app ((single[C]).obj M) ≫
        L[h'].map (schemeDegreeZeroPullbackComparison g' M) ≫
        schemeDegreeZeroPullbackComparison h' ((Scheme.Modules.pullback g').obj M) ≫
        (single[C'']).map ((Scheme.Modules.pullbackComp h' g').hom.app M) =
      schemeDegreeZeroPullbackComparison (h' ≫ g') M := by
  have hComp : ∀ K : CochainComplex C.Modules ℤ,
      (Scheme.Modules.derivedPullbackComp h' g').hom.app (DerivedCategory.Q.obj K) ≫
          α[h' ≫ g'].app K =
        L[h'].map (α[g'].app K) ≫
          α[h'].app (((Scheme.Modules.pullback g').mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K) ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp h' g')
              (ComplexShape.up ℤ)).hom.app K) := by
    intro K
    simp [Scheme.Modules.derivedPullbackComp, Scheme.Modules.derivedPullbackCompComparison]
  have hFinal :
      ((Scheme.Modules.pullback h').mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback g')
            (ComplexShape.up ℤ) 0).hom.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback h')
          (ComplexShape.up ℤ) 0).hom.app ((Scheme.Modules.pullback g').obj M) ≫
        (HomologicalComplex.single C''.Modules (ComplexShape.up ℤ) 0).map
          ((Scheme.Modules.pullbackComp h' g').hom.app M) =
      (Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp h' g')
          (ComplexShape.up ℤ)).hom.app ((CochainComplex.singleFunctor C.Modules 0).obj M) ≫
        (HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback (h' ≫ g'))
          (ComplexShape.up ℤ) 0).hom.app M := by
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst hn
      have hnatE := (Scheme.Modules.pullbackComp h' g').hom.naturality
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnatE
      have hcancelPg :
          (Scheme.Modules.pullback h').map
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                ((Scheme.Modules.pullback g').obj M)).inv ≫
            (Scheme.Modules.pullback h').map
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
                ((Scheme.Modules.pullback g').obj M)).hom = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      have hcancelSelf :
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              ((Scheme.Modules.pullback h').obj
                ((Scheme.Modules.pullback g').obj M))).inv ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              ((Scheme.Modules.pullback h').obj
                ((Scheme.Modules.pullback g').obj M))).hom = 𝟙 _ :=
        Iso.inv_hom_id _
      simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        Functor.mapHomologicalComplexCompIso_hom_app_f,
        HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc]
      rw [reassoc_of% hcancelPg, reassoc_of% hcancelSelf,
        ← reassoc_of% hnatE]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n hn).eq_of_tgt _ _
  have hFinalQ := congrArg DerivedCategory.Q.map hFinal
  simp only [Functor.map_comp] at hFinalQ
  have hcancelS :
      L[h'].map ((DerivedCategory.singleFunctorIsoCompQ C'.Modules 0).inv.app
          ((Scheme.Modules.pullback g').obj M)) ≫
        L[h'].map ((DerivedCategory.singleFunctorIsoCompQ C'.Modules 0).hom.app
          ((Scheme.Modules.pullback g').obj M)) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have hnatΦ := ((Scheme.Modules.derivedPullbackComp h' g').hom.naturality
    ((DerivedCategory.singleFunctorIsoCompQ C.Modules 0).hom.app M)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatΦ
  have hnatα := (α[h'].naturality
    ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback g')
      (ComplexShape.up ℤ) 0).hom.app M)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatα
  have hnatS := ((DerivedCategory.singleFunctorIsoCompQ C''.Modules 0).inv.naturality
    ((Scheme.Modules.pullbackComp h' g').hom.app M)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatS
  rw [← cancel_epi ((Scheme.Modules.derivedPullbackComp h' g').hom.app ((single[C]).obj M))]
  dsimp only [schemeDegreeZeroPullbackComparison, derivedSingleCochainComparison]
  rw [Iso.hom_inv_id_app_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hcancelS, reassoc_of% hnatΦ, reassoc_of% (hComp _),
    ← reassoc_of% hnatα, hnatS, reassoc_of% hFinalQ]

/-- Abstract paste of two base-change mates at an object, followed by the
degree-zero comparison algebra: naturality of the second mate at the first
comparison and the comparison triple identity. -/
private theorem matePasteApp_of_cell_eq
    {A B C D E F : Type*} [Category A] [Category B] [Category C] [Category D]
    [Category E] [Category F]
    {G₁ : A ⥤ C} {G₂ : C ⥤ E} {H₁ : B ⥤ D} {H₂ : D ⥤ F}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} {L₃ : E ⥤ F} {R₃ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)
    {G : A ⥤ E} {H : B ⥤ F}
    (α : G₁ ⋙ L₂ ⟶ L₁ ⋙ H₁) (β : G₂ ⋙ L₃ ⟶ L₂ ⋙ H₂)
    (u : G ⟶ G₁ ⋙ G₂) (v : H₁ ⋙ H₂ ⟶ H) (γ : G ⋙ L₃ ⟶ L₁ ⋙ H)
    (b₁ : R₁ ⋙ G₁ ⟶ H₁ ⋙ R₂) (b₂ : R₂ ⋙ G₂ ⟶ H₂ ⋙ R₃) (b₁₂ : R₁ ⋙ G ⟶ H ⋙ R₃)
    (hb₁ : b₁ = CategoryTheory.mateEquiv adj₁ adj₂ α)
    (hb₂ : b₂ = CategoryTheory.mateEquiv adj₂ adj₃ β)
    (hb₁₂ : b₁₂ = CategoryTheory.mateEquiv adj₁ adj₃ γ)
    (hCell : Functor.whiskerRight u L₃ ≫
      ((Functor.whiskerLeft G₁ β ≫ Functor.whiskerRight α H₂) ≫
        Functor.whiskerLeft L₁ v) = γ)
    (K : B) (s' : D) (s'' : F) (sp : F)
    (comp1 : H₁.obj K ⟶ s') (comp2 : H₂.obj s' ⟶ s'') (comp12 : H.obj K ⟶ sp)
    (pm : s'' ⟶ sp)
    (sb1 : G₁.obj (R₁.obj K) ⟶ R₂.obj s')
    (sb2 : G₂.obj (R₂.obj s') ⟶ R₃.obj s'')
    (sb12 : G.obj (R₁.obj K) ⟶ R₃.obj sp)
    (hsb1 : sb1 = b₁.app K ≫ R₂.map comp1)
    (hsb2 : sb2 = b₂.app s' ≫ R₃.map comp2)
    (hsb12 : sb12 = b₁₂.app K ≫ R₃.map comp12)
    (hnat : G₂.map (R₂.map comp1) ≫ b₂.app s' =
      b₂.app (H₁.obj K) ≫ R₃.map (H₂.map comp1))
    (hTriple : H₂.map comp1 ≫ comp2 ≫ pm = v.app K ≫ comp12) :
    u.app (R₁.obj K) ≫ G₂.map sb1 ≫ sb2 ≫ R₃.map pm = sb12 := by
  have hBare : u.app (R₁.obj K) ≫ G₂.map (b₁.app K) ≫ b₂.app (H₁.obj K) ≫
      R₃.map (v.app K) = b₁₂.app K := by
    rw [hb₁, hb₂, hb₁₂]
    have h := congr_app (Stacks.AlgebraicGeometry.mateEquiv_vpaste adj₁ adj₂ adj₃ α β u v) K
    rw [hCell] at h
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.comp_obj, Category.assoc] at h
    exact h.symm
  rw [hsb1, hsb2, hsb12, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hnat, ← Functor.map_comp_assoc, ← Functor.map_comp]
  simp only [Category.assoc]
  rw [hTriple, Functor.map_comp, reassoc_of% hBare]


private theorem schemeDerivedSheafBaseChange_paste
    {S C S' C' S'' C'' : Scheme.{0}}
    (f : C ⟶ S) (f' : C' ⟶ S') (f'' : C'' ⟶ S'')
    (g : S' ⟶ S) (g' : C' ⟶ C) (h : S'' ⟶ S') (h' : C'' ⟶ C')
    (w : g' ≫ f = f' ≫ g) (w' : h' ≫ f' = f'' ≫ h) (M : C.Modules) :
    let w'' : (h' ≫ g') ≫ f = f'' ≫ (h ≫ g) := by
      rw [Category.assoc, w, ← Category.assoc, w', Category.assoc]
    (Scheme.Modules.derivedPullbackComp h g).inv.app (R[f].obj ((single[C]).obj M)) ≫
        L[h].map (schemeDerivedSheafBaseChange f f' g g' w M) ≫
        schemeDerivedSheafBaseChange f' f'' h h' w' ((Scheme.Modules.pullback g').obj M) ≫
        R[f''].map ((single[C'']).map ((Scheme.Modules.pullbackComp h' g').hom.app M)) =
      schemeDerivedSheafBaseChange f f'' (h ≫ g) (h' ≫ g') w'' M := by
  intro w''
  have hBare :
      (Scheme.Modules.derivedPullbackComp h g).inv.app
          (R[f].obj ((single[C]).obj M)) ≫
        L[h].map ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).app
          ((single[C]).obj M)) ≫
        (Scheme.Modules.derivedPushforwardBaseChange f' f'' h h' ⟨w'⟩).app
          (L[g'].obj ((single[C]).obj M)) ≫
        R[f''].map ((Scheme.Modules.derivedPullbackComp h' g').hom.app
          ((single[C]).obj M)) =
      (Scheme.Modules.derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g')
        ⟨w''⟩).app ((single[C]).obj M) :=
    Scheme.Modules.derivedPushforwardBaseChange_paste f f' f'' g g' h h' w w' w''
      ((single[C]).obj M)
  have hTriple :
      L[h'].map (schemeDegreeZeroPullbackComparison g' M) ≫
          schemeDegreeZeroPullbackComparison h' ((Scheme.Modules.pullback g').obj M) ≫
          (single[C'']).map ((Scheme.Modules.pullbackComp h' g').hom.app M) =
        (Scheme.Modules.derivedPullbackComp h' g').hom.app ((single[C]).obj M) ≫
          schemeDegreeZeroPullbackComparison (h' ≫ g') M := by
    rw [← schemeDegreeZeroPullbackComparison_comp g' h' M]
    simp only [Iso.hom_inv_id_app_assoc]
  have hnat2 := (Scheme.Modules.derivedPushforwardBaseChange f' f'' h h'
    ⟨w'⟩).naturality (schemeDegreeZeroPullbackComparison g' M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat2
  have hGen : ∀ (Rf : DerivedCategory C.Modules ⥤ DerivedCategory S.Modules)
      (Lg : DerivedCategory S.Modules ⥤ DerivedCategory S'.Modules)
      (Lh : DerivedCategory S'.Modules ⥤ DerivedCategory S''.Modules)
      (Lgb : DerivedCategory S.Modules ⥤ DerivedCategory S''.Modules)
      (Lg' : DerivedCategory C.Modules ⥤ DerivedCategory C'.Modules)
      (Lh' : DerivedCategory C'.Modules ⥤ DerivedCategory C''.Modules)
      (Lgc : DerivedCategory C.Modules ⥤ DerivedCategory C''.Modules)
      (Rf' : DerivedCategory C'.Modules ⥤ DerivedCategory S'.Modules)
      (Rf'' : DerivedCategory C''.Modules ⥤ DerivedCategory S''.Modules)
      (s : DerivedCategory C.Modules) (s' : DerivedCategory C'.Modules)
      (s'' : DerivedCategory C''.Modules) (sp : DerivedCategory C''.Modules)
      (comp1 : Lg'.obj s ⟶ s') (comp2 : Lh'.obj s' ⟶ s'')
      (comp12 : Lgc.obj s ⟶ sp) (pm : s'' ⟶ sp)
      (hc : Lh'.obj (Lg'.obj s) ⟶ Lgc.obj s)
      (b1 : Lg.obj (Rf.obj s) ⟶ Rf'.obj (Lg'.obj s))
      (b2s : Lh.obj (Rf'.obj s') ⟶ Rf''.obj (Lh'.obj s'))
      (b2l : Lh.obj (Rf'.obj (Lg'.obj s)) ⟶ Rf''.obj (Lh'.obj (Lg'.obj s)))
      (bcomp : Lgb.obj (Rf.obj s) ⟶ Rf''.obj (Lgc.obj s))
      (sb1 : Lg.obj (Rf.obj s) ⟶ Rf'.obj s')
      (sb2 : Lh.obj (Rf'.obj s') ⟶ Rf''.obj s'')
      (sb12 : Lgb.obj (Rf.obj s) ⟶ Rf''.obj sp)
      (u0 : Lgb.obj (Rf.obj s) ⟶ Lh.obj (Lg.obj (Rf.obj s)))
      (hsb1 : sb1 = b1 ≫ Rf'.map comp1) (hsb2 : sb2 = b2s ≫ Rf''.map comp2)
      (hsb12 : sb12 = bcomp ≫ Rf''.map comp12)
      (hnat : Lh.map (Rf'.map comp1) ≫ b2s = b2l ≫ Rf''.map (Lh'.map comp1))
      (hTriple : Lh'.map comp1 ≫ comp2 ≫ pm = hc ≫ comp12)
      (hBare : u0 ≫ Lh.map b1 ≫ b2l ≫ Rf''.map hc = bcomp),
      u0 ≫ Lh.map sb1 ≫ sb2 ≫ Rf''.map pm = sb12 := by
    intro Rf Lg Lh Lgb Lg' Lh' Lgc Rf' Rf'' s s' s'' sp comp1 comp2 comp12 pm hc
      b1 b2s b2l bcomp sb1 sb2 sb12 u0 hsb1 hsb2 hsb12 hnat hTriple hBare
    rw [hsb1, hsb2, hsb12, Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% hnat, ← Functor.map_comp_assoc, ← Functor.map_comp]
    simp only [Category.assoc]
    rw [hTriple, Functor.map_comp, reassoc_of% hBare]
  exact hGen R[f] L[g] L[h] L[h ≫ g] L[g'] L[h'] L[h' ≫ g'] R[f'] R[f'']
    ((single[C]).obj M)
    ((single[C']).obj ((Scheme.Modules.pullback g').obj M))
    ((single[C'']).obj ((Scheme.Modules.pullback h').obj
      ((Scheme.Modules.pullback g').obj M)))
    ((single[C'']).obj ((Scheme.Modules.pullback (h' ≫ g')).obj M))
    (schemeDegreeZeroPullbackComparison g' M)
    (schemeDegreeZeroPullbackComparison h' ((Scheme.Modules.pullback g').obj M))
    (schemeDegreeZeroPullbackComparison (h' ≫ g') M)
    ((single[C'']).map ((Scheme.Modules.pullbackComp h' g').hom.app M))
    ((Scheme.Modules.derivedPullbackComp h' g').hom.app ((single[C]).obj M))
    ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨w⟩).app
      ((single[C]).obj M))
    ((Scheme.Modules.derivedPushforwardBaseChange f' f'' h h' ⟨w'⟩).app
      ((single[C']).obj ((Scheme.Modules.pullback g').obj M)))
    ((Scheme.Modules.derivedPushforwardBaseChange f' f'' h h' ⟨w'⟩).app
      (L[g'].obj ((single[C]).obj M)))
    ((Scheme.Modules.derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g')
      ⟨w''⟩).app ((single[C]).obj M))
    (schemeDerivedSheafBaseChange f f' g g' w M)
    (schemeDerivedSheafBaseChange f' f'' h h' w' ((Scheme.Modules.pullback g').obj M))
    (schemeDerivedSheafBaseChange f f'' (h ≫ g) (h' ≫ g') w'' M)
    ((Scheme.Modules.derivedPullbackComp h g).inv.app (R[f].obj ((single[C]).obj M)))
    rfl rfl rfl hnat2 hTriple hBare

private theorem schemeDerivedSheafBaseChange_id
    {S C : Scheme.{0}} (f : C ⟶ S) (M : C.Modules) :
    schemeDerivedSheafBaseChange f f (𝟙 S) (𝟙 C) (IsPullback.id_horiz f).w M ≫
        R[f].map ((single[C]).map ((Scheme.Modules.pullbackId C).hom.app M)) =
      (schemeDerivedPullbackId S).hom.app (R[f].obj ((single[C]).obj M)) := by
  have hMateId : ∀ (K : DerivedCategory C.Modules),
      (Scheme.Modules.derivedPushforwardBaseChange f f (𝟙 S) (𝟙 C)
          ⟨(IsPullback.id_horiz f).w⟩).app K ≫
          R[f].map ((schemeDerivedPullbackId C).hom.app K) =
        (schemeDerivedPullbackId S).hom.app (R[f].obj K) := by
    intro K
    apply ((Scheme.Modules.derivedAdjunction f).homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    dsimp only [Functor.id_obj]
    have hcnat := (Scheme.Modules.derivedAdjunction f).counit.naturality
      ((schemeDerivedPullbackId C).hom.app K)
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hcnat
    rw [hcnat]
    have hmc := mateEquiv_counit (Scheme.Modules.derivedAdjunction f)
      (Scheme.Modules.derivedAdjunction f)
      (Scheme.Modules.derivedPullbackSquareIso f f (𝟙 S) (𝟙 C) ⟨(IsPullback.id_horiz f).w⟩).hom K
    dsimp only [Functor.comp_obj, Functor.comp_map] at hmc
    rw [Scheme.Modules.derivedPushforwardBaseChange_eq_mate, reassoc_of% hmc]
    have hnatId := (schemeDerivedPullbackId C).hom.naturality
      ((Scheme.Modules.derivedAdjunction f).counit.app K)
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj] at hnatId
    rw [hnatId]
    have hL := congrArg (fun τ => τ.app (R[f].obj K)) (schemeDerivedPullback_comp_id f)
    have hR := congrArg (fun τ => τ.app (R[f].obj K)) (schemeDerivedPullback_id_comp f)
    dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj] at hL hR
    have hSq : (Scheme.Modules.derivedPullbackSquareIso f f (𝟙 S) (𝟙 C)
        ⟨(IsPullback.id_horiz f).w⟩).hom.app (R[f].obj K) ≫
        (schemeDerivedPullbackId C).hom.app (L[f].obj (R[f].obj K)) =
      L[f].map ((schemeDerivedPullbackId S).hom.app (R[f].obj K)) := by
      dsimp only [Scheme.Modules.derivedPullbackSquareIso, Iso.trans_hom, Iso.symm_hom,
        NatTrans.comp_app]
      rw [Category.assoc, Category.assoc, ← hR, Iso.inv_hom_id_app_assoc]
      have heq : (eqToIso (congrArg (fun j : C ⟶ S => L[j])
          (IsPullback.id_horiz f).w.symm)).hom.app (R[f].obj K) ≫
          (eqToIso (congrArg (fun j : C ⟶ S => L[j]) (Category.id_comp f))).hom.app (R[f].obj K) =
        (eqToIso (congrArg (fun j : C ⟶ S => L[j]) (Category.comp_id f))).hom.app (R[f].obj K) := by
        simp
      erw [heq]
      exact hL
    rw [reassoc_of% hSq]
  have hDeg0Id :
      schemeDegreeZeroPullbackComparison (𝟙 C) M ≫
          (single[C]).map ((Scheme.Modules.pullbackId C).hom.app M) =
        (schemeDerivedPullbackId C).hom.app ((single[C]).obj M) := by
    dsimp only [schemeDegreeZeroPullbackComparison, derivedSingleCochainComparison]
    have hnat := (schemeDerivedPullbackId C).hom.naturality
      ((DerivedCategory.singleFunctorIsoCompQ C.Modules 0).hom.app M)
    dsimp only [Functor.id_map, Functor.comp_obj] at hnat
    have hnatInv := ((DerivedCategory.singleFunctorIsoCompQ C.Modules 0).inv.naturality
      ((Scheme.Modules.pullbackId C).hom.app M)).symm
    dsimp only [Functor.comp_map, Functor.id_obj] at hnatInv
    simp only [Category.assoc]
    rw [hnatInv]
    rw [← cancel_mono ((DerivedCategory.singleFunctorIsoCompQ C.Modules 0).hom.app M)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [← hnat, schemeDerivedPullbackId_hom_app_Q C _, ← Functor.map_comp]
    congr 2
    congr 1
    apply HomologicalComplex.hom_ext
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [HomologicalComplex.comp_f, Iso.trans_hom, NatTrans.comp_app,
        NatIso.mapHomologicalComplex_hom_app_f, Functor.mapHomologicalComplexIdIso_hom_app_f,
        HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.assoc]
      change (Scheme.Modules.pullback (𝟙 C)).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).inv ≫
          ((HomologicalComplex.single C.Modules (ComplexShape.up ℤ) 0).map
            ((Scheme.Modules.pullbackId C).hom.app M)).f 0 =
        (Scheme.Modules.pullbackId C).hom.app
            (((HomologicalComplex.single C.Modules (ComplexShape.up ℤ) 0).obj M).X 0) ≫ 𝟙 _
      rw [HomologicalComplex.single_map_f_self, Iso.inv_hom_id_assoc, Category.comp_id]
      have hnat := (Scheme.Modules.pullbackId C).hom.naturality
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
      dsimp only [Functor.id_map] at hnat
      rw [reassoc_of% hnat]
      erw [Iso.hom_inv_id, Category.comp_id]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n hn).eq_of_tgt _ _
  dsimp only [schemeDerivedSheafBaseChange]
  rw [Category.assoc, ← Functor.map_comp, hDeg0Id]
  exact hMateId ((single[C]).obj M)

private theorem schemeCoefficientPullback_paste
    {C C' C'' : Scheme.{0}} (g' : C' ⟶ C) (h' : C'' ⟶ C')
    (V : C.Modules) [V.IsQuasicoherent]
    (ω : C.Modules) (ω' : C'.Modules) (ω'' : C''.Modules)
    (b₁ : (Scheme.Modules.pullback g').obj ω ⟶ ω')
    (b₂ : (Scheme.Modules.pullback h').obj ω' ⟶ ω'')
    (b₁₂ : (Scheme.Modules.pullback (h' ≫ g')).obj ω ⟶ ω'')
    (hb : b₁₂ = (Scheme.Modules.pullbackComp h' g').inv.app ω ≫
      (Scheme.Modules.pullback h').map b₁ ≫ b₂) :
    let e := (Scheme.Modules.pullbackComp h' g').app V
    let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules)) ⊗ₘ 𝟙 ω''
    (Scheme.Modules.pullbackComp h' g').inv.app (SheafOfModules.dual V ⊗ ω) ≫
        (Scheme.Modules.pullback h').map (schemeCoefficientPullback g' V ω ω' b₁) ≫
        schemeCoefficientPullback h' ((Scheme.Modules.pullback g').obj V) ω' ω'' b₂ ≫ d =
      schemeCoefficientPullback (h' ≫ g') V ω ω'' b₁₂ := by
  intro e d
  dsimp only [d]
  rw [schemeCoefficientPullback_def, schemeCoefficientPullback_def, schemeCoefficientPullback_def]
  simp only [Functor.map_comp, Category.assoc]
  erw [← Functor.OplaxMonoidal.δ_natural_assoc (Scheme.Modules.pullback h')]
  have hδ : (Scheme.Modules.pullbackComp h' g').inv.app (SheafOfModules.dual V ⊗ ω) ≫
      (Scheme.Modules.pullback h').map
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g') (SheafOfModules.dual V) ω) ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback h')
        ((Scheme.Modules.pullback g').obj (SheafOfModules.dual V))
        ((Scheme.Modules.pullback g').obj ω) =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (h' ≫ g')) (SheafOfModules.dual V) ω ≫
        ((Scheme.Modules.pullbackComp h' g').inv.app (SheafOfModules.dual V) ⊗ₘ
          (Scheme.Modules.pullbackComp h' g').inv.app ω) := by
    have : NatTrans.IsMonoidal (Scheme.Modules.pullbackComp h' g').hom :=
      Scheme.Modules.isMonoidal_pullbackComp_hom h' g'
    have hmon := NatTrans.IsMonoidal.δ_comp_tensorHom_app
      (Scheme.Modules.pullbackComp h' g').hom (SheafOfModules.dual V) ω
    rw [Functor.OplaxMonoidal.comp_δ] at hmon
    apply (cancel_epi ((Scheme.Modules.pullbackComp h' g').hom.app (SheafOfModules.dual V ⊗ ω))).1
    apply (cancel_mono ((Scheme.Modules.pullbackComp h' g').hom.app (SheafOfModules.dual V) ⊗ₘ
      (Scheme.Modules.pullbackComp h' g').hom.app ω)).1
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, tensorHom_comp_tensorHom,
      Iso.inv_hom_id_app, id_tensorHom_id, Category.comp_id]
    exact hmon
  rw [reassoc_of% hδ]
  congr 1
  have hL :
      ((Scheme.Modules.pullbackComp h' g').inv.app (SheafOfModules.dual V) ⊗ₘ
          (Scheme.Modules.pullbackComp h' g').inv.app ω) ≫
        ((Scheme.Modules.pullback h').map (schemePullbackDualComparison g' V) ⊗ₘ
          (Scheme.Modules.pullback h').map b₁) ≫
        (schemePullbackDualComparison h' ((Scheme.Modules.pullback g').obj V) ⊗ₘ b₂) ≫
        ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules) ⊗ₘ 𝟙 ω'') =
      ((Scheme.Modules.pullbackComp h' g').inv.app (SheafOfModules.dual V) ≫
          (Scheme.Modules.pullback h').map (schemePullbackDualComparison g' V) ≫
          schemePullbackDualComparison h' ((Scheme.Modules.pullback g').obj V) ≫
          (MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules)) ⊗ₘ
        ((Scheme.Modules.pullbackComp h' g').inv.app ω ≫
          (Scheme.Modules.pullback h').map b₁ ≫ b₂ ≫ 𝟙 ω'') := by
    erw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
  erw [hL]
  congr 1
  · rw [schemePullbackDualComparison_def, schemePullbackDualComparison_def,
      schemePullbackDualComparison_def]
    have hdual := Scheme.Hom.pullback_ihomComparison_app_unit_comp h' g' V
    simp only [Category.assoc]
    erw [reassoc_of% hdual]
    change ((Scheme.Modules.pullback (h' ≫ g')).ihomComparison V).app (𝟙_ C.Modules) ≫
        (ihom ((Scheme.Modules.pullback (h' ≫ g')).obj V)).map
          (Scheme.Modules.pullbackObjUnitIso (h' ≫ g')).hom ≫
        (MonoidalClosed.pre e.hom).app (𝟙_ C''.Modules) ≫
        (MonoidalClosed.pre e.inv).app (𝟙_ C''.Modules) = _
    have hpre : (MonoidalClosed.pre e.hom).app (𝟙_ C''.Modules) ≫
        (MonoidalClosed.pre e.inv).app (𝟙_ C''.Modules) = 𝟙 _ := by
      change ((MonoidalClosed.internalHom.map e.hom.op).app (𝟙_ C''.Modules)) ≫
        ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules)) = 𝟙 _
      rw [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, e.inv_hom_id, op_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app]
    erw [hpre, Category.comp_id]
  · rw [Category.comp_id, hb]

private theorem schemeCoefficientPullback_id
    {C : Scheme.{0}} (V : C.Modules) [V.IsQuasicoherent] (ω : C.Modules) :
    let e := (Scheme.Modules.pullbackId C).app V
    let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω
    schemeCoefficientPullback (𝟙 C) V ω ω ((Scheme.Modules.pullbackId C).hom.app ω) ≫ d =
      (Scheme.Modules.pullbackId C).hom.app (SheafOfModules.dual V ⊗ ω) := by
  intro e d
  dsimp only [d]
  rw [schemeCoefficientPullback_def, Category.assoc]
  have hcomp :
      (schemePullbackDualComparison (𝟙 C) V ⊗ₘ (Scheme.Modules.pullbackId C).hom.app ω) ≫
        ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules) ⊗ₘ 𝟙 ω) =
      (schemePullbackDualComparison (𝟙 C) V ≫
          (MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) ⊗ₘ
        ((Scheme.Modules.pullbackId C).hom.app ω ≫ 𝟙 ω) :=
    tensorHom_comp_tensorHom _ _ _ _
  erw [hcomp, Category.comp_id]
  have hdual : schemePullbackDualComparison (𝟙 C) V ≫
      ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) =
      (Scheme.Modules.pullbackId C).hom.app (SheafOfModules.dual V) := by
    rw [schemePullbackDualComparison_def, Scheme.Modules.pullbackObjUnitIso_id C, Category.assoc]
    erw [TauCeti.AlgebraicGeometry.pullback_ihomComparison_id_assoc V (𝟙_ C.Modules)]
    have hpre : (MonoidalClosed.pre e.hom).app (𝟙_ C.Modules) ≫
        ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) = 𝟙 _ := by
      change ((MonoidalClosed.internalHom.map e.hom.op).app (𝟙_ C.Modules)) ≫
        ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) = 𝟙 _
      rw [← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, e.inv_hom_id, op_id,
        CategoryTheory.Functor.map_id, NatTrans.id_app]
    erw [hpre, Category.comp_id]
    rfl
  rw [hdual]
  exact Scheme.Modules.pullback_id_δ C (SheafOfModules.dual V) ω

private theorem totalLeftDerivedShiftIso_comp
    {S S' S'' : Scheme.{0}} (g : S' ⟶ S) (h : S'' ⟶ S') (a : ℤ) (X : DerivedCategory S.Modules) :
    let lShift := fun {A B : Scheme.{0}} (u : A ⟶ B) =>
      totalLeftDerivedShiftIso
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback u) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) a
    (Scheme.Modules.derivedPullbackComp h g).inv.app (X⟦a⟧) ≫
        L[h].map ((lShift g).hom.app X) ≫
        (lShift h).hom.app (L[g].obj X) ≫
        (shiftFunctor (DerivedCategory S''.Modules) a).map
          ((Scheme.Modules.derivedPullbackComp h g).hom.app X) =
      (lShift (h ≫ g)).hom.app X := by
  intro lShift
  suffices hNat :
      Functor.whiskerRight (lShift g).hom L[h] ≫
          (Functor.associator L[g] (shiftFunctor (DerivedCategory S'.Modules) a) L[h]).hom ≫
          Functor.whiskerLeft L[g] (lShift h).hom ≫
          (Functor.associator L[g] L[h] (shiftFunctor (DerivedCategory S''.Modules) a)).inv ≫
          Functor.whiskerRight (Scheme.Modules.derivedPullbackComp h g).hom
            (shiftFunctor (DerivedCategory S''.Modules) a) =
        (Functor.associator (shiftFunctor (DerivedCategory S.Modules) a) L[g] L[h]).hom ≫
          Functor.whiskerLeft (shiftFunctor (DerivedCategory S.Modules) a)
            (Scheme.Modules.derivedPullbackComp h g).hom ≫
          (lShift (h ≫ g)).hom by
    have hX := congrArg (fun τ => τ.app X) hNat
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp] at hX
    rw [← cancel_epi ((Scheme.Modules.derivedPullbackComp h g).hom.app (X⟦a⟧)),
      Iso.hom_inv_id_app_assoc]
    exact hX
  let post : DerivedCategory.Q ⋙ (L[h ≫ g] ⋙ shiftFunctor (DerivedCategory S''.Modules) a) ⟶
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback (h ≫ g)) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) ⋙ shiftFunctor (DerivedCategory S''.Modules) a :=
    (Functor.associator DerivedCategory.Q L[h ≫ g]
        (shiftFunctor (DerivedCategory S''.Modules) a)).inv ≫
      Functor.whiskerRight α[h ≫ g] (shiftFunctor (DerivedCategory S''.Modules) a)
  have : (L[h ≫ g] ⋙ shiftFunctor (DerivedCategory S''.Modules) a).IsLeftDerivedFunctor
      post (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) := inferInstance
  apply Functor.leftDerived_ext (L[h ≫ g] ⋙ shiftFunctor (DerivedCategory S''.Modules) a) post
    (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))
  ext K
  have hComp : ∀ (M : CochainComplex S.Modules ℤ),
      (Scheme.Modules.derivedPullbackComp h g).hom.app (DerivedCategory.Q.obj M) ≫
          α[h ≫ g].app M =
        L[h].map (α[g].app M) ≫
          α[h].app (((Scheme.Modules.pullback g).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M) ≫
          DerivedCategory.Q.map
            ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp h g)
              (ComplexShape.up ℤ)).hom.app M) := by
    intro M
    simp [Scheme.Modules.derivedPullbackComp, Scheme.Modules.derivedPullbackCompComparison]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.assoc, post, Functor.comp_obj]
  rw [← Functor.map_comp (self := shiftFunctor (DerivedCategory S''.Modules) a), hComp K]
  simp only [Functor.map_comp]
  rw [totalLeftDerivedShiftIso_hom_app_L _ _ _ a K]
  have hnatComp := ((Scheme.Modules.derivedPullbackComp h g).hom.naturality
    ((DerivedCategory.Q.commShiftIso a).inv.app K)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatComp
  rw [reassoc_of% hnatComp, reassoc_of% (hComp (K⟦a⟧))]
  have hnatSh := ((lShift h).hom.naturality (α[g].app K)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatSh
  rw [reassoc_of% hnatSh]
  rw [← Functor.map_comp_assoc (F := L[h]), totalLeftDerivedShiftIso_hom_app_L _ _ _ a K]
  simp only [Functor.map_comp, Category.assoc]
  have hnatα := (α[h].naturality
    ((((Scheme.Modules.pullback g).mapHomologicalComplex
      (ComplexShape.up ℤ)).commShiftIso a).hom.app K)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatα
  rw [reassoc_of% (totalLeftDerivedShiftIso_hom_app_L _ _ _ a _)]
  simp only [Functor.commShiftIso_comp_hom_app, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (F := L[h])
      ((DerivedCategory.Q.commShiftIso a).hom.app _)
      ((DerivedCategory.Q.commShiftIso a).inv.app _),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← reassoc_of% hnatα]
  have hnatQ := ((DerivedCategory.Q.commShiftIso a).hom.naturality
    ((Functor.mapHomologicalComplexCompIso (Scheme.Modules.pullbackComp h g)
      (ComplexShape.up ℤ)).hom.app K)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnatQ
  rw [hnatQ]
  simp only [← Functor.map_comp_assoc]
  congr 3
  congr 1
  apply HomologicalComplex.hom_ext
  intro n
  simp [Functor.mapHomologicalComplex_commShiftIso_hom_app_f]

private theorem totalLeftDerivedShiftIso_id
    (S : Scheme.{0}) (a : ℤ) (X : DerivedCategory S.Modules) :
    let lShift := totalLeftDerivedShiftIso
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback (𝟙 S)) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
      DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) a
    lShift.hom.app X ≫
        (shiftFunctor (DerivedCategory S.Modules) a).map ((schemeDerivedPullbackId S).hom.app X) =
      (schemeDerivedPullbackId S).hom.app (X⟦a⟧) := by
  intro lShift
  suffices hNat :
      lShift.hom ≫
          Functor.whiskerRight (schemeDerivedPullbackId S).hom
            (shiftFunctor (DerivedCategory S.Modules) a) =
        Functor.whiskerLeft (shiftFunctor (DerivedCategory S.Modules) a)
            (schemeDerivedPullbackId S).hom ≫
          (Functor.rightUnitor (shiftFunctor (DerivedCategory S.Modules) a)).hom ≫
          (Functor.leftUnitor (shiftFunctor (DerivedCategory S.Modules) a)).inv by
    have hX := congrArg (fun τ => τ.app X) hNat
    simpa [Category.assoc] using hX
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))
  intro K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.rightUnitor_hom_app, Functor.leftUnitor_inv_app, Category.comp_id,
    Functor.comp_obj]
  apply (cancel_epi (L[𝟙 S].map ((DerivedCategory.Q.commShiftIso a).hom.app K))).1
  have hnatId := (schemeDerivedPullbackId S).hom.naturality
    ((DerivedCategory.Q.commShiftIso a).hom.app K)
  dsimp only [Functor.id_map, Functor.comp_obj] at hnatId
  erw [Category.comp_id, hnatId, schemeDerivedPullbackId_hom_app_Q S (K⟦a⟧)]
  rw [schemeDerivedPullbackId_hom_app_Q S K, Functor.map_comp,
    reassoc_of% (totalLeftDerivedShiftIso_hom_app_L _ _ _ a K)]
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc]
  rw [← Functor.map_comp_assoc (F := L[𝟙 S])
      ((DerivedCategory.Q.commShiftIso a).hom.app K)
      ((DerivedCategory.Q.commShiftIso a).inv.app K),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have hnatQ := ((DerivedCategory.Q.commShiftIso a).hom.naturality
    (((NatIso.mapHomologicalComplex (Scheme.Modules.pullbackId S) (ComplexShape.up ℤ)) ≪≫
      Functor.mapHomologicalComplexIdIso S.Modules (ComplexShape.up ℤ)).hom.app K)).symm
  dsimp only [Functor.comp_map] at hnatQ
  rw [hnatQ, ← Functor.map_comp_assoc]
  congr 2





/-- The degree-zero derived pullback comparison for a finite locally free sheaf is an
isomorphism, by K-flatness of its single complex. -/
private theorem schemeDegreeZeroPullbackComparison_isIso_of_isFiniteLocallyFree
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    IsIso (schemeDegreeZeroPullbackComparison g' V) := by
  have hflat : _root_.Flat C.sheaf V := schemeFiniteLocallyFree_flat C V hV
  obtain ⟨hkflat, hterms⟩ := schemeSingleIsFlatKFlat C V 0 hflat
  have hc := schemeDerivedPullbackCounitIso g'
    (fun K : CochainComplex C.Modules ℤ => CochainComplex.IsKFlat K ∧
      ∀ n, _root_.Flat C.sheaf (K.X n))
    (fun K => K.property)
    ⟨(CochainComplex.singleFunctor C.Modules 0).obj V, hkflat, hterms⟩
  dsimp only at hc
  have hα := (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp hc)
  rw [schemeDegreeZeroPullbackComparison, derivedSingleCochainComparison]
  haveI : IsIso (α[g'].app ((CochainComplex.singleFunctor C.Modules 0).obj V)) := hα
  infer_instance

/-- The derived sheaf base-change map for a finite locally free sheaf along a Cartesian
square of a prestable family is an isomorphism. -/
private theorem schemeDerivedSheafBaseChange_isIso_of_isFiniteLocallyFree
    {S C S' C' : Scheme.{0}} (f : C ⟶ S) [PrestableFamily f]
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C'] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C']
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    IsIso (schemeDerivedSheafBaseChange f f' g g' sq.w V) := by
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  letI : Flat f := TauCeti.AlgebraicGeometry.FamilyOfCurves.toFlat
  letI : QuasiCompact f := (AlgebraicGeometry.quasiCompact_iff_compactSpace f).2 inferInstance
  letI : QuasiSeparated f := AlgebraicGeometry.IsSeparated.instQuasiSeparated f
  have hTor : Stacks.AlgebraicGeometry.TorIndependent f g :=
    Stacks.AlgebraicGeometry.torIndependent_of_flat_left f g
  have hVqc : V.IsQuasicoherent := by
    have : V.IsFinitePresentation := hV.2
    infer_instance
  have hMqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor C.Modules i).obj ((single[C]).obj V)).IsQuasicoherent :=
    fun i => Stacks.Duality.isQuasicoherent_homology_singleFunctor_obj_of_degree V hVqc 0 i
  haveI : IsIso ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app
      ((single[C]).obj V)) :=
    schemeDerivedPushforwardBaseChange_isIso_of_stacks f g g' f' sq.w _
      (Stacks.AlgebraicGeometry.isIso_derivedBaseChangeMap_of_torIndependent sq hTor _ hMqc)
  haveI : IsIso (schemeDegreeZeroPullbackComparison g' V) :=
    schemeDegreeZeroPullbackComparison_isIso_of_isFiniteLocallyFree g' V hV
  unfold schemeDerivedSheafBaseChange
  infer_instance

/-- Pullback of the internal-Hom dual of a finite locally free sheaf is the dual of its
pullback, as a morphism: it is an isomorphism. -/
private theorem schemePullbackDualComparison_isIso_of_isFiniteLocallyFree
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    letI : V.IsQuasicoherent := by
      have : V.IsFinitePresentation := hV.2
      infer_instance
    IsIso (schemePullbackDualComparison g' V) := by
  have h2 : IsIso (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso
      g' ⟨V, hV⟩).hom.hom := by infer_instance
  rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom] at h2
  rw [schemePullbackDualComparison_def]
  exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp h2)

/-- The coefficient pullback comparison for a finite locally free sheaf is an isomorphism
when the comparison on the dualizing line is one. -/
private theorem schemeCoefficientPullback_isIso_of_isFiniteLocallyFree
    {C C' : Scheme.{0}} (g' : C' ⟶ C) (V ω : C.Modules) (ω' : C'.Modules)
    (bω : (Scheme.Modules.pullback g').obj ω ⟶ ω')
    (hV : Scheme.Modules.isFiniteLocallyFree C V) [IsIso bω] :
    letI : V.IsQuasicoherent := by
      have : V.IsFinitePresentation := hV.2
      infer_instance
    IsIso (schemeCoefficientPullback g' V ω ω' bω) := by
  haveI : V.IsQuasicoherent := by
    have : V.IsFinitePresentation := hV.2
    infer_instance
  rw [schemeCoefficientPullback_def]
  haveI : IsIso (schemePullbackDualComparison g' V) :=
    schemePullbackDualComparison_isIso_of_isFiniteLocallyFree g' V hV
  infer_instance

/-- The unshifted coefficient base-change map for a finite locally free sheaf along a
Cartesian square of a prestable family is an isomorphism. -/
private theorem schemeNodalCoefficientBaseChange_isIso
    {S C S' C' : Scheme.{0}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C} {f' : C' ⟶ S'}
    [PrestableFamily f] (sq : IsPullback g' f' f g) (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [CompactSpace S'] [CompactSpace C'] [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    IsIso (schemeNodalCoefficientBaseChange sq V hV) := by
  haveI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  haveI : V.IsQuasicoherent := by
    have : V.IsFinitePresentation := hV.2
    infer_instance
  have hω : Scheme.Modules.isFiniteLocallyFree C ω[f] :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj
      ⟨ω[f], schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)⟩).property
  have hD : Scheme.Modules.isFiniteLocallyFree C (SheafOfModules.dual V) := by
    letI := hV.1
    letI := hV.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := C.sheaf) V
  have hW : Scheme.Modules.isFiniteLocallyFree C W[f, V] :=
    ObjectProperty.prop_tensor hD hω
  unfold schemeNodalCoefficientBaseChange
  dsimp only
  haveI : IsIso (schemeDerivedSheafBaseChange f f' g g' sq.w W[f, V]) :=
    schemeDerivedSheafBaseChange_isIso_of_isFiniteLocallyFree f g g' f' sq W[f, V] hW
  haveI : IsIso (schemeCoefficientPullback g' V ω[f] ω[f']
      ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
        (inferInstance : PrestableFamily f) sq).hom) :=
    schemeCoefficientPullback_isIso_of_isFiniteLocallyFree g' V ω[f] ω[f'] _ hV
  infer_instance

/-- Decomposition child: the base-change and trace-duality morphisms for the
squared family are isomorphisms. -/
private theorem schemeDualityBaseChangeIsos
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    {S' C' : Scheme.{0}}
    (g : S' ⟶ S)
    (g' : C' ⟶ C)
    (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C']
    [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    let V' : C'.Modules := (Scheme.Modules.pullback g').obj V
    let hV' : Scheme.Modules.isFiniteLocallyFree C' V' := by
      have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
      exact hp
    let ω := schemeNodalDualizingLine sS sC f hf_comm
    let ω' := ω[f']
    let P := R[f].obj ((single[C]).obj V)
    let P' := R[f'].obj ((single[C']).obj V')
    let Wsheaf : C.Modules := (SheafOfModules.dual V) ⊗ ω
    let Wsheaf' : C'.Modules := SheafOfModules.dual V' ⊗ ω'
    let unshiftedW0 : DerivedCategory C.Modules :=
      (DerivedCategory.singleFunctor C.Modules 0).obj Wsheaf
    let unshiftedW0' : DerivedCategory C'.Modules :=
      (DerivedCategory.singleFunctor C'.Modules 0).obj Wsheaf'
    let Q : DerivedCategory S.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).obj
        (R[f].obj unshiftedW0)
    let Q' : DerivedCategory S'.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).obj
        (R[f'].obj unshiftedW0')
    let bV : L[g].obj P ⟶ P' :=
      schemeDerivedSheafBaseChange f f' g g' sq.w V
    let bW0 := schemeNodalCoefficientBaseChange sq V hV
    let bW : L[g].obj Q ⟶ Q' := schemeNodalCoefficientBaseChangeShifted sq V hV
    let A := (DerivedCategory.singleFunctor C.Modules (-1)).obj ω
    let A' := (DerivedCategory.singleFunctor C'.Modules (-1)).obj ω'
    ∀ (tr : R[f].obj A ⟶ derivedStructureSheaf S)
      (tr' : R[f'].obj A' ⟶ derivedStructureSheaf S'),
      (∀ K : DerivedCategory C.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
        Function.Bijective (fun t : K ⟶ A => R[f].map t ≫ tr)) →
      (∀ K : DerivedCategory C'.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor C'.Modules i).obj K).IsQuasicoherent) →
        Function.Bijective (fun t : K ⟶ A' => R[f'].map t ≫ tr')) →
      let δ := schemeTraceDualityMorphism f V hV tr
      let δ' := schemeTraceDualityMorphism f' V' hV' tr'
      IsIso bV ∧ IsIso bW0 ∧ IsIso bW ∧ IsIso δ ∧ IsIso δ' := by
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  refine fun tr tr' htr htr' => ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact schemeDerivedSheafBaseChange_isIso_of_isFiniteLocallyFree f g g' f' sq V hV
  · exact schemeNodalCoefficientBaseChange_isIso sq V hV
  · haveI : IsIso (schemeNodalCoefficientBaseChange sq V hV) :=
      schemeNodalCoefficientBaseChange_isIso sq V hV
    unfold schemeNodalCoefficientBaseChangeShifted
    infer_instance
  · have hω : Scheme.Modules.isFiniteLocallyFree C
        (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)) :=
      ((InvertibleSheaf.toFiniteLocallyFree C).obj
        ⟨_, schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)⟩).property
    haveI : IsIso (schemeTraceCoefficientComparison V
        (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)) hV hω) :=
      schemeTraceCoefficientComparison_isIso V _ hV hω
    haveI : IsIso (schemeTraceVectorBundleDualityMorphism f V
        (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)) tr) :=
      schemeTraceVectorBundleDualityMorphism_isIso_of_bijective sS sC f hf_comm V hV tr htr
    change IsIso ((R[f].commShiftIso (1 : ℤ)).inv.app _ ≫
      R[f].map (schemeTraceCoefficientComparison V
        (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)) hV hω) ≫
        schemeTraceVectorBundleDualityMorphism f V
          (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)) tr)
    infer_instance
  · have hf'_comm : f' ≫ (g ≫ sS) = g' ≫ sC := by
      rw [← Category.assoc, ← sq.w, Category.assoc, hf_comm]
    have hV' : Scheme.Modules.isFiniteLocallyFree C' ((Scheme.Modules.pullback g').obj V) := by
      have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
      exact hp
    have hω' : Scheme.Modules.isFiniteLocallyFree C'
        (schemeNodalDualizingLine (𝟙 S') f' f' (Category.comp_id f')) :=
      ((InvertibleSheaf.toFiniteLocallyFree C').obj
        ⟨_, schemeNodalDualizingLine_isInvertible (𝟙 S') f' f' (Category.comp_id f')⟩).property
    haveI : IsIso (schemeTraceCoefficientComparison ((Scheme.Modules.pullback g').obj V)
        (schemeNodalDualizingLine (𝟙 S') f' f' (Category.comp_id f')) hV' hω') :=
      schemeTraceCoefficientComparison_isIso _ _ hV' hω'
    haveI : IsIso (schemeTraceVectorBundleDualityMorphism f' ((Scheme.Modules.pullback g').obj V)
        (schemeNodalDualizingLine (𝟙 S') f' f' (Category.comp_id f')) tr') :=
      schemeTraceVectorBundleDualityMorphism_isIso_of_bijective (g ≫ sS) (g' ≫ sC) f'
        hf'_comm _ hV' tr' htr'
    change IsIso ((R[f'].commShiftIso (1 : ℤ)).inv.app _ ≫
      R[f'].map (schemeTraceCoefficientComparison ((Scheme.Modules.pullback g').obj V)
        (schemeNodalDualizingLine (𝟙 S') f' f' (Category.comp_id f')) hV' hω') ≫
        schemeTraceVectorBundleDualityMorphism f' ((Scheme.Modules.pullback g').obj V)
          (schemeNodalDualizingLine (𝟙 S') f' f' (Category.comp_id f')) tr')
    infer_instance

/-- Decomposition child: the duality square commutes and base change is
natural in the sheaf. -/
private theorem schemeDualitySquareAndNaturality
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    {S' C' : Scheme.{0}}
    (g : S' ⟶ S)
    (g' : C' ⟶ C)
    (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C']
    [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    let V' : C'.Modules := (Scheme.Modules.pullback g').obj V
    let hV' : Scheme.Modules.isFiniteLocallyFree C' V' := by
      have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
      exact hp
    let ω := schemeNodalDualizingLine sS sC f hf_comm
    let ω' := ω[f']
    let P := R[f].obj ((single[C]).obj V)
    let P' := R[f'].obj ((single[C']).obj V')
    let Wsheaf : C.Modules := (SheafOfModules.dual V) ⊗ ω
    let Wsheaf' : C'.Modules := SheafOfModules.dual V' ⊗ ω'
    let unshiftedW0 : DerivedCategory C.Modules :=
      (DerivedCategory.singleFunctor C.Modules 0).obj Wsheaf
    let unshiftedW0' : DerivedCategory C'.Modules :=
      (DerivedCategory.singleFunctor C'.Modules 0).obj Wsheaf'
    let Q : DerivedCategory S.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).obj
        (R[f].obj unshiftedW0)
    let Q' : DerivedCategory S'.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).obj
        (R[f'].obj unshiftedW0')
    let bV : L[g].obj P ⟶ P' :=
      schemeDerivedSheafBaseChange f f' g g' sq.w V
    let bW0 := schemeNodalCoefficientBaseChange sq V hV
    let bW : L[g].obj Q ⟶ Q' := schemeNodalCoefficientBaseChangeShifted sq V hV
    let tr := schemeNodalTraceBaseChange.choose f
    let tr' := schemeNodalTraceBaseChange.choose f'
    let δ := schemeTraceDualityMorphism f V hV tr
    let δ' := schemeTraceDualityMorphism f' V' hV' tr'
    (∀ (hg : schemeDerivedPullbackIsStrong g) (hb : IsIso bV),
      let v := schemeDualityBaseChangeRight g bV hb hg
      IsIso v ∧ bW ≫ δ' = L[g].map δ ≫ v) ∧
      (∀ {W Z : C.Modules}
          (_hW : Scheme.Modules.isFiniteLocallyFree C W)
          (_hZ : Scheme.Modules.isFiniteLocallyFree C Z)
          (φ : W ⟶ Z),
        L[g].map (R[f].map ((DerivedCategory.singleFunctor C.Modules 0).map φ)) ≫
            schemeDerivedSheafBaseChange f f' g g' sq.w Z =
          schemeDerivedSheafBaseChange f f' g g' sq.w W ≫
            R[f'].map ((DerivedCategory.singleFunctor C'.Modules 0).map
              ((Scheme.Modules.pullback g').map φ))) ∧
      (∀ {W Z : C.Modules}
          (hW : Scheme.Modules.isFiniteLocallyFree C W)
          (hZ : Scheme.Modules.isFiniteLocallyFree C Z)
          (φ : W ⟶ Z),
        let ψ : W[f, Z] ⟶ W[f, W] :=
          ((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω
        let ψ' : W[f', (Scheme.Modules.pullback g').obj Z] ⟶
            W[f', (Scheme.Modules.pullback g').obj W] :=
          ((MonoidalClosed.internalHom.map
            (((Scheme.Modules.pullback g').map φ).op)).app (𝟙_ C'.Modules)) ⊗ₘ 𝟙 ω'
        L[g].map (R[f].map ((single[C]).map ψ)) ≫ schemeNodalCoefficientBaseChange sq W hW =
          schemeNodalCoefficientBaseChange sq Z hZ ≫ R[f'].map ((single[C']).map ψ') ∧
        L[g].map ((shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map
              (R[f].map ((single[C]).map ψ))) ≫ schemeNodalCoefficientBaseChangeShifted sq W hW =
          schemeNodalCoefficientBaseChangeShifted sq Z hZ ≫
            (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map
              (R[f'].map ((single[C']).map ψ'))) := by
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  refine ⟨?_, ?_, ?_⟩
  · intro hg hb
    have hTr := schemeNodalTraceBaseChange.choose_spec.choose_spec
    obtain ⟨-, -, hbWiso, hδiso, hδ'iso⟩ :=
      schemeDualityBaseChangeIsos sS sC f hf_comm V hV g g' f' sq
        (schemeNodalTraceBaseChange.choose f) (schemeNodalTraceBaseChange.choose f')
        (hTr.2.1 f).2.2.2.1 (hTr.2.1 f').2.2.2.1
    have heq : schemeNodalCoefficientBaseChangeShifted sq V hV ≫
          schemeTraceDualityMorphism f' ((Scheme.Modules.pullback g').obj V) (by have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property; rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp; exact hp) (schemeNodalTraceBaseChange.choose f') =
        L[g].map (schemeTraceDualityMorphism f V hV (schemeNodalTraceBaseChange.choose f)) ≫
          schemeDualityBaseChangeRight g _ hb hg :=
      schemeNodalTraceDuality_baseChange f g g' f' sq hg (schemeDerivedPullback_isStrong g') V hV
        (schemePullback_isFiniteLocallyFree g' hV)
        (((InvertibleSheaf.toFiniteLocallyFree C).obj
          ⟨_, schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)⟩).property)
        (((InvertibleSheaf.toFiniteLocallyFree C').obj
          ⟨_, schemeNodalDualizingLine_isInvertible (𝟙 S') f' f' (Category.comp_id f')⟩).property)
        hb
    refine ⟨?_, heq⟩
    haveI := hbWiso
    haveI := hδiso
    haveI := hδ'iso
    have hv : schemeDualityBaseChangeRight g _ hb hg =
        inv (L[g].map (schemeTraceDualityMorphism f V hV
          (schemeNodalTraceBaseChange.choose f))) ≫
          schemeNodalCoefficientBaseChangeShifted sq V hV ≫
            schemeTraceDualityMorphism f' ((Scheme.Modules.pullback g').obj V) (by have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property; rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp; exact hp)
              (schemeNodalTraceBaseChange.choose f') := by
      rw [← cancel_epi (L[g].map (schemeTraceDualityMorphism f V hV
        (schemeNodalTraceBaseChange.choose f))), ← heq]
      simp
    rw [hv]
    infer_instance
  · intro W Z _hW _hZ φ
    exact schemeDerivedSheafBaseChange_naturality f f' g g' sq.w φ
  · intro W Z hW hZ φ
    haveI : W.IsQuasicoherent := by
      have : W.IsFinitePresentation := hW.2
      infer_instance
    haveI : Z.IsQuasicoherent := by
      have : Z.IsFinitePresentation := hZ.2
      infer_instance
    set bω := ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
      (inferInstance : PrestableFamily f) sq).hom with hbωdef
    have hdual : (Scheme.Modules.pullback g').map
          ((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ≫
        schemePullbackDualComparison g' W =
      schemePullbackDualComparison g' Z ≫
        (MonoidalClosed.internalHom.map
          ((Scheme.Modules.pullback g').map φ).op).app (𝟙_ C'.Modules) := by
      rw [schemePullbackDualComparison_def, schemePullbackDualComparison_def]
      rw [show MonoidalClosed.internalHom.map φ.op = MonoidalClosed.pre φ from rfl,
        show MonoidalClosed.internalHom.map ((Scheme.Modules.pullback g').map φ).op =
          MonoidalClosed.pre ((Scheme.Modules.pullback g').map φ) from rfl,
        (Scheme.Modules.pullback g').map_pre_app_comp_ihomComparison_app_assoc,
        ← (MonoidalClosed.pre ((Scheme.Modules.pullback g').map φ)).naturality,
        Category.assoc]
    have hcoeff : (Scheme.Modules.pullback g').map
          (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω[f]) ≫
        schemeCoefficientPullback g' W ω[f] ω[f'] bω =
      schemeCoefficientPullback g' Z ω[f] ω[f'] bω ≫
        (((MonoidalClosed.internalHom.map
          (((Scheme.Modules.pullback g').map φ).op)).app (𝟙_ C'.Modules)) ⊗ₘ 𝟙 ω[f']) := by
      rw [schemeCoefficientPullback_def, schemeCoefficientPullback_def]
      simp only [← Category.assoc]
      erw [← Functor.OplaxMonoidal.δ_natural]
      rw [CategoryTheory.Functor.map_id, Category.assoc, tensorHom_comp_tensorHom, hdual]
      simp only [Category.id_comp]
      rw [Category.assoc, tensorHom_comp_tensorHom, Category.comp_id]
      rfl
    have h1 : L[g].map (R[f].map ((single[C]).map
          (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω[f]))) ≫
        schemeNodalCoefficientBaseChange sq W hW =
      schemeNodalCoefficientBaseChange sq Z hZ ≫ R[f'].map ((single[C']).map
        (((MonoidalClosed.internalHom.map
          (((Scheme.Modules.pullback g').map φ).op)).app (𝟙_ C'.Modules)) ⊗ₘ 𝟙 ω[f'])) := by
      calc L[g].map (R[f].map ((single[C]).map
              (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω[f]))) ≫
            schemeNodalCoefficientBaseChange sq W hW
          = (schemeDerivedSheafBaseChange f f' g g' sq.w W[f, Z] ≫
              R[f'].map ((single[C']).map ((Scheme.Modules.pullback g').map
                (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω[f])))) ≫
              R[f'].map ((single[C']).map (schemeCoefficientPullback g' W ω[f] ω[f'] bω)) := by
            unfold schemeNodalCoefficientBaseChange
            dsimp only
            rw [← Category.assoc]
            exact congrArg (fun t => t ≫ R[f'].map ((single[C']).map
              (schemeCoefficientPullback g' W ω[f] ω[f'] bω)))
              (schemeDerivedSheafBaseChange_naturality f f' g g' sq.w
                (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω[f]))
        _ = schemeDerivedSheafBaseChange f f' g g' sq.w W[f, Z] ≫
              R[f'].map ((single[C']).map
                (schemeCoefficientPullback g' Z ω[f] ω[f'] bω ≫
                  (((MonoidalClosed.internalHom.map
                    (((Scheme.Modules.pullback g').map φ).op)).app (𝟙_ C'.Modules)) ⊗ₘ
                    𝟙 ω[f']))) := by
            rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hcoeff]
        _ = schemeNodalCoefficientBaseChange sq Z hZ ≫ R[f'].map ((single[C']).map
              (((MonoidalClosed.internalHom.map
                (((Scheme.Modules.pullback g').map φ).op)).app (𝟙_ C'.Modules)) ⊗ₘ
                𝟙 ω[f'])) := by
            unfold schemeNodalCoefficientBaseChange
            dsimp only
            rw [Functor.map_comp, Functor.map_comp, Category.assoc]
    refine ⟨?_, ?_⟩
    · exact h1
    · calc L[g].map ((shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map
              (R[f].map ((single[C]).map
                (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω[f])))) ≫
            schemeNodalCoefficientBaseChangeShifted sq W hW
          = (totalLeftDerivedShiftIso _ _ _ (1 : ℤ)).hom.app _ ≫
              (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map
                (L[g].map (R[f].map ((single[C]).map
                  (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω[f]))) ≫
                  schemeNodalCoefficientBaseChange sq W hW) := by
            unfold schemeNodalCoefficientBaseChangeShifted
            dsimp only
            rw [← Category.assoc]
            exact congrArg (· ≫ (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map
              (schemeNodalCoefficientBaseChange sq W hW))
              ((totalLeftDerivedShiftIso _ _ _ (1 : ℤ)).hom.naturality _)
              |>.trans (by simp only [Functor.comp_map, Category.assoc, ← Functor.map_comp])
        _ = (totalLeftDerivedShiftIso _ _ _ (1 : ℤ)).hom.app _ ≫
              (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map
                (schemeNodalCoefficientBaseChange sq Z hZ ≫
                  R[f'].map ((single[C']).map
                    (((MonoidalClosed.internalHom.map
                      (((Scheme.Modules.pullback g').map φ).op)).app (𝟙_ C'.Modules)) ⊗ₘ
                      𝟙 ω[f']))) := by
            rw [h1]
            rfl
        _ = schemeNodalCoefficientBaseChangeShifted sq Z hZ ≫
              (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map
                (R[f'].map ((single[C']).map
                  (((MonoidalClosed.internalHom.map
                    (((Scheme.Modules.pullback g').map φ).op)).app (𝟙_ C'.Modules)) ⊗ₘ
                    𝟙 ω[f']))) := by
            unfold schemeNodalCoefficientBaseChangeShifted
            dsimp only
            rw [Functor.map_comp, Category.assoc]
/-- Decomposition child: duality naturality and dual compatibility. -/
private theorem schemeDualityNaturalityAndDual
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    {S' C' : Scheme.{0}}
    (g : S' ⟶ S)
    (g' : C' ⟶ C)
    (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C']
    [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    let V' : C'.Modules := (Scheme.Modules.pullback g').obj V
    let ω := schemeNodalDualizingLine sS sC f hf_comm
    let P := R[f].obj ((single[C]).obj V)
    let P' := R[f'].obj ((single[C']).obj V')
    let bV : L[g].obj P ⟶ P' :=
      schemeDerivedSheafBaseChange f f' g g' sq.w V
    let tr := schemeNodalTraceBaseChange.choose f
    (∀ {W Z : C.Modules}
          (hW : Scheme.Modules.isFiniteLocallyFree C W)
          (hZ : Scheme.Modules.isFiniteLocallyFree C Z) (φ : W ⟶ Z),
        let pφ := R[f].map ((single[C]).map φ)
        let qφ := (shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map
          (R[f].map ((single[C]).map
            (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω)))
        let dualφ := (MonoidalClosed.internalHom.map pφ.op).app (derivedStructureSheaf S)
        schemeTraceDualityMorphism f Z hZ tr ≫ dualφ =
          qφ ≫ schemeTraceDualityMorphism f W hW tr) ∧
      (∀ {W Z : C.Modules}
          (φ : W ⟶ Z),
        let bZ := schemeDerivedSheafBaseChange f f' g g' sq.w Z
        let bW := schemeDerivedSheafBaseChange f f' g g' sq.w W
        let pφ := R[f].map ((single[C]).map φ)
        let pφ' := R[f'].map ((single[C']).map ((Scheme.Modules.pullback g').map φ))
        let dualφ := (MonoidalClosed.internalHom.map pφ.op).app (derivedStructureSheaf S)
        let dualφ' := (MonoidalClosed.internalHom.map pφ'.op).app (derivedStructureSheaf S')
        ∀ (hbZ : IsIso bZ) (hbW : IsIso bW) (hg : schemeDerivedPullbackIsStrong g),
          L[g].map dualφ ≫ schemeDualityBaseChangeRight g bW hbW hg =
            schemeDualityBaseChangeRight g bZ hbZ hg ≫ dualφ') ∧
      (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        let sq'' : IsPullback (h' ≫ g') f'' f (h ≫ g) := sq'.paste_horiz sq
        (Scheme.Modules.derivedPullbackComp h g).symm.hom.app P ≫
            L[h].map bV ≫
            schemeDerivedSheafBaseChange f' f'' h h' sq'.w V' ≫
            R[f''].map ((DerivedCategory.singleFunctor C''.Modules 0).map
              ((Scheme.Modules.pullbackComp h' g').hom.app V)) =
          schemeDerivedSheafBaseChange f f'' (h ≫ g) (h' ≫ g') sq''.w V) := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  refine ⟨?_, ?_, ?_⟩
  · intro W Z hW hZ φ
    let ω := ω[f]
    let tr := schemeNodalTraceBaseChange.choose f
    let hω := schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
    let hω' := ((InvertibleSheaf.toFiniteLocallyFree C).obj ⟨ω, hω⟩).property
    let a := (single[C]).map (((MonoidalClosed.pre φ).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω)
    let b := (MonoidalClosed.pre ((single[C]).map φ)).app (𝟙_ (DerivedCategory C.Modules)) ⊗ₘ
      𝟙 ((DerivedCategory.singleFunctor C.Modules (-1)).obj ω)
    have hvec : R[f].map b ≫ schemeTraceVectorBundleDualityMorphism f W ω tr =
        schemeTraceVectorBundleDualityMorphism f Z ω tr ≫
          (MonoidalClosed.pre (R[f].map ((single[C]).map φ))).app (derivedStructureSheaf S) :=
      schemeTraceVectorBundleDualityMorphism_naturality f Z W ω tr φ
    have hcoeff : (shiftFunctor (DerivedCategory C.Modules) (1 : ℤ)).map a ≫
        schemeTraceCoefficientComparison W ω hW hω' =
        schemeTraceCoefficientComparison Z ω hZ hω' ≫ b :=
      schemeTraceCoefficientComparison_naturality ω hW hZ hω' φ
    have hshift := (R[f].commShiftIso (1 : ℤ)).inv.naturality a
    dsimp only [Functor.comp_map] at hshift
    have hmap := congrArg (fun k => R[f].map k) hcoeff
    rw [Functor.map_comp, Functor.map_comp] at hmap
    change ((R[f].commShiftIso (1 : ℤ)).inv.app ((single[C]).obj W[f, Z]) ≫
      R[f].map (schemeTraceCoefficientComparison Z ω hZ hω') ≫
      schemeTraceVectorBundleDualityMorphism f Z ω tr) ≫
        (MonoidalClosed.pre (R[f].map ((single[C]).map φ))).app (derivedStructureSheaf S) =
      (shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map (R[f].map a) ≫
        (R[f].commShiftIso (1 : ℤ)).inv.app ((single[C]).obj W[f, W]) ≫
          R[f].map (schemeTraceCoefficientComparison W ω hW hω') ≫
            schemeTraceVectorBundleDualityMorphism f W ω tr
    rw [Category.assoc, Category.assoc, ← hvec]
    let δ := schemeTraceVectorBundleDualityMorphism f W ω tr
    exact (((reassoc_of% hshift) (R[f].map (schemeTraceCoefficientComparison W ω hW hω') ≫ δ)).trans
      (congrArg (fun k => (R[f].commShiftIso (1 : ℤ)).inv.app ((single[C]).obj W[f, Z]) ≫ k)
        ((reassoc_of% hmap) δ))).symm
  · intro W Z φ
    dsimp only
    intro hbZ hbW hg
    exact schemeDualityBaseChangeRight_naturality g _ _ _ _
      (schemeDerivedSheafBaseChange_naturality f f' g g' sq.w φ) hbW hbZ hg
  · intro S'' C'' h h' f'' sq' _ _ _ _
    exact schemeDerivedSheafBaseChange_paste f f' f'' g g' h h' sq.w sq'.w V

/-- Decomposition child: pasting and identities for the coefficient map. -/
private theorem schemeDualityCoefficientPasting
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    {S' C' : Scheme.{0}}
    (g : S' ⟶ S)
    (g' : C' ⟶ C)
    (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C']
    [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    let V' : C'.Modules := (Scheme.Modules.pullback g').obj V
    let hV' : Scheme.Modules.isFiniteLocallyFree C' V' := by
      have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
      exact hp
    let ω := schemeNodalDualizingLine sS sC f hf_comm
    let ω' := ω[f']
    let Wsheaf : C.Modules := (SheafOfModules.dual V) ⊗ ω
    let Wsheaf' : C'.Modules := SheafOfModules.dual V' ⊗ ω'
    let unshiftedW0 : DerivedCategory C.Modules :=
      (DerivedCategory.singleFunctor C.Modules 0).obj Wsheaf
    let unshiftedW0' : DerivedCategory C'.Modules :=
      (DerivedCategory.singleFunctor C'.Modules 0).obj Wsheaf'
    let Q : DerivedCategory S.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).obj
        (R[f].obj unshiftedW0)
    let Q' : DerivedCategory S'.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).obj
        (R[f'].obj unshiftedW0')
    let bW0 := schemeNodalCoefficientBaseChange sq V hV
    let bW : L[g].obj Q ⟶ Q' := schemeNodalCoefficientBaseChangeShifted sq V hV
    let ιS : L[𝟙 S] ≅ 𝟭 (DerivedCategory S.Modules) :=
      schemeDerivedPullbackId S
    (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        letI : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
        let sq'' := sq'.paste_horiz sq
        let e := (Scheme.Modules.pullbackComp h' g').app V
        let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules)) ⊗ₘ
          𝟙 (ω[f''])
        (Scheme.Modules.derivedPullbackComp h g).inv.app (R[f].obj unshiftedW0) ≫
            L[h].map bW0 ≫
            schemeNodalCoefficientBaseChange sq' V' hV' ≫
            R[f''].map ((single[C'']).map d) =
          schemeNodalCoefficientBaseChange sq'' V hV) ∧
      (let sqId := IsPullback.id_horiz f
       let e := (Scheme.Modules.pullbackId C).app V
       let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω
       schemeNodalCoefficientBaseChange sqId V hV ≫
           R[f].map ((single[C]).map d) =
         ιS.hom.app (R[f].obj unshiftedW0)) ∧
      (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        letI : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
        let sq'' := sq'.paste_horiz sq
        let e := (Scheme.Modules.pullbackComp h' g').app V
        let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules)) ⊗ₘ
          𝟙 (ω[f''])
        (Scheme.Modules.derivedPullbackComp h g).inv.app Q ≫ L[h].map bW ≫
            schemeNodalCoefficientBaseChangeShifted sq' V'
              hV' ≫
            (shiftFunctor (DerivedCategory S''.Modules) (1 : ℤ)).map
              (R[f''].map ((single[C'']).map d)) =
          schemeNodalCoefficientBaseChangeShifted sq'' V hV) ∧
      (let sqId := IsPullback.id_horiz f
       let e := (Scheme.Modules.pullbackId C).app V
       let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω
       schemeNodalCoefficientBaseChangeShifted sqId V hV ≫
           (shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map
             (R[f].map ((single[C]).map d)) =
         ιS.hom.app Q) := by
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  have : V.IsFinitePresentation := hV.2
  have : V.IsQuasicoherent := inferInstance
  have hSpec := (ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose_spec
  have hUnshiftedPaste :
      ∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
        (sq' : IsPullback h' f'' f' h)
        [CompactSpace S''] [CompactSpace C'']
        [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
      letI : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
      let sq'' := sq'.paste_horiz sq
      let e := (Scheme.Modules.pullbackComp h' g').app V
      let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules)) ⊗ₘ
        𝟙 (ω[f''])
      (Scheme.Modules.derivedPullbackComp h g).inv.app (R[f].obj ((single[C]).obj W[f, V])) ≫
          L[h].map (schemeNodalCoefficientBaseChange sq V hV) ≫
          schemeNodalCoefficientBaseChange sq' ((Scheme.Modules.pullback g').obj V)
            (by
              have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property
              rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
              exact hp) ≫
          R[f''].map ((single[C'']).map d) =
        schemeNodalCoefficientBaseChange sq'' V hV := by
    intro S'' C'' h h' f'' sq' _ _ _ _
    have : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
    dsimp only [schemeNodalCoefficientBaseChange]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% (schemeDerivedSheafBaseChange_naturality f' f'' h h' sq'.w _)]
    have hbp := schemeDerivedSheafBaseChange_paste f f' f'' g g' h h' sq.w sq'.w W[f, V]
    have hcoeff := schemeCoefficientPullback_paste g' h' V ω[f] ω[f'] ω[f'']
      (((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
        (inferInstance : PrestableFamily f) sq).hom)
      (((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
        (inferInstance : PrestableFamily f') sq').hom)
      (((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
        (inferInstance : PrestableFamily f) (sq'.paste_horiz sq)).hom)
      (by
        have hp := (hSpec.2.2.2.2.1 (inferInstance : PrestableFamily f) sq sq').1
        exact congrArg Iso.hom hp)
    rw [← hbp]
    simp only [Category.assoc, ← Functor.map_comp]
    congr 4
    congr 1
    rw [← cancel_epi ((Scheme.Modules.pullbackComp h' g').inv.app W[f, V])]
    simpa [Category.assoc] using hcoeff
  have hUnshiftedId :
      let sqId := IsPullback.id_horiz f
      let e := (Scheme.Modules.pullbackId C).app V
      let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω[f]
      schemeNodalCoefficientBaseChange sqId V hV ≫
          R[f].map ((single[C]).map d) =
        (schemeDerivedPullbackId S).hom.app (R[f].obj ((single[C]).obj W[f, V])) := by
    dsimp only [schemeNodalCoefficientBaseChange]
    rw [Category.assoc, ← R[f].map_comp, ← (single[C]).map_comp]
    have hbid : ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose
        (inferInstance : PrestableFamily f) (IsPullback.id_horiz f)).hom =
        (Scheme.Modules.pullbackId C).hom.app ω[f] :=
      congrArg Iso.hom (hSpec.2.2.2.1 f (inferInstance : PrestableFamily f))
    rw [hbid, schemeCoefficientPullback_id V ω[f]]
    exact schemeDerivedSheafBaseChange_id f W[f, V]
  refine ⟨hUnshiftedPaste, hUnshiftedId, ?_, ?_⟩
  · intro S'' C'' h h' f'' sq' _ _ _ _
    have : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
    dsimp only [schemeNodalCoefficientBaseChangeShifted]
    let lShift := fun {A B : Scheme.{0}} (u : A ⟶ B) =>
      totalLeftDerivedShiftIso
        (Functor.mapHomologicalComplex (Scheme.Modules.pullback u) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q)
        DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (1 : ℤ)
    simp only [Functor.map_comp, Category.assoc]
    have hnat := (lShift h).hom.naturality (schemeNodalCoefficientBaseChange sq V hV)
    dsimp only [Functor.comp_map, lShift] at hnat
    rw [reassoc_of% hnat]
    rw [← (shiftFunctor (DerivedCategory S''.Modules) (1 : ℤ)).map_comp,
      ← (shiftFunctor (DerivedCategory S''.Modules) (1 : ℤ)).map_comp]
    rw [← hUnshiftedPaste h h' f'' sq']
    simp only [Functor.map_comp]
    have hsh := totalLeftDerivedShiftIso_comp g h (1 : ℤ) (R[f].obj ((single[C]).obj W[f, V]))
    dsimp only at hsh
    rw [← reassoc_of% hsh]
    simp only [← (shiftFunctor (DerivedCategory S''.Modules) (1 : ℤ)).map_comp,
      Iso.hom_inv_id_app_assoc]
    rfl
  · dsimp only [schemeNodalCoefficientBaseChangeShifted]
    rw [Category.assoc, ← (shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map_comp]
    erw [hUnshiftedId]
    exact totalLeftDerivedShiftIso_id S (1 : ℤ) (R[f].obj ((single[C]).obj W[f, V]))

/-- Changing the two horizontal arrows by equalities transports every comparison. -/
private theorem schemeDualitySquareCongr
    {S C T' D' : Scheme.{0}} (sS : S ⟶ Spec (.of ℂ)) (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S) (hf_comm : f ≫ sS = sC) [PrestableFamily f]
    (V : C.Modules) (hV : Scheme.Modules.isFiniteLocallyFree C V)
    (k' : D' ⟶ T') [PrestableFamily k'] :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    ∀ {r s : T' ⟶ S} {t w : D' ⟶ C}
    (p : IsPullback t k' f r) (q : IsPullback w k' f s) (ha : r = s) (hc : t = w),
    let unshiftedW0 := (single[C]).obj
      (SheafOfModules.dual V ⊗ schemeNodalDualizingLine sS sC f hf_comm)
    let Q := (shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).obj
      (R[f].obj unshiftedW0)
    let eL := eqToIso (congrArg (fun j : T' ⟶ S => L[j]) ha)
    let eV := (Scheme.Modules.pullbackCongr hc).app V
    let eW := ((MonoidalClosed.internalHom.map eV.inv.op).app (𝟙_ D'.Modules)) ⊗ₘ
      𝟙 (ω[k'])
    let bL := schemeDerivedSheafBaseChange f k' r t
      p.w V
    let bR := schemeDerivedSheafBaseChange f k' s w
      q.w V
    bL ≫ R[k'].map ((single[D']).map eV.hom) = eL.hom.app (R[f].obj ((single[C]).obj V)) ≫ bR ∧
    schemeNodalCoefficientBaseChange p V hV ≫
        R[k'].map ((single[D']).map eW) =
      eL.hom.app (R[f].obj unshiftedW0) ≫
        schemeNodalCoefficientBaseChange q V hV ∧
    schemeNodalCoefficientBaseChangeShifted p V hV ≫
        (shiftFunctor (DerivedCategory T'.Modules) (1 : ℤ)).map
          (R[k'].map ((single[D']).map eW)) =
      eL.hom.app Q ≫ schemeNodalCoefficientBaseChangeShifted q V hV ∧
    (letI : MonoidalCategory (DerivedCategory T'.Modules) := schemeDerivedMonoidal T'
     letI : MonoidalClosed (DerivedCategory T'.Modules) := schemeDerivedClosed T'
     let dualE := (MonoidalClosed.internalHom.map
       (R[k'].map ((single[D']).map eV.inv)).op).app (derivedStructureSheaf T')
     ∀ (hbL : IsIso bL) (hbR : IsIso bR)
       (hL : schemeDerivedPullbackIsStrong r)
       (hR : schemeDerivedPullbackIsStrong s),
       schemeDualityBaseChangeRight r bL hbL hL ≫ dualE =
         eL.hom.app ((ihom (R[f].obj ((single[C]).obj V))).obj (derivedStructureSheaf S)) ≫ schemeDualityBaseChangeRight s bR hbR hR) := by
  dsimp only
  intro r s t w p q hr ht
  subst s w
  have hid : Scheme.Modules.pullbackCongr (rfl : t = t) = Iso.refl _ := rfl
  simp only [hid, Iso.refl_hom, Iso.refl_inv, Iso.app_hom, Iso.app_inv,
    NatTrans.id_app, eqToIso_refl, op_id, Category.id_comp]
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, id_tensorHom_id, op_id,
    Category.comp_id, true_and]
  let W := ((MonoidalClosed.internalHom.obj (op ((Scheme.Modules.pullback t).obj V))).obj
    (𝟙_ D'.Modules)) ⊗ ω[k']
  refine ⟨?_, ?_, ?_⟩
  · erw [(single[D']).map_id W, R[k'].map_id, Category.comp_id]
  · erw [(single[D']).map_id W, R[k'].map_id,
      (shiftFunctor (DerivedCategory T'.Modules) (1 : ℤ)).map_id, Category.comp_id]
  · intro _ _ _ _
    exact Category.comp_id _

private theorem schemeDualityRightComposition
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    {S' C' : Scheme.{0}}
    (g : S' ⟶ S)
    (g' : C' ⟶ C)
    (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C']
    [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C']
    (hδ : IsIso (schemeTraceDualityMorphism f V hV (schemeNodalTraceBaseChange.choose f))) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    let V' : C'.Modules := (Scheme.Modules.pullback g').obj V
    let P := R[f].obj ((single[C]).obj V)
    let P' := R[f'].obj ((single[C']).obj V')
    let bV : L[g].obj P ⟶ P' :=
      schemeDerivedSheafBaseChange f f' g g' sq.w V
    let dualP := (ihom P).obj (derivedStructureSheaf S)
    (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        letI : MonoidalCategory (DerivedCategory S''.Modules) := schemeDerivedMonoidal S''
        letI : MonoidalClosed (DerivedCategory S''.Modules) := schemeDerivedClosed S''
        let sq'' := sq'.paste_horiz sq
        let b' := schemeDerivedSheafBaseChange f' f'' h h' sq'.w V'
        let b'' := schemeDerivedSheafBaseChange f f'' (h ≫ g) (h' ≫ g') sq''.w V
        let e := (Scheme.Modules.pullbackComp h' g').app V
        let dualE := (MonoidalClosed.internalHom.map
          (R[f''].map ((single[C'']).map e.inv)).op).app (derivedStructureSheaf S'')
        ∀ (hb : IsIso bV) (hb' : IsIso b') (hb'' : IsIso b'')
          (hg : schemeDerivedPullbackIsStrong g) (hh : schemeDerivedPullbackIsStrong h)
          (hhg : schemeDerivedPullbackIsStrong (h ≫ g)),
          (Scheme.Modules.derivedPullbackComp h g).inv.app dualP ≫
              L[h].map (schemeDualityBaseChangeRight g bV hb hg) ≫
              schemeDualityBaseChangeRight h b' hb' hh ≫ dualE =
            schemeDualityBaseChangeRight (h ≫ g) b'' hb'' hhg) := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
  letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  let V' := (Scheme.Modules.pullback g').obj V
  have hV' : Scheme.Modules.isFiniteLocallyFree C' V' := by
    have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
    exact hp
  let δ := schemeTraceDualityMorphism f V hV (schemeNodalTraceBaseChange.choose f)
  have hCoeff := (schemeDualityCoefficientPasting sS sC f hf_comm V hV g g' f' sq).2.2
  dsimp only
  intro S'' C'' h h' f'' sq' _ _ _ _
  letI : MonoidalCategory (DerivedCategory S''.Modules) := schemeDerivedMonoidal S''
  letI : MonoidalClosed (DerivedCategory S''.Modules) := schemeDerivedClosed S''
  have : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
  intro hb hb' hb'' hg hh hhg
  have h₁ := ((schemeDualitySquareAndNaturality sS sC f hf_comm V hV g g' f' sq).1 hg hb).2
  have h₂ := ((schemeDualitySquareAndNaturality (g ≫ sS) (f' ≫ g ≫ sS) f' rfl V' hV'
    h h' f'' sq').1 hh hb').2
  have h₃ := ((schemeDualitySquareAndNaturality sS sC f hf_comm V hV (h ≫ g) (h' ≫ g')
    f'' (sq'.paste_horiz sq)).1 hhg hb'').2
  let e := (Scheme.Modules.pullbackComp h' g').app V
  have hComp : Scheme.Modules.isFiniteLocallyFree C''
      ((Scheme.Modules.pullback (h' ≫ g')).obj V) := by
    have hp := ((FiniteLocallyFreeSheaf.pullback (h' ≫ g')).obj ⟨V, hV⟩).property
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
    exact hp
  have hIter : Scheme.Modules.isFiniteLocallyFree C'' ((Scheme.Modules.pullback h').obj V') := by
    have hp := ((FiniteLocallyFreeSheaf.pullback h').obj ⟨V', hV'⟩).property
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
    exact hp
  have h₄ := (schemeDualityNaturalityAndDual ((h ≫ g) ≫ sS) (f'' ≫ (h ≫ g) ≫ sS)
    f'' rfl _ hComp (𝟙 S'') (𝟙 C'') f'' (IsPullback.id_horiz f'')).1 hComp hIter e.inv
  have hp := hCoeff.1 h h' f'' sq'
  have hx := (Scheme.Modules.derivedPullbackComp h g).inv.naturality δ
  dsimp only [Functor.comp_map] at hx
  have hm := congrArg (fun k => L[h].map k) h₁
  rw [Functor.map_comp, Functor.map_comp] at hm
  apply (cancel_epi (L[h ≫ g].map δ)).mp
  dsimp only at h₄ hp
  rw [← h₃, ← Category.assoc, hx, Category.assoc, ← Category.assoc (L[h].map _),
    ← hm, Category.assoc, ← Category.assoc _ _ ((MonoidalClosed.internalHom.map _).app _),
    ← h₂, Category.assoc, h₄]
  simpa only [Category.assoc] using!
    congrArg (fun k => k ≫ schemeTraceDualityMorphism f'' _ hComp
      (schemeNodalTraceBaseChange.choose f'')) hp

private theorem schemeDualityRightIdentity
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    {S' C' : Scheme.{0}}
    (g : S' ⟶ S)
    (g' : C' ⟶ C)
    (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C']
    [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C']
    (hδ : IsIso (schemeTraceDualityMorphism f V hV (schemeNodalTraceBaseChange.choose f))) :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    let P := R[f].obj ((single[C]).obj V)
    let dualP := (ihom P).obj (derivedStructureSheaf S)
    let ιS : L[𝟙 S] ≅ 𝟭 (DerivedCategory S.Modules) :=
      schemeDerivedPullbackId S
    (let sqId := IsPullback.id_horiz f
       let bId := schemeDerivedSheafBaseChange f f (𝟙 S) (𝟙 C) sqId.w V
       let e := (Scheme.Modules.pullbackId C).app V
       let dualE := (MonoidalClosed.internalHom.map
         (R[f].map ((single[C]).map e.inv)).op).app (derivedStructureSheaf S)
       ∀ (hbId : IsIso bId) (hId : schemeDerivedPullbackIsStrong (𝟙 S)),
         schemeDualityBaseChangeRight (𝟙 S) bId hbId hId ≫ dualE =
           ιS.hom.app dualP) := by
  letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  let δ := schemeTraceDualityMorphism f V hV (schemeNodalTraceBaseChange.choose f)
  have hCoeff := (schemeDualityCoefficientPasting sS sC f hf_comm V hV g g' f' sq).2.2
  dsimp only
  intro hb hId
  let sqId := IsPullback.id_horiz f
  have h₁ := ((schemeDualitySquareAndNaturality sS sC f hf_comm V hV (𝟙 S) (𝟙 C)
    f sqId).1 hId hb).2
  have hIdV : Scheme.Modules.isFiniteLocallyFree C ((Scheme.Modules.pullback (𝟙 C)).obj V) := by
    have hp := ((FiniteLocallyFreeSheaf.pullback (𝟙 C)).obj ⟨V, hV⟩).property
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
    exact hp
  have h₂ := (schemeDualityNaturalityAndDual sS sC f hf_comm V hV g g' f' sq).1
    hV hIdV ((Scheme.Modules.pullbackId C).app V).inv
  have hi := hCoeff.2
  have hx := (schemeDerivedPullbackId S).hom.naturality δ
  apply (cancel_epi (L[𝟙 S].map δ)).mp
  dsimp only at h₂ hi
  rw [← Category.assoc, ← h₁, Category.assoc, h₂, ← Category.assoc, hi]
  exact hx.symm

/-- Decomposition child: the dual comparison respects pasting and isomorphisms
of squares. Over the identity square, the dual and coefficient comparisons agree
with the canonical identity isomorphism of derived pullback. -/
private theorem schemeDualityDualPasting
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    {S' C' : Scheme.{0}}
    (g : S' ⟶ S)
    (g' : C' ⟶ C)
    (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C']
    [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    let V' : C'.Modules := (Scheme.Modules.pullback g').obj V
    let ω := schemeNodalDualizingLine sS sC f hf_comm
    let P := R[f].obj ((single[C]).obj V)
    let P' := R[f'].obj ((single[C']).obj V')
    let Wsheaf : C.Modules := (SheafOfModules.dual V) ⊗ ω
    let unshiftedW0 : DerivedCategory C.Modules :=
      (DerivedCategory.singleFunctor C.Modules 0).obj Wsheaf
    let Q : DerivedCategory S.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).obj
        (R[f].obj unshiftedW0)
    let bV : L[g].obj P ⟶ P' :=
      schemeDerivedSheafBaseChange f f' g g' sq.w V
    let dualP := (ihom P).obj (derivedStructureSheaf S)
    let ιS : L[𝟙 S] ≅ 𝟭 (DerivedCategory S.Modules) :=
      schemeDerivedPullbackId S
    (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        letI : MonoidalCategory (DerivedCategory S''.Modules) := schemeDerivedMonoidal S''
        letI : MonoidalClosed (DerivedCategory S''.Modules) := schemeDerivedClosed S''
        let sq'' := sq'.paste_horiz sq
        let b' := schemeDerivedSheafBaseChange f' f'' h h' sq'.w V'
        let b'' := schemeDerivedSheafBaseChange f f'' (h ≫ g) (h' ≫ g') sq''.w V
        let e := (Scheme.Modules.pullbackComp h' g').app V
        let dualE := (MonoidalClosed.internalHom.map
          (R[f''].map ((single[C'']).map e.inv)).op).app (derivedStructureSheaf S'')
        ∀ (hb : IsIso bV) (hb' : IsIso b') (hb'' : IsIso b'')
          (hg : schemeDerivedPullbackIsStrong g) (hh : schemeDerivedPullbackIsStrong h)
          (hhg : schemeDerivedPullbackIsStrong (h ≫ g)),
          (Scheme.Modules.derivedPullbackComp h g).inv.app dualP ≫
              L[h].map (schemeDualityBaseChangeRight g bV hb hg) ≫
              schemeDualityBaseChangeRight h b' hb' hh ≫ dualE =
            schemeDualityBaseChangeRight (h ≫ g) b'' hb'' hhg) ∧
      (let sqId := IsPullback.id_horiz f
       let bId := schemeDerivedSheafBaseChange f f (𝟙 S) (𝟙 C) sqId.w V
       let e := (Scheme.Modules.pullbackId C).app V
       let dualE := (MonoidalClosed.internalHom.map
         (R[f].map ((single[C]).map e.inv)).op).app (derivedStructureSheaf S)
       ∀ (hbId : IsIso bId) (hId : schemeDerivedPullbackIsStrong (𝟙 S)),
         schemeDualityBaseChangeRight (𝟙 S) bId hbId hId ≫ dualE =
           ιS.hom.app dualP) ∧
      (∀ {T D T' D' : Scheme.{0}} {k : D ⟶ T} {k' : D' ⟶ T'}
          {u : T' ⟶ T} {u' : D' ⟶ D}
          (a : T ≅ S) (a' : T' ≅ S') (c : D ≅ C) (c' : D' ≅ C')
          (sq₁ : IsPullback c.hom k f a.hom) (sq₂ : IsPullback c'.hom k' f' a'.hom)
          (sqT : IsPullback u' k' k u)
          (ha : a'.hom ≫ g = u ≫ a.hom) (hc : c'.hom ≫ g' = u' ≫ c.hom),
        letI : PrestableFamily k' := PrestableFamily.of_isPullback sq₂
        let eL := eqToIso (congrArg (fun j : T' ⟶ S => L[j]) ha)
        let eV := (Scheme.Modules.pullbackCongr hc).app V
        let eW := ((MonoidalClosed.internalHom.map eV.inv.op).app (𝟙_ D'.Modules)) ⊗ₘ
          𝟙 (ω[k'])
        let bL := schemeDerivedSheafBaseChange f k' (a'.hom ≫ g) (c'.hom ≫ g')
          (sq₂.paste_horiz sq).w V
        let bR := schemeDerivedSheafBaseChange f k' (u ≫ a.hom) (u' ≫ c.hom)
          (sqT.paste_horiz sq₁).w V
        bL ≫ R[k'].map ((single[D']).map eV.hom) = eL.hom.app P ≫ bR ∧
        schemeNodalCoefficientBaseChange (sq₂.paste_horiz sq) V hV ≫
            R[k'].map ((single[D']).map eW) =
          eL.hom.app (R[f].obj unshiftedW0) ≫
            schemeNodalCoefficientBaseChange (sqT.paste_horiz sq₁) V hV ∧
        schemeNodalCoefficientBaseChangeShifted (sq₂.paste_horiz sq) V hV ≫
            (shiftFunctor (DerivedCategory T'.Modules) (1 : ℤ)).map
              (R[k'].map ((single[D']).map eW)) =
          eL.hom.app Q ≫ schemeNodalCoefficientBaseChangeShifted (sqT.paste_horiz sq₁) V hV ∧
        (letI : MonoidalCategory (DerivedCategory T'.Modules) := schemeDerivedMonoidal T'
         letI : MonoidalClosed (DerivedCategory T'.Modules) := schemeDerivedClosed T'
         let dualE := (MonoidalClosed.internalHom.map
           (R[k'].map ((single[D']).map eV.inv)).op).app (derivedStructureSheaf T')
         ∀ (hbL : IsIso bL) (hbR : IsIso bR)
           (hL : schemeDerivedPullbackIsStrong (a'.hom ≫ g))
           (hR : schemeDerivedPullbackIsStrong (u ≫ a.hom)),
           schemeDualityBaseChangeRight (a'.hom ≫ g) bL hbL hL ≫ dualE =
             eL.hom.app dualP ≫ schemeDualityBaseChangeRight (u ≫ a.hom) bR hbR hR)) ∧
      (let sqId := IsPullback.id_horiz f
       let bVid := schemeDerivedSheafBaseChange f f (𝟙 S) (𝟙 C) sqId.w V
       bVid ≫
          R[f].map ((DerivedCategory.singleFunctor C.Modules 0).map
            ((Scheme.Modules.pullbackId C).hom.app V)) =
        ιS.hom.app P) := by
  have : PrestableFamily f' := PrestableFamily.of_isPullback sq
  have hTr := schemeNodalTraceBaseChange.choose_spec.choose_spec
  obtain ⟨_, _, _, hδ, _⟩ :=
    schemeDualityBaseChangeIsos sS sC f hf_comm V hV g g' f' sq
      (schemeNodalTraceBaseChange.choose f) (schemeNodalTraceBaseChange.choose f')
      (hTr.2.1 f).2.2.2.1 (hTr.2.1 f').2.2.2.1
  refine ⟨schemeDualityRightComposition sS sC f hf_comm V hV g g' f' sq hδ,
    schemeDualityRightIdentity sS sC f hf_comm V hV g g' f' sq hδ, ?_,
    schemeDerivedSheafBaseChange_id f V⟩
  · intro T D T' D' k k' u u' a a' c c' sq₁ sq₂ sqT ha hc
    have : PrestableFamily k' := PrestableFamily.of_isPullback sq₂
    exact schemeDualitySquareCongr sS sC f hf_comm V hV k' (sq₂.paste_horiz sq) (sqT.paste_horiz sq₁) ha hc

/-- Arbitrary scheme base change for the trace-induced duality of finite locally free
sheaves on a connected nodal curve family. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change"]
theorem schemeDualityArbitraryBaseChange
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    {S' C' : Scheme.{0}}
    (g : S' ⟶ S)
    (g' : C' ⟶ C)
    (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g)
    [CompactSpace S'] [CompactSpace C']
    [QuasiSeparatedSpace S'] [QuasiSeparatedSpace C'] :
    letI : MonoidalCategory (DerivedCategory S.Modules) := schemeDerivedMonoidal S
    letI : MonoidalCategory (DerivedCategory S'.Modules) := schemeDerivedMonoidal S'
    letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
    letI : MonoidalClosed (DerivedCategory S'.Modules) := schemeDerivedClosed S'
    letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    let V' : C'.Modules := (Scheme.Modules.pullback g').obj V
    let hV' : Scheme.Modules.isFiniteLocallyFree C' V' := by
      have hp := ((FiniteLocallyFreeSheaf.pullback g').obj ⟨V, hV⟩).property
      rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at hp
      exact hp
    let ω := schemeNodalDualizingLine sS sC f hf_comm
    let ω' := ω[f']
    let P := R[f].obj ((single[C]).obj V)
    let P' := R[f'].obj ((single[C']).obj V')
    let Wsheaf : C.Modules := (SheafOfModules.dual V) ⊗ ω
    let Wsheaf' : C'.Modules := SheafOfModules.dual V' ⊗ ω'
    let unshiftedW0 : DerivedCategory C.Modules :=
      (DerivedCategory.singleFunctor C.Modules 0).obj Wsheaf
    let unshiftedW0' : DerivedCategory C'.Modules :=
      (DerivedCategory.singleFunctor C'.Modules 0).obj Wsheaf'
    let Q : DerivedCategory S.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).obj
        (R[f].obj unshiftedW0)
    let Q' : DerivedCategory S'.Modules :=
      (CategoryTheory.shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).obj
        (R[f'].obj unshiftedW0')
    let bV : L[g].obj P ⟶ P' :=
      schemeDerivedSheafBaseChange f f' g g' sq.w V
    let bW0 := schemeNodalCoefficientBaseChange sq V hV
    let bW : L[g].obj Q ⟶ Q' := schemeNodalCoefficientBaseChangeShifted sq V hV
    let tr := schemeNodalTraceBaseChange.choose f
    let tr' := schemeNodalTraceBaseChange.choose f'
    let δ := schemeTraceDualityMorphism f V hV tr
    let δ' := schemeTraceDualityMorphism f' V' hV' tr'
    let dualP := (ihom P).obj (derivedStructureSheaf S)
    let traceLaws := schemeNodalTraceBaseChange.choose_spec.choose_spec
    let ιS : L[𝟙 S] ≅ 𝟭 (DerivedCategory S.Modules) :=
      schemeDerivedPullbackId S
    IsIso bV ∧ IsIso bW0 ∧ IsIso bW ∧ IsIso δ ∧ IsIso δ' ∧
      schemeDerivedPullbackIsStrong g ∧
      (∀ (hg : schemeDerivedPullbackIsStrong g) (hb : IsIso bV),
        let v := schemeDualityBaseChangeRight g bV hb hg
        IsIso v ∧ bW ≫ δ' = L[g].map δ ≫ v) ∧
      type_of% (traceLaws.2.2.1 f g g' f' sq) ∧
      (∀ {W Z : C.Modules}
          (_hW : Scheme.Modules.isFiniteLocallyFree C W)
          (_hZ : Scheme.Modules.isFiniteLocallyFree C Z)
          (φ : W ⟶ Z),
        L[g].map (R[f].map ((DerivedCategory.singleFunctor C.Modules 0).map φ)) ≫
            schemeDerivedSheafBaseChange f f' g g' sq.w Z =
          schemeDerivedSheafBaseChange f f' g g' sq.w W ≫
            R[f'].map ((DerivedCategory.singleFunctor C'.Modules 0).map
              ((Scheme.Modules.pullback g').map φ))) ∧
      (∀ {W Z : C.Modules}
          (hW : Scheme.Modules.isFiniteLocallyFree C W)
          (hZ : Scheme.Modules.isFiniteLocallyFree C Z)
          (φ : W ⟶ Z),
        let ψ : W[f, Z] ⟶ W[f, W] :=
          ((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω
        let ψ' : W[f', (Scheme.Modules.pullback g').obj Z] ⟶
            W[f', (Scheme.Modules.pullback g').obj W] :=
          ((MonoidalClosed.internalHom.map
            (((Scheme.Modules.pullback g').map φ).op)).app (𝟙_ C'.Modules)) ⊗ₘ 𝟙 ω'
        L[g].map (R[f].map ((single[C]).map ψ)) ≫ schemeNodalCoefficientBaseChange sq W hW =
          schemeNodalCoefficientBaseChange sq Z hZ ≫ R[f'].map ((single[C']).map ψ') ∧
        L[g].map ((shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map
              (R[f].map ((single[C]).map ψ))) ≫ schemeNodalCoefficientBaseChangeShifted sq W hW =
          schemeNodalCoefficientBaseChangeShifted sq Z hZ ≫
            (shiftFunctor (DerivedCategory S'.Modules) (1 : ℤ)).map
              (R[f'].map ((single[C']).map ψ'))) ∧
      (∀ {W Z : C.Modules}
          (hW : Scheme.Modules.isFiniteLocallyFree C W)
          (hZ : Scheme.Modules.isFiniteLocallyFree C Z) (φ : W ⟶ Z),
        let pφ := R[f].map ((single[C]).map φ)
        let qφ := (shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map
          (R[f].map ((single[C]).map
            (((MonoidalClosed.internalHom.map φ.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω)))
        let dualφ := (MonoidalClosed.internalHom.map pφ.op).app (derivedStructureSheaf S)
        schemeTraceDualityMorphism f Z hZ tr ≫ dualφ =
          qφ ≫ schemeTraceDualityMorphism f W hW tr) ∧
      (∀ {W Z : C.Modules}
          (φ : W ⟶ Z),
        let bZ := schemeDerivedSheafBaseChange f f' g g' sq.w Z
        let bW := schemeDerivedSheafBaseChange f f' g g' sq.w W
        let pφ := R[f].map ((single[C]).map φ)
        let pφ' := R[f'].map ((single[C']).map ((Scheme.Modules.pullback g').map φ))
        let dualφ := (MonoidalClosed.internalHom.map pφ.op).app (derivedStructureSheaf S)
        let dualφ' := (MonoidalClosed.internalHom.map pφ'.op).app (derivedStructureSheaf S')
        ∀ (hbZ : IsIso bZ) (hbW : IsIso bW) (hg : schemeDerivedPullbackIsStrong g),
          L[g].map dualφ ≫ schemeDualityBaseChangeRight g bW hbW hg =
            schemeDualityBaseChangeRight g bZ hbZ hg ≫ dualφ') ∧
      (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        let sq'' : IsPullback (h' ≫ g') f'' f (h ≫ g) := sq'.paste_horiz sq
        (Scheme.Modules.derivedPullbackComp h g).symm.hom.app P ≫
            L[h].map bV ≫
            schemeDerivedSheafBaseChange f' f'' h h' sq'.w V' ≫
            R[f''].map ((DerivedCategory.singleFunctor C''.Modules 0).map
              ((Scheme.Modules.pullbackComp h' g').hom.app V)) =
          schemeDerivedSheafBaseChange f f'' (h ≫ g) (h' ≫ g') sq''.w V) ∧
      (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        letI : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
        let sq'' := sq'.paste_horiz sq
        let e := (Scheme.Modules.pullbackComp h' g').app V
        let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules)) ⊗ₘ
          𝟙 (ω[f''])
        (Scheme.Modules.derivedPullbackComp h g).inv.app (R[f].obj unshiftedW0) ≫
            L[h].map bW0 ≫
            schemeNodalCoefficientBaseChange sq' V' hV' ≫
            R[f''].map ((single[C'']).map d) =
          schemeNodalCoefficientBaseChange sq'' V hV) ∧
      (let sqId := IsPullback.id_horiz f
       let e := (Scheme.Modules.pullbackId C).app V
       let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω
       schemeNodalCoefficientBaseChange sqId V hV ≫
           R[f].map ((single[C]).map d) =
         ιS.hom.app (R[f].obj unshiftedW0)) ∧
      (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        letI : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
        let sq'' := sq'.paste_horiz sq
        let e := (Scheme.Modules.pullbackComp h' g').app V
        let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C''.Modules)) ⊗ₘ
          𝟙 (ω[f''])
        (Scheme.Modules.derivedPullbackComp h g).inv.app Q ≫ L[h].map bW ≫
            schemeNodalCoefficientBaseChangeShifted sq' V'
              hV' ≫
            (shiftFunctor (DerivedCategory S''.Modules) (1 : ℤ)).map
              (R[f''].map ((single[C'']).map d)) =
          schemeNodalCoefficientBaseChangeShifted sq'' V hV) ∧
      (let sqId := IsPullback.id_horiz f
       let e := (Scheme.Modules.pullbackId C).app V
       let d := ((MonoidalClosed.internalHom.map e.inv.op).app (𝟙_ C.Modules)) ⊗ₘ 𝟙 ω
       schemeNodalCoefficientBaseChangeShifted sqId V hV ≫
           (shiftFunctor (DerivedCategory S.Modules) (1 : ℤ)).map
             (R[f].map ((single[C]).map d)) =
         ιS.hom.app Q) ∧
      (∀ {S'' C'' : Scheme.{0}} (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h)
          [CompactSpace S''] [CompactSpace C'']
          [QuasiSeparatedSpace S''] [QuasiSeparatedSpace C''],
        letI : MonoidalCategory (DerivedCategory S''.Modules) := schemeDerivedMonoidal S''
        letI : MonoidalClosed (DerivedCategory S''.Modules) := schemeDerivedClosed S''
        let sq'' := sq'.paste_horiz sq
        let b' := schemeDerivedSheafBaseChange f' f'' h h' sq'.w V'
        let b'' := schemeDerivedSheafBaseChange f f'' (h ≫ g) (h' ≫ g') sq''.w V
        let e := (Scheme.Modules.pullbackComp h' g').app V
        let dualE := (MonoidalClosed.internalHom.map
          (R[f''].map ((single[C'']).map e.inv)).op).app (derivedStructureSheaf S'')
        ∀ (hb : IsIso bV) (hb' : IsIso b') (hb'' : IsIso b'')
          (hg : schemeDerivedPullbackIsStrong g) (hh : schemeDerivedPullbackIsStrong h)
          (hhg : schemeDerivedPullbackIsStrong (h ≫ g)),
          (Scheme.Modules.derivedPullbackComp h g).inv.app dualP ≫
              L[h].map (schemeDualityBaseChangeRight g bV hb hg) ≫
              schemeDualityBaseChangeRight h b' hb' hh ≫ dualE =
            schemeDualityBaseChangeRight (h ≫ g) b'' hb'' hhg) ∧
      (let sqId := IsPullback.id_horiz f
       let bId := schemeDerivedSheafBaseChange f f (𝟙 S) (𝟙 C) sqId.w V
       let e := (Scheme.Modules.pullbackId C).app V
       let dualE := (MonoidalClosed.internalHom.map
         (R[f].map ((single[C]).map e.inv)).op).app (derivedStructureSheaf S)
       ∀ (hbId : IsIso bId) (hId : schemeDerivedPullbackIsStrong (𝟙 S)),
         schemeDualityBaseChangeRight (𝟙 S) bId hbId hId ≫ dualE =
           ιS.hom.app dualP) ∧
      (∀ {T D T' D' : Scheme.{0}} {k : D ⟶ T} {k' : D' ⟶ T'}
          {u : T' ⟶ T} {u' : D' ⟶ D}
          (a : T ≅ S) (a' : T' ≅ S') (c : D ≅ C) (c' : D' ≅ C')
          (sq₁ : IsPullback c.hom k f a.hom) (sq₂ : IsPullback c'.hom k' f' a'.hom)
          (sqT : IsPullback u' k' k u)
          (ha : a'.hom ≫ g = u ≫ a.hom) (hc : c'.hom ≫ g' = u' ≫ c.hom),
        letI : PrestableFamily k' := PrestableFamily.of_isPullback sq₂
        let eL := eqToIso (congrArg (fun j : T' ⟶ S => L[j]) ha)
        let eV := (Scheme.Modules.pullbackCongr hc).app V
        let eW := ((MonoidalClosed.internalHom.map eV.inv.op).app (𝟙_ D'.Modules)) ⊗ₘ
          𝟙 (ω[k'])
        let bL := schemeDerivedSheafBaseChange f k' (a'.hom ≫ g) (c'.hom ≫ g')
          (sq₂.paste_horiz sq).w V
        let bR := schemeDerivedSheafBaseChange f k' (u ≫ a.hom) (u' ≫ c.hom)
          (sqT.paste_horiz sq₁).w V
        bL ≫ R[k'].map ((single[D']).map eV.hom) = eL.hom.app P ≫ bR ∧
        schemeNodalCoefficientBaseChange (sq₂.paste_horiz sq) V hV ≫
            R[k'].map ((single[D']).map eW) =
          eL.hom.app (R[f].obj unshiftedW0) ≫
            schemeNodalCoefficientBaseChange (sqT.paste_horiz sq₁) V hV ∧
        schemeNodalCoefficientBaseChangeShifted (sq₂.paste_horiz sq) V hV ≫
            (shiftFunctor (DerivedCategory T'.Modules) (1 : ℤ)).map
              (R[k'].map ((single[D']).map eW)) =
          eL.hom.app Q ≫ schemeNodalCoefficientBaseChangeShifted (sqT.paste_horiz sq₁) V hV ∧
        (letI : MonoidalCategory (DerivedCategory T'.Modules) := schemeDerivedMonoidal T'
         letI : MonoidalClosed (DerivedCategory T'.Modules) := schemeDerivedClosed T'
         let dualE := (MonoidalClosed.internalHom.map
           (R[k'].map ((single[D']).map eV.inv)).op).app (derivedStructureSheaf T')
         ∀ (hbL : IsIso bL) (hbR : IsIso bR)
           (hL : schemeDerivedPullbackIsStrong (a'.hom ≫ g))
           (hR : schemeDerivedPullbackIsStrong (u ≫ a.hom)),
           schemeDualityBaseChangeRight (a'.hom ≫ g) bL hbL hL ≫ dualE =
             eL.hom.app dualP ≫ schemeDualityBaseChangeRight (u ≫ a.hom) bR hbR hR)) ∧
      (let sqId := IsPullback.id_horiz f
       let bVid := schemeDerivedSheafBaseChange f f (𝟙 S) (𝟙 C) sqId.w V
       bVid ≫
          R[f].map ((DerivedCategory.singleFunctor C.Modules 0).map
            ((Scheme.Modules.pullbackId C).hom.app V)) =
        ιS.hom.app P) := by
  haveI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  have hTraceLaws := schemeNodalTraceBaseChange.choose_spec.choose_spec
  have hTraceSquare := hTraceLaws.2.2.1 f g g' f' sq
  obtain ⟨hVBC, hW0BC, hWBC, hδ, hδ'⟩ :=
    schemeDualityBaseChangeIsos sS sC f hf_comm V hV g g' f' sq
      (schemeNodalTraceBaseChange.choose f) (schemeNodalTraceBaseChange.choose f')
      (hTraceLaws.2.1 f).2.2.2.1 (hTraceLaws.2.1 f').2.2.2.1
  exact ⟨hVBC, hW0BC, hWBC, hδ, hδ',
    schemeDerivedPullback_isStrong g,
    (schemeDualitySquareAndNaturality sS sC f hf_comm V hV g g' f' sq).1, hTraceSquare,
    (schemeDualitySquareAndNaturality sS sC f hf_comm V hV g g' f' sq).2.1,
    (schemeDualitySquareAndNaturality sS sC f hf_comm V hV g g' f' sq).2.2,
    (schemeDualityNaturalityAndDual sS sC f hf_comm V hV g g' f' sq).1,
    (schemeDualityNaturalityAndDual sS sC f hf_comm V hV g g' f' sq).2.1,
    (schemeDualityNaturalityAndDual sS sC f hf_comm V hV g g' f' sq).2.2,
    (schemeDualityCoefficientPasting sS sC f hf_comm V hV g g' f' sq).1,
    (schemeDualityCoefficientPasting sS sC f hf_comm V hV g g' f' sq).2.1,
    (schemeDualityCoefficientPasting sS sC f hf_comm V hV g g' f' sq).2.2.1,
    (schemeDualityCoefficientPasting sS sC f hf_comm V hV g g' f' sq).2.2.2,
    (schemeDualityDualPasting sS sC f hf_comm V hV g g' f' sq).1,
    (schemeDualityDualPasting sS sC f hf_comm V hV g g' f' sq).2.1,
    (schemeDualityDualPasting sS sC f hf_comm V hV g g' f' sq).2.2.1,
    (schemeDualityDualPasting sS sC f hf_comm V hV g g' f' sq).2.2.2⟩


end HodgeAtoms

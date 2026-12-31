module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullbackId.api
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackSquareStructureSheafIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.descent_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_direct_image_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_flat_base_change_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_derived_base_change_iso
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.paste
import HodgeAtoms.Nodes.def.SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.CompositionCoherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingSheafCurveFibres
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinMorphisms.Syntomic
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
import HodgeAtoms.Nodes.def.stack_layer.users.degree_substack.syntomic_relative_dimension_bridge
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategorySingleCompIso
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreeCompositionSingle

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalTraceEtaleCoverUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalTraceAssembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChangeIso

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedPullbackCompComparison derivedPullbackSquareIso
  derivedStructureSheaf derivedPullbackStructureSheafIso
  pullback pullbackId pullbackComp)

local notation "NodalComplex[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)

local notation "DualizingLine[" f "]" =>
  schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

local notation "Comparison[" f ", " f' ", " g ", " g' ", " sq "]" =>
  derivedPushforwardBaseChange f f' g g' (CommSq.mk (CommSq.w (IsPullback.toCommSq sq)))

set_option quotPrecheck false in
local notation "Shift[" C ", " C' ", " g' ", " L ", " β "]" =>
  α[g'].app (OneTerm[C].obj L) ≫ DerivedCategory.Q.map
    (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
      (ComplexShape.up ℤ) (-1)).app L).hom ≫ OneTerm[C'].map β)

/-- On a one-term complex, the degreewise identity-pullback comparison is the comparison of the
degreewise pullback of a one-term complex followed by the identity-pullback comparison of its
term. -/
private theorem singleMap_pullbackId {C : Scheme.{u}} (n : ℤ) (L : C.Modules) :
    ((HomologicalComplex.singleMapHomologicalComplex (pullback (𝟙 C)) (ComplexShape.up ℤ) n).app
        L).hom ≫ (CochainComplex.singleFunctor C.Modules n).map ((pullbackId C).hom.app L) =
      ((NatIso.mapHomologicalComplex (pullbackId C) (ComplexShape.up ℤ)) ≪≫
        Functor.mapHomologicalComplexIdIso C.Modules (ComplexShape.up ℤ)).hom.app
        ((CochainComplex.singleFunctor C.Modules n).obj L) := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases h : i = n
  · subst h
    have hnat := (pullbackId C).hom.naturality
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i L).hom
    simp only [Functor.id_map] at hnat
    simp only [HomologicalComplex.comp_f, Iso.app_hom,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.assoc]
    rw [show ((CochainComplex.singleFunctor C.Modules i).map ((pullbackId C).hom.app L)).f i = _ from
      HomologicalComplex.single_map_f_self _ _ _]
    simp only [Iso.inv_hom_id_assoc]
    rw [reassoc_of% hnat]
    simp [Functor.mapHomologicalComplexIdIso]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ h).eq_of_tgt _ _

/-- Along the identity, the shifted comparison of the identity pullback is the identity
of the derived pullback. -/
private theorem shift_id {C : Scheme.{u}} (L : C.Modules) (β : (pullback (𝟙 C)).obj L ≅ L)
    (hβ : β = (pullbackId C).app L) :
    Shift[C, C, 𝟙 C, L, β.hom] =
      (schemeDerivedPullbackId C).hom.app (NodalComplex[C].obj L) := by
  subst hβ
  change _ = (schemeDerivedPullbackId C).hom.app
    (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C.Modules (-1)).obj L))
  rw [schemeDerivedPullbackId_hom_app_Q, ← singleMap_pullbackId]
  rfl

/-- The shifted comparisons compose along the derived pullback composition. -/
private theorem shift_comp {C C' C'' : Scheme.{u}} (g' : C' ⟶ C) (h' : C'' ⟶ C')
    {L : C.Modules} {L' : C'.Modules} {L'' : C''.Modules}
    (β : (pullback g').obj L ≅ L') (β' : (pullback h').obj L' ≅ L'')
    (β'' : (pullback (h' ≫ g')).obj L ≅ L'')
    (hβ : β'' = ((pullbackComp h' g').app L).symm ≪≫ (pullback h').mapIso β ≪≫ β') :
    L[h'].map (Shift[C, C', g', L, β.hom]) ≫ Shift[C', C'', h', L', β'.hom] =
      (derivedPullbackComp h' g').hom.app (NodalComplex[C].obj L) ≫
        Shift[C, C'', h' ≫ g', L, β''.hom] := by
  have hfac : (derivedPullbackComp h' g').hom.app
        ((DerivedCategory.singleFunctor C.Modules (-1)).obj L) ≫
      α[h' ≫ g'].app ((CochainComplex.singleFunctor C.Modules (-1)).obj L) =
    (derivedPullbackCompComparison h' g').app
      ((CochainComplex.singleFunctor C.Modules (-1)).obj L) := by
    have h := Functor.leftDerivedNatTrans_fac
      (LF' := L[g'] ⋙ L[h']) (LF := L[h' ≫ g'])
      (α' := derivedPullbackCompComparison h' g')
      (α := α[h' ≫ g']) (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) (𝟙 _)
    have hfacM := congrArg (fun (τ : DerivedCategory.Q ⋙ (L[g'] ⋙ L[h']) ⟶
        Functor.mapHomologicalComplex (pullback (h' ≫ g')) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q) =>
      τ.app ((CochainComplex.singleFunctor C.Modules (-1)).obj L)) h
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.comp_id] at hfacM
    exact hfacM
  have hcomp : (derivedPullbackCompComparison h' g').app
        ((CochainComplex.singleFunctor C.Modules (-1)).obj L) =
      L[h'].map (α[g'].app ((CochainComplex.singleFunctor C.Modules (-1)).obj L)) ≫
        α[h'].app ((Functor.mapHomologicalComplex (pullback g') (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor C.Modules (-1)).obj L)) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (pullbackComp h' g')
          (ComplexShape.up ℤ)).hom.app
          ((CochainComplex.singleFunctor C.Modules (-1)).obj L)) := by
    simp only [derivedPullbackCompComparison, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Category.id_comp]
  have hkey :
      (Functor.mapHomologicalComplex (pullback h') (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex (pullback g') (ComplexShape.up ℤ)
            (-1)).hom.app L ≫ (CochainComplex.singleFunctor C'.Modules (-1)).map β.hom) ≫
        ((HomologicalComplex.singleMapHomologicalComplex (pullback h') (ComplexShape.up ℤ)
            (-1)).hom.app L' ≫ (CochainComplex.singleFunctor C''.Modules (-1)).map β'.hom) =
      (Functor.mapHomologicalComplexCompIso (pullbackComp h' g') (ComplexShape.up ℤ)).hom.app
          ((CochainComplex.singleFunctor C.Modules (-1)).obj L) ≫
        ((HomologicalComplex.singleMapHomologicalComplex (pullback (h' ≫ g')) (ComplexShape.up ℤ)
            (-1)).hom.app L ≫
        (CochainComplex.singleFunctor C''.Modules (-1)).map β''.hom) := by
    have e1 := Stacks.HomologicalComplex.singleMapHomologicalComplex_comp (ComplexShape.up ℤ)
      (pullback g') (pullback h') (-1) L
    have e2 := Stacks.AlgebraicGeometry.TopDegreeBaseChange.mapHomologicalComplexCompIso_hom_app_single_comp_of_degree
      (pullbackComp h' g') (-1) L
    have e3 := (HomologicalComplex.singleMapHomologicalComplex (pullback h')
      (ComplexShape.up ℤ) (-1)).hom.naturality β.hom
    simp only [Functor.comp_map, Functor.comp_obj] at e3
    have hβhom : β''.hom = ((pullbackComp h' g').app L).inv ≫
        (pullback h').map β.hom ≫ β'.hom := by
      rw [hβ]
      simp [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv]
    have hcancel : (CochainComplex.singleFunctor C''.Modules (-1)).map
          ((pullbackComp h' g').hom.app L) ≫
        (CochainComplex.singleFunctor C''.Modules (-1)).map
          (((pullbackComp h' g').app L).inv) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Iso.app_hom, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    rw [hβhom]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% e3, reassoc_of% e1, reassoc_of% e2, reassoc_of% hcancel]
  have hnat : L[h'].map (DerivedCategory.Q.map
        ((HomologicalComplex.singleMapHomologicalComplex (pullback g') (ComplexShape.up ℤ)
          (-1)).hom.app L ≫ (CochainComplex.singleFunctor C'.Modules (-1)).map β.hom)) ≫
      α[h'].app ((CochainComplex.singleFunctor C'.Modules (-1)).obj L') =
    α[h'].app ((Functor.mapHomologicalComplex (pullback g') (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor C.Modules (-1)).obj L)) ≫
      DerivedCategory.Q.map ((Functor.mapHomologicalComplex (pullback h')
        (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex (pullback g') (ComplexShape.up ℤ)
          (-1)).hom.app L ≫ (CochainComplex.singleFunctor C'.Modules (-1)).map β.hom)) :=
    (α[h']).naturality _
  simp only [Iso.app_hom]
  rw [Functor.map_comp]
  simp only [Category.assoc, Functor.comp_map]
  rw [reassoc_of% hnat, reassoc_of% hfac, hcomp]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [hkey]

local notation "Q" => DerivedCategory.Q
local notation "W" => HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)
local notation "F[" f "]" => Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "p[" T "]" => ((NatIso.mapHomologicalComplex (pullbackId T)
  (ComplexShape.up ℤ)) ≪≫ Functor.mapHomologicalComplexIdIso (T).Modules (ComplexShape.up ℤ)).hom

/-- The mate of the canonical identity square is the canonical identity comparison. -/
private theorem mateEquiv_id_canonical
    {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {G : C ⥤ C} {H : D ⥤ D} (g : G ≅ 𝟭 C) (h : H ≅ 𝟭 D) (K : D) :
    (mateEquiv adj adj
      ((Functor.whiskerRight g.hom L) ≫ (Functor.leftUnitor L).hom ≫
        (Functor.rightUnitor L).inv ≫ (Functor.whiskerLeft L h.inv))).app K ≫
      R.map (h.hom.app K) = g.hom.app (R.obj K) := by
  apply (adj.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc, Functor.id_obj]
  have hnat := adj.counit.naturality (h.hom.app K)
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj] at hnat
  rw [hnat, ← Category.assoc, mateEquiv_counit]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, Category.id_comp,
    Category.comp_id, Functor.id_map]
  have hnat2 := h.inv.naturality (adj.counit.app K)
  simp only [Functor.id_map, Functor.comp_obj, Functor.id_obj] at hnat2
  simp only [Category.assoc]
  rw [← Category.assoc (h.inv.app (L.obj (R.obj K))) (H.map (adj.counit.app K)) (h.hom.app K),
    ← hnat2]
  simp

private lemma eqToIso_counit {X Y : Scheme.{u}} {g f : X ⟶ Y} (h : g = f)
    (M : CochainComplex Y.Modules ℤ) :
    (eqToIso (congrArg (fun k => L[k]) h)).hom.app (DerivedCategory.Q.obj M) ≫ α[f].app M =
      α[g].app M ≫ (eqToIso (congrArg (fun k => (F[k] ⋙ Q).obj M) h)).hom := by
  cases h
  simp

private lemma eqToIso_target_Q {X Y : Scheme.{u}} {g f : X ⟶ Y} (h : g = f)
    (M : CochainComplex Y.Modules ℤ) :
    (eqToIso (congrArg (fun k => (F[k] ⋙ Q).obj M) h)).hom =
      DerivedCategory.Q.map ((eqToIso (congrArg (fun k => F[k].obj M) h)).hom) := by
  cases h
  simp

private lemma derivedPullbackCompComparison_app {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : CochainComplex Z.Modules ℤ) :
    (derivedPullbackCompComparison f g).app M =
      L[f].map (α[g].app M) ≫ α[f].app (F[g].obj M) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso (pullbackComp f g)
          (ComplexShape.up ℤ)).hom.app M) := by
  simp only [derivedPullbackCompComparison, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Category.id_comp]

private lemma mapHomologicalComplexCompIso_pullbackComp_comp_id' {X Y : Scheme.{u}}
    (f : X ⟶ Y) (M : CochainComplex Y.Modules ℤ) :
    (Functor.mapHomologicalComplexCompIso (pullbackComp f (𝟙 Y))
      (ComplexShape.up ℤ)).hom.app M ≫
        (eqToIso (congrArg (fun k => F[k].obj M) (Category.comp_id f))).hom =
      F[f].map (p[Y].app M) := by
  have h : (pullbackComp f (𝟙 Y)) =
      (Functor.isoWhiskerRight (pullbackId Y) (pullback f)) ≪≫
        (Functor.leftUnitor (pullback f)) := by
    apply Adjunction.leftAdjointCompIso_id_comp
      (adj₀₀' := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y))
      (adj₀'₁ := Scheme.Modules.pullbackPushforwardAdjunction f)
      (e₀'₀ := Scheme.Modules.pushforwardId Y)
    ext M U
    rfl
  have h' : (Functor.mapHomologicalComplexCompIso (pullbackComp f (𝟙 Y))
      (ComplexShape.up ℤ)).hom.app M =
      F[f].map (p[Y].app M) ≫
        (eqToIso (congrArg (fun k => F[k].obj M) (Category.comp_id f))).inv := by
    rw [h]
    ext i
    rfl
  rw [h']
  simp

private lemma mapHomologicalComplexCompIso_pullbackComp_id_comp' {X Y : Scheme.{u}}
    (f : X ⟶ Y) (M : CochainComplex Y.Modules ℤ) :
    (Functor.mapHomologicalComplexCompIso (pullbackComp (𝟙 X) f)
      (ComplexShape.up ℤ)).hom.app M ≫
        (eqToIso (congrArg (fun k => F[k].obj M) (Category.id_comp f))).hom =
      p[X].app (F[f].obj M) := by
  have h : (pullbackComp (𝟙 X) f) =
      (Functor.isoWhiskerLeft (pullback f) (pullbackId X)) ≪≫
        (Functor.rightUnitor (pullback f)) := by
    apply Adjunction.leftAdjointCompIso_comp_id
      (adj₀₁ := Scheme.Modules.pullbackPushforwardAdjunction f)
      (adj₁₁' := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
      (e₁'₁ := Scheme.Modules.pushforwardId X)
    ext M U
    rfl
  have h' : (Functor.mapHomologicalComplexCompIso (pullbackComp (𝟙 X) f)
      (ComplexShape.up ℤ)).hom.app M =
      p[X].app (F[f].obj M) ≫
        (eqToIso (congrArg (fun k => F[k].obj M) (Category.id_comp f))).inv := by
    rw [h]
    ext i
    rfl
  rw [h']
  simp

private theorem derivedPullbackComp_comp_id {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (derivedPullbackComp f (𝟙 Y)).hom ≫
        (eqToIso (congrArg (fun h => L[h]) (Category.comp_id f))).hom =
      (Functor.whiskerRight (schemeDerivedPullbackId Y).hom L[f]) ≫
        (Functor.leftUnitor L[f]).hom := by
  refine Stacks.DerivedPullback.Composition.leftDerived_comparison_comp_id
    (Q₀ := Q) (Q₁ := Q) (F₀₁ := F[f]) (L₀₁ := L[f]) (α₀₁ := α[f]) W
    (I₀ := F[𝟙 Y]) (L₀₀ := L[𝟙 Y]) (α₀₀ := α[𝟙 Y])
    (c := (Functor.whiskerRight p[Y] F[f]) ≫ (Functor.leftUnitor F[f]).hom)
    (d := (derivedPullbackComp f (𝟙 Y)).hom ≫
      (eqToIso (congrArg (fun h => L[h]) (Category.comp_id f))).hom)
    ?_ (schemeDerivedPullbackId Y).hom p[Y] ?_ ?_
  · intro M
    simp only [NatTrans.comp_app, Category.assoc]
    rw [eqToIso_counit, ← Category.assoc]
    have hfac := Functor.leftDerivedNatTrans_fac
      (LF' := L[𝟙 Y] ⋙ L[f]) (LF := L[f ≫ 𝟙 Y])
      (α' := derivedPullbackCompComparison f (𝟙 Y))
      (α := α[f ≫ 𝟙 Y]) W (𝟙 _)
    have hfacM := congrArg (fun (τ : Q ⋙ (L[𝟙 Y] ⋙ L[f]) ⟶ F[f ≫ 𝟙 Y] ⋙ Q) => τ.app M) hfac
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.comp_id] at hfacM
    have hfac' : (derivedPullbackComp f (𝟙 Y)).hom.app (DerivedCategory.Q.obj M) ≫
        α[f ≫ 𝟙 Y].app M = (derivedPullbackCompComparison f (𝟙 Y)).app M := hfacM
    rw [hfac', derivedPullbackCompComparison_app]
    simp only [Category.assoc]
    rw [eqToIso_target_Q (Category.comp_id f), ← Functor.map_comp,
      mapHomologicalComplexCompIso_pullbackComp_comp_id']
    rfl
    all_goals simp only [Category.comp_id, Category.id_comp]
  · intro N
    exact schemeDerivedPullbackId_hom_app_Q Y N
  · intro M
    rfl

private theorem derivedPullbackComp_id_comp {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (derivedPullbackComp (𝟙 X) f).hom ≫
        (eqToIso (congrArg (fun h => L[h]) (Category.id_comp f))).hom =
      (Functor.whiskerLeft L[f] (schemeDerivedPullbackId X).hom) ≫
        (Functor.rightUnitor L[f]).hom := by
  refine Stacks.DerivedPullback.Composition.leftDerived_comparison_id_comp
    (Q₀ := Q) (Q₁ := Q) (F₀₁ := F[f]) (L₀₁ := L[f]) (α₀₁ := α[f]) W
    (I₁ := F[𝟙 X]) (L₁₁ := L[𝟙 X]) (α₁₁ := α[𝟙 X])
    (c := (Functor.whiskerLeft F[f] p[X]) ≫ (Functor.rightUnitor F[f]).hom)
    (d := (derivedPullbackComp (𝟙 X) f).hom ≫
      (eqToIso (congrArg (fun h => L[h]) (Category.id_comp f))).hom)
    ?_ (schemeDerivedPullbackId X).hom p[X] ?_ ?_
  · intro M
    simp only [NatTrans.comp_app, Category.assoc]
    rw [eqToIso_counit, ← Category.assoc]
    have hfac := Functor.leftDerivedNatTrans_fac
      (LF' := L[f] ⋙ L[𝟙 X]) (LF := L[𝟙 X ≫ f])
      (α' := derivedPullbackCompComparison (𝟙 X) f)
      (α := α[𝟙 X ≫ f]) W (𝟙 _)
    have hfacM := congrArg (fun (τ : Q ⋙ (L[f] ⋙ L[𝟙 X]) ⟶ F[𝟙 X ≫ f] ⋙ Q) => τ.app M) hfac
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app,
      Category.comp_id] at hfacM
    have hfac' : (derivedPullbackComp (𝟙 X) f).hom.app (DerivedCategory.Q.obj M) ≫
        α[𝟙 X ≫ f].app M = (derivedPullbackCompComparison (𝟙 X) f).app M := hfacM
    rw [hfac', derivedPullbackCompComparison_app]
    simp only [Category.assoc]
    rw [eqToIso_target_Q (Category.id_comp f), ← Functor.map_comp,
      mapHomologicalComplexCompIso_pullbackComp_id_comp']
    rfl
    all_goals simp only [Category.comp_id, Category.id_comp]
  · intro N
    exact schemeDerivedPullbackId_hom_app_Q X N
  · intro M
    rfl

private lemma eqToIso_sq_aux {X Y : Scheme.{u}} {a b c : X ⟶ Y} (h1 : a = b) (h2 : c = b) :
    eqToIso (congrArg (fun k => L[k]) (h1.trans h2.symm)) =
      eqToIso (congrArg (fun k => L[k]) h1) ≪≫
        (eqToIso (congrArg (fun k => L[k]) h2)).symm := by
  cases h1
  cases h2
  simp

private theorem derivedPullbackSquareIso_id {X Y : Scheme.{u}} (f : X ⟶ Y)
    (sq : CommSq (𝟙 X) f f (𝟙 Y)) :
    (derivedPullbackSquareIso f f (𝟙 Y) (𝟙 X) sq).hom =
      (Functor.whiskerRight (schemeDerivedPullbackId Y).hom L[f]) ≫
        (Functor.leftUnitor L[f]).hom ≫ (Functor.rightUnitor L[f]).inv ≫
        Functor.whiskerLeft L[f] (schemeDerivedPullbackId X).inv := by
  have hsq : sq.w.symm = (Category.comp_id f).trans (Category.id_comp f).symm :=
    Subsingleton.elim _ _
  have hE : (eqToIso (congrArg (fun h => L[h]) sq.w.symm)) =
      (eqToIso (congrArg (fun h => L[h]) (Category.comp_id f))) ≪≫
        (eqToIso (congrArg (fun h => L[h]) (Category.id_comp f))).symm := by
    rw [hsq]
    exact eqToIso_sq_aux (Category.comp_id f) (Category.id_comp f)
  have hinv : (eqToIso (congrArg (fun h => L[h]) (Category.id_comp f))).inv ≫
      (derivedPullbackComp (𝟙 X) f).inv =
      (Functor.rightUnitor L[f]).inv ≫
        Functor.whiskerLeft L[f] (schemeDerivedPullbackId X).inv := by
    let D := derivedPullbackComp (𝟙 X) f
    let E := eqToIso (congrArg (fun h => L[h]) (Category.id_comp f))
    let Wiso : L[f] ⋙ L[𝟙 X] ≅ L[f] :=
      (Functor.isoWhiskerLeft L[f] (schemeDerivedPullbackId X)) ≪≫ Functor.rightUnitor L[f]
    have h : D ≪≫ E = Wiso := Iso.ext (derivedPullbackComp_id_comp f)
    exact congrArg (fun (τ : L[f] ⋙ L[𝟙 X] ≅ L[f]) => τ.inv) h
  simp only [derivedPullbackSquareIso, Iso.trans_hom, Iso.symm_hom, hE]
  have hsplit :
      (derivedPullbackComp f (𝟙 Y)).hom ≫
          ((eqToIso (congrArg (fun h => L[h]) (Category.comp_id f))).hom ≫
            (eqToIso (congrArg (fun h => L[h]) (Category.id_comp f))).inv) ≫
        (derivedPullbackComp (𝟙 X) f).inv =
      ((derivedPullbackComp f (𝟙 Y)).hom ≫
          (eqToIso (congrArg (fun h => L[h]) (Category.comp_id f))).hom) ≫
        ((eqToIso (congrArg (fun h => L[h]) (Category.id_comp f))).inv ≫
          (derivedPullbackComp (𝟙 X) f).inv) := by
    simp only [Category.assoc]
  rw [hsplit, derivedPullbackComp_comp_id, hinv]
  simp only [Category.assoc]
/-- The base-change comparison of the identity square is the identity of the derived
pullbacks. -/
private theorem derivedPushforwardBaseChange_id {X Y : Scheme.{u}} (f : X ⟶ Y)
    (sq : CommSq (𝟙 X) f f (𝟙 Y)) (K : DerivedCategory X.Modules) :
    (derivedPushforwardBaseChange f f (𝟙 Y) (𝟙 X) sq).app K ≫
        R[f].map ((schemeDerivedPullbackId X).hom.app K) =
      (schemeDerivedPullbackId Y).hom.app (R[f].obj K) := by
  rw [AlgebraicGeometry.Scheme.Modules.derivedPushforwardBaseChange_eq_mate]
  rw [derivedPullbackSquareIso_id f sq]
  exact mateEquiv_id_canonical (Scheme.Modules.derivedAdjunction f)
    (schemeDerivedPullbackId Y) (schemeDerivedPullbackId X) K

/-- Along the identity, the identification of the derived pullback of the structure sheaf
is the identity of the derived pullback. -/
private theorem derivedPullbackStructureSheafIso_id (S : Scheme.{u}) :
    (derivedPullbackStructureSheafIso (𝟙 S)).hom =
      (schemeDerivedPullbackId S).hom.app (derivedStructureSheaf S) := by
  rw [Scheme.Modules.derivedPullbackStructureSheafIso_hom, Scheme.Modules.pullbackObjUnitIso_id]
  change _ = (schemeDerivedPullbackId S).hom.app (DerivedCategory.Q.obj
    ((CochainComplex.singleFunctor S.Modules 0).obj (SheafOfModules.unit S.ringCatSheaf)))
  rw [schemeDerivedPullbackId_hom_app_Q]
  exact congrArg (fun φ => _ ≫ DerivedCategory.Q.map φ)
    (singleMap_pullbackId 0 (SheafOfModules.unit S.ringCatSheaf))

/-- A map from a complex concentrated in nonpositive degrees to a sheaf in degree zero
factors through the projection to degree-zero cohomology. -/
private theorem truncation_factor {S : Scheme.{u}} (E : DerivedCategory S.Modules) [E.IsLE 0]
    (M : S.Modules) (τ : E ⟶ (DerivedCategory.singleFunctor S.Modules 0).obj M) :
    let H := DerivedCategory.homologyFunctor S.Modules 0
    let J := DerivedCategory.singleFunctor S.Modules 0
    let HJ := DerivedCategory.singleFunctorCompHomologyFunctorIso S.Modules 0
    let t := DerivedCategory.TStructure.t (C := S.Modules)
    ∃ e : (t.truncGE 0).obj E ≅ J.obj (H.obj E),
      let π := (t.truncGEπ 0).app E ≫ e.hom
      H.map π ≫ HJ.hom.app (H.obj E) = 𝟙 (H.obj E) ∧
        τ = π ≫ J.map (H.map τ ≫ HJ.hom.app M) := by
  intro H J HJ t
  obtain ⟨e, he⟩ := traceTruncationComparison E
  refine ⟨e, he, ?_⟩
  have hφ := t.π_descTruncGE τ 0
  obtain ⟨a, ha⟩ : ∃ a, J.map a = e.inv ≫ t.descTruncGE τ 0 :=
    ⟨J.preimage _, J.map_preimage _⟩
  have hτ : τ = ((t.truncGEπ 0).app E ≫ e.hom) ≫ J.map a := by
    rw [ha, Category.assoc, Iso.hom_inv_id_assoc, hφ]
  have hn := HJ.hom.naturality a
  simp only [Functor.comp_map, Functor.id_map] at hn
  have key : H.map τ ≫ HJ.hom.app M = a := by
    rw [hτ, H.map_comp, Category.assoc, hn, ← Category.assoc, he, Category.id_comp]
  show τ = ((t.truncGEπ 0).app E ≫ e.hom) ≫ J.map (H.map τ ≫ HJ.hom.app M)
  rw [key]
  exact hτ

section NodalTraceAssembly

set_option quotPrecheck false in
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
set_option quotPrecheck false in
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

set_option quotPrecheck false in
local notation "Rel[" sq ", " g ", " τ ", " τ' "]" =>
  nodalDirectImageBaseChange sq ≫ τ' = (L[g]).map τ ≫ can[g]

private theorem derivedDirectImageMap_id {S C : Scheme.{u}} (f : C ⟶ S) (w : CommSq (𝟙 C) f f (𝟙 S))
    (ω : DerivedCategory C.Modules) (τ : R[f].obj ω ⟶ derivedStructureSheaf S) :
    derivedDirectImageMap w ((schemeDerivedPullbackId C).hom.app ω) ≫ τ = L[𝟙 S].map τ ≫ can[𝟙 S] := by
  rw [derivedDirectImageMap_comp_iff, ← Category.assoc, derivedPushforwardBaseChange_id f w,
    derivedPullbackStructureSheafIso_id]
  exact ((schemeDerivedPullbackId S).hom.naturality τ).symm

private theorem nodalDirectImageBaseChange_id {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f]
    (τ : E[C, f] ⟶ derivedStructureSheaf S) : Rel[IsPullback.id_horiz f, 𝟙 S, τ, τ] := by
  have h₂ : nodalShiftedLineMap (IsPullback.id_horiz f) =
      (schemeDerivedPullbackId C).hom.app (NodalComplex[C].obj DualizingLine[f]) := by
    rw [nodalShiftedLineMap_eq]
    exact shift_id _ _
      ((ExistsUnique.exists schemeNodalDualizingLine_baseChange.{u}).choose_spec.2.2.2.1 f
        inferInstance)
  rw [nodalDirectImageBaseChange_eq _ (CommSq.mk (IsPullback.id_horiz f).w), h₂]
  exact derivedDirectImageMap_id f _ _ τ

private theorem nodalDirectImageBaseChange_comp {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S}
    {g : S' ⟶ S} {g' : C' ⟶ C} {f' : C' ⟶ S'} {h : S'' ⟶ S'} {h' : C'' ⟶ C'} {f'' : C'' ⟶ S''}
    [PrestableFamily f] [PrestableFamily f'] [PrestableFamily f''] (sq : IsPullback g' f' f g)
    (sq' : IsPullback h' f'' f' h) :
    L[h].map (nodalDirectImageBaseChange sq) ≫ nodalDirectImageBaseChange sq' =
      (derivedPullbackComp h g).hom.app E[C, f] ≫
        nodalDirectImageBaseChange (sq'.paste_horiz sq) := by
  have hd : L[h'].map (nodalShiftedLineMap sq) ≫ nodalShiftedLineMap sq' =
      (derivedPullbackComp h' g').hom.app (NodalComplex[C].obj DualizingLine[f]) ≫
        nodalShiftedLineMap (sq'.paste_horiz sq) := by
    rw [nodalShiftedLineMap_eq, nodalShiftedLineMap_eq, nodalShiftedLineMap_eq]
    exact shift_comp g' h' _ _ _
      ((ExistsUnique.exists schemeNodalDualizingLine_baseChange.{u}).choose_spec.2.2.2.2.1
        inferInstance sq sq').1
  rw [nodalDirectImageBaseChange_eq sq (CommSq.mk sq.w),
    nodalDirectImageBaseChange_eq sq' (CommSq.mk sq'.w),
    nodalDirectImageBaseChange_eq _ (CommSq.mk (sq'.paste_horiz sq).w)]
  exact derivedDirectImageMap_comp _ _ _ _ _ _ hd

private theorem nodalAmplitudeZero {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S]
    [QuasiSeparatedSpace S] [PrestableFamily f] :
    ((DerivedCategory.homologyFunctor S.Modules 0).obj E[C, f]).IsQuasicoherent ∧
      (E[C, f]).IsLE 0 := by
  obtain ⟨_, _⟩ := nodalTotalSpace_compact f
  obtain ⟨h₁, -, h₂⟩ := nodalDirectImageAmplitude f
  exact ⟨h₁ 0, h₂⟩

private theorem nodalEmbeddedCharts {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S]
    [QuasiSeparatedSpace S] [PrestableFamily f] (s : S) :
    ∃ (R : CommRingCat.{u}) (q : Spec R ⟶ S) (v : Spec R),
      Etale q ∧ q v = s ∧ HasNodalEmbedding (Limits.pullback.snd f q) := by
  obtain ⟨_, _⟩ := nodalTotalSpace_compact f
  obtain ⟨R, a, v, ha, hv, c, i, hi, hi'⟩ := nodalEtaleProjectiveCharts f s
  exact ⟨R, a, v, ha, hv, HasNodalEmbedding.of_closedImmersion c i hi hi'⟩

end NodalTraceAssembly

/-- The relative-duality trace of the shifted nodal line and its base-change square.
Pullback squares with isomorphisms as horizontal arrows include changes of family by
isomorphisms. Pasting with these squares also compares different models of a base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change"]
theorem schemeNodalTraceBaseChange :
    let shiftedLineMap {C C' : Scheme.{u}} (g' : C' ⟶ C) {L : C.Modules} {L' : C'.Modules}
        (β : (pullback g').obj L ⟶ L') :=
      α[g'].app (OneTerm[C].obj L) ≫ DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
          (ComplexShape.up ℤ) (-1)).app L).hom ≫ OneTerm[C'].map β)
    let b {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
        {f' : C' ⟶ S'} (hf : PrestableFamily f) (sq : IsPullback g' f' f g) :
        letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
        (pullback g').obj (@schemeNodalDualizingLine S S C (𝟙 S) f f (Category.comp_id f) hf) ≅
          DualizingLine[f'] :=
      (ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose hf sq
    ∃ tr : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f],
        R[f].obj (NodalComplex[C].obj DualizingLine[f]) ⟶
          derivedStructureSheaf S,
      ∃ ι : ∀ S : Scheme.{u}, L[𝟙 S] ≅ 𝟭 (DerivedCategory S.Modules),
      (∀ (S : Scheme.{u}) (K : CochainComplex S.Modules ℤ),
        let e := (NatIso.mapHomologicalComplex (pullbackId S) (ComplexShape.up ℤ)) ≪≫
          Functor.mapHomologicalComplexIdIso S.Modules (ComplexShape.up ℤ)
        (ι S).hom.app (DerivedCategory.Q.obj K) =
          α[𝟙 S].app K ≫ DerivedCategory.Q.map (e.hom.app K)) ∧
      (∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
          [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f],
        let ω := (DerivedCategory.singleFunctor C.Modules (-1)).obj
          DualizingLine[f]
        let E := R[f].obj ω
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor S.Modules i).obj E).IsQuasicoherent) ∧
        E.IsGE (-1) ∧ E.IsLE 0 ∧
        (∀ K : DerivedCategory C.Modules,
          (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
          Function.Bijective (fun t : K ⟶ ω =>
            R[f].map t ≫ tr f)) ∧
        (let H := DerivedCategory.homologyFunctor S.Modules 0
         let J := DerivedCategory.singleFunctor S.Modules 0
         let HJ := DerivedCategory.singleFunctorCompHomologyFunctorIso S.Modules 0
         let t := DerivedCategory.TStructure.t (C := S.Modules)
         ∃ e : (t.truncGE 0).obj E ≅ J.obj (H.obj E),
           let π := (t.truncGEπ 0).app E ≫ e.hom
           H.map π ≫ HJ.hom.app (H.obj E) = 𝟙 (H.obj E) ∧
             tr f = π ≫ J.map
               (H.map (tr f) ≫ HJ.hom.app (SheafOfModules.unit S.ringCatSheaf)))) ∧
      (∀ {S C S' C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
          [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
          (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
          [CompactSpace S'] [QuasiSeparatedSpace S'],
        letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
        let L := DualizingLine[f]
        let ω := NodalComplex[C].obj L
        let c := (Comparison[f, f', g, g', sq]).app ω
        let d := shiftedLineMap g' (b (inferInstance : PrestableFamily f) sq).hom
        IsIso c ∧ IsIso d ∧
          c ≫ R[f'].map d ≫ tr f' =
            L[g].map (tr f) ≫ (derivedPullbackStructureSheafIso g).hom) ∧
      (∀ {S C S' C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
          [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
          (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
          [CompactSpace S'] [QuasiSeparatedSpace S'] [AlgebraicGeometry.Flat g],
        SchemeEtaleZariski.IsSchemeDerivedFlatBaseChangeComparison f g f' g' sq
          (NodalComplex[C].obj DualizingLine[f])) ∧
      (∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f],
        let sq := IsPullback.id_horiz f
        let L := DualizingLine[f]
        let ω := NodalComplex[C].obj L
        shiftedLineMap (𝟙 C) (b (inferInstance : PrestableFamily f) sq).hom =
          (ι C).hom.app ω ∧
        (Comparison[f, f, 𝟙 S, 𝟙 C, sq]).app ω ≫
            R[f].map ((ι C).hom.app ω) =
          (ι S).hom.app (R[f].obj ω) ∧
        (derivedPullbackStructureSheafIso (𝟙 S)).hom =
          (ι S).hom.app (derivedStructureSheaf S)) ∧
      (∀ {S C S' C' S'' C'' : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f]
          (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
          (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
          (sq' : IsPullback h' f'' f' h),
        letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
        let sq'' : IsPullback (h' ≫ g') f'' f (h ≫ g) := sq'.paste_horiz sq
        let L := DualizingLine[f]
        let ω := NodalComplex[C].obj L
        let E := R[f].obj ω
        let d := shiftedLineMap g' (b (inferInstance : PrestableFamily f) sq).hom
        let d' := shiftedLineMap h' (b (inferInstance : PrestableFamily f') sq').hom
        let d'' := shiftedLineMap (h' ≫ g') (b (inferInstance : PrestableFamily f) sq'').hom
        let c := Comparison[f, f', g, g', sq]
        let c' := Comparison[f', f'', h, h', sq']
        let c'' := Comparison[f, f'', h ≫ g, h' ≫ g', sq'']
        L[h'].map d ≫ d' =
          (derivedPullbackComp h' g').hom.app ω ≫ d'' ∧
        L[h].map (derivedPullbackStructureSheafIso g).hom ≫
            (derivedPullbackStructureSheafIso h).hom =
          (derivedPullbackComp h g).hom.app (derivedStructureSheaf S) ≫
            (derivedPullbackStructureSheafIso (h ≫ g)).hom ∧
        L[h].map (c.app ω) ≫ c'.app (L[g'].obj ω) ≫
            R[f''].map ((derivedPullbackComp h' g').hom.app ω) =
          (derivedPullbackComp h g).hom.app E ≫ c''.app ω) ∧
      (∀ {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
          (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
          {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
          (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
          (hi : i ≫ projToSpec R M = f),
        let ω := NodalComplex[C].obj DualizingLine[f]
        ∀ τ : R[f].obj ω ⟶ derivedStructureSheaf _,
          IsProjectiveNodalTrace c basis f i hi τ ↔ τ = tr f) ∧
      (∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
          [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f] (s : S),
        ∃ (R : CommRingCat.{u}) (a : Spec R ⟶ S) (v : Spec R), Etale a ∧ a v = s ∧
          ∃ c : ℕ, let M := ULift.{u} (Fin (c + 1 + 1)) → R
            ∃ i : Limits.pullback f a ⟶ Proj (homogeneousSubmodule R M),
              IsClosedImmersion i ∧ i ≫ projToSpec R M = Limits.pullback.snd f a) ∧
      (∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
          [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
          {I : Type u} (U : I → Scheme.{u}) (a : ∀ i, U i ⟶ S)
          [∀ i, CompactSpace (U i)] [∀ i, QuasiSeparatedSpace (U i)] [∀ i, Etale (a i)]
          (_cover : ∀ s : S, ∃ (i : I) (x : U i), a i x = s),
        let L := DualizingLine[f]
        let ω := NodalComplex[C].obj L
        ∀ τ : R[f].obj ω ⟶ derivedStructureSheaf S,
          (∀ i : I,
            let g := a i
            let g' := Limits.pullback.fst f g
            let f' := Limits.pullback.snd f g
            let sq := IsPullback.of_hasPullback f g
            let b_g := b (inferInstance : PrestableFamily f) sq
            (Comparison[f, f', g, g', sq]).app ω ≫
                R[f'].map (shiftedLineMap g' b_g.hom) ≫
                tr f' =
              L[g].map τ ≫ (derivedPullbackStructureSheafIso g).hom) ↔
            τ = tr f) := by
  intro shiftedLineMap b
  -- The chosen base change of the nodal line: identity and pasting.
  have hbSpec := (ExistsUnique.exists schemeNodalDualizingLine_baseChange.{u}).choose_spec
  obtain ⟨-, -, -, hbId, hbPaste, -⟩ := hbSpec
  obtain ⟨tr, hbij', hsq', hchart⟩ := exists_nodalTrace_of_baseChange.{u}
    (fun sq => nodalDirectImageBaseChange_isIso sq)
    (fun f _ => nodalDirectImageBaseChange_id f)
    (fun sq sq' => nodalDirectImageBaseChange_comp sq sq') (fun f _ _ _ => nodalAmplitudeZero f)
    (fun f _ _ _ => nodalEmbeddedCharts f)
  have hbij : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (K : DerivedCategory C.Modules),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ NodalComplex[C].obj DualizingLine[f] =>
        R[f].map t ≫ tr f) := fun f _ _ _ _ _ => hbij' f
  have hsq : ∀ {S C S' C' : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [CompactSpace C]
      [QuasiSeparatedSpace S] [QuasiSeparatedSpace C] [PrestableFamily f]
      (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S') (sq : IsPullback g' f' f g)
      [CompactSpace S'] [QuasiSeparatedSpace S'],
      letI : PrestableFamily f' := PrestableFamily.of_isPullback sq
      (Comparison[f, f', g, g', sq]).app (NodalComplex[C].obj DualizingLine[f]) ≫
          R[f'].map (Shift[C, C', g', DualizingLine[f],
            (b (inferInstance : PrestableFamily f) sq).hom]) ≫ tr f' =
        L[g].map (tr f) ≫ (derivedPullbackStructureSheafIso g).hom := by
    intro S C S' C' f _ _ _ _ _ g g' f' sq _ _
    haveI : PrestableFamily f' := PrestableFamily.of_isPullback sq
    have h := hsq' sq
    rw [nodalDirectImageBaseChange_eq sq (CommSq.mk (CommSq.w (IsPullback.toCommSq sq))),
      derivedDirectImageMap_comp_iff, nodalShiftedLineMap_eq] at h
    exact h
  have huniq := @nodalTrace_etaleCover_unique.{u} b tr hbij hsq
  refine ⟨tr, fun S => schemeDerivedPullbackId S, fun S K => schemeDerivedPullbackId_hom_app_Q S K,
    ?_, ?_, @nodalLineFlatBaseChangeAgreement, ?_, ?_, hchart, @nodalEtaleProjectiveCharts, huniq⟩
  · intro S C f _ _ _ _ _
    obtain ⟨hqc, hge, hle⟩ := nodalDirectImageAmplitude f
    have : (R[f].obj (NodalComplex[C].obj DualizingLine[f])).IsLE 0 := hle
    exact ⟨hqc, hge, hle, hbij f, truncation_factor _ _ (tr f)⟩
  · intro S C S' C' f i₁ i₂ i₃ i₄ i₅ g g' f' sq i₆ i₇
    exact ⟨nodalLineDerivedBaseChangeIsIso f g g' f' sq,
      nodalLineShiftIsIso f g' (b (inferInstance : PrestableFamily f) sq), hsq f g g' f' sq⟩
  · intro S C f i
    exact ⟨shift_id _ _ (hbId f i), derivedPushforwardBaseChange_id f _ _,
      derivedPullbackStructureSheafIso_id S⟩
  · intro S C S' C' S'' C'' f i g g' f' sq h h' f'' sq'
    exact ⟨shift_comp g' h' _ _ _ (hbPaste i sq sq').1,
      (Scheme.Modules.derivedPullbackStructureSheafIso_comp h g).symm,
      (Iso.inv_comp_eq ((derivedPullbackComp h g).app (R[f].obj _))).mp
        (Scheme.Modules.derivedPushforwardBaseChange_paste f f' f'' g g' h h'
          sq.w sq'.w (sq'.paste_horiz sq).w _
          (ih := _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor h)
          (ig' := _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor g'))⟩

end HodgeAtoms

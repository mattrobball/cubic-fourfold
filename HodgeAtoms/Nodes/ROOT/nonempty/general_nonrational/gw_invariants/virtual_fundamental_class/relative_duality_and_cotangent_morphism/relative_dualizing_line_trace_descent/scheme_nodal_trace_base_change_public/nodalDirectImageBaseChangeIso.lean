module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_derived_base_change_iso
import HodgeAtoms.Nodes.def.SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal.scheme_derived_pullback_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange

public section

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

/-- The derived pullback of the nodal line, placed in one degree, is computed by the
ordinary pullback. -/
private theorem nodalLineDerivedPullbackCounitIsIso {S C C' : Scheme.{u}} (f : C ⟶ S)
    [PrestableFamily f] (g' : C' ⟶ C) :
    IsIso (α[g'].app (OneTerm[C].obj DualizingLine[f])) := by
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C DualizingLine[f] :=
    schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)
  have := TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := DualizingLine[f])
  have hflatL : _root_.Flat.{u} C.sheaf DualizingLine[f] := by
    letI : Closed DualizingLine[f] :=
      (Scheme.Modules.instMonoidalClosed C).closed DualizingLine[f]
    let D : C.Modules := (ihom DualizingLine[f]).obj (MonoidalCategoryStruct.tensorUnit C.Modules)
    letI : ExactPairing D DualizingLine[f] :=
      TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := DualizingLine[f])
    letI : ExactPairing DualizingLine[f] D := BraidedCategory.exactPairing_swap D _
    letI : (MonoidalCategory.tensorLeft DualizingLine[f]).IsRightAdjoint :=
      (tensorLeftAdjunction DualizingLine[f] D).isRightAdjoint
    exact (exactFunctor_iff (C := C.Modules) (D := C.Modules)
      (MonoidalCategory.tensorLeft DualizingLine[f])).2 ⟨inferInstance, inferInstance⟩
  have hflat0 : ∀ M : C.Modules, Limits.IsZero M → _root_.Flat.{u} C.sheaf M := by
    intro M hM
    have e : (Functor.const C.Modules).obj M ≅ MonoidalCategory.tensorLeft M :=
      NatIso.ofComponents
        (fun Y => hM.iso (Functor.map_isZero (MonoidalCategory.tensorRight Y) hM))
        (fun {Y Y'} φ => hM.eq_of_src _ _)
    have hG : Limits.IsZero ((Functor.const C.Modules).obj M) :=
      (Functor.isZero_iff _).2 (fun Y => hM)
    have : Limits.PreservesFiniteLimits ((Functor.const C.Modules).obj M) :=
      ⟨fun {J} _ _ => ((Functor.const C.Modules).obj M).preservesLimitsOfShape_of_isZero hG J⟩
    have : Limits.PreservesFiniteColimits ((Functor.const C.Modules).obj M) :=
      ⟨fun {J} _ _ => ((Functor.const C.Modules).obj M).preservesColimitsOfShape_of_isZero hG J⟩
    exact (exactFunctor_iff (MonoidalCategory.tensorLeft M)).2
      ⟨Limits.preservesFiniteLimits_of_natIso e, Limits.preservesFiniteColimits_of_natIso e⟩
  have hflat : ∀ n, _root_.Flat.{u} C.sheaf
      (((CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f]).X n) := by
    intro n
    by_cases hn : n = -1
    · subst hn
      rw [HomologicalComplex.single_obj_X_self]
      exact hflatL
    · exact hflat0 _ (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
  have hkflat : CochainComplex.IsKFlat
      ((CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f]) := by
    have hex : exactFunctor C.Modules C.Modules
        (MonoidalCategory.tensorLeft DualizingLine[f]) := hflatL
    have : Limits.PreservesFiniteLimits (MonoidalCategory.tensorLeft DualizingLine[f]) :=
      ((exactFunctor_iff (C := C.Modules) (D := C.Modules)
        (MonoidalCategory.tensorLeft DualizingLine[f])).mp hex).1
    have : Limits.PreservesFiniteColimits (MonoidalCategory.tensorLeft DualizingLine[f]) :=
      ((exactFunctor_iff (C := C.Modules) (D := C.Modules)
        (MonoidalCategory.tensorLeft DualizingLine[f])).mp hex).2
    exact CochainComplex.isKFlat_single_of_flat _ _
  have h := schemeDerivedPullbackCounitIso g'
    (fun K : CochainComplex C.Modules ℤ =>
      CochainComplex.IsKFlat K ∧ ∀ n, _root_.Flat.{u} C.sheaf (K.X n))
    (fun K => K.property)
    ⟨(CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f], hkflat, hflat⟩
  have h' : IsIso (L[g'].map ((DerivedCategory.quotientCompQhIso C.Modules).hom.app
        ((CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f])) ≫
      α[g'].app ((CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f]) ≫
      (DerivedCategory.quotientCompQhIso C'.Modules).inv.app
        (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f]))) := h
  have : IsIso ((DerivedCategory.quotientCompQhIso C.Modules).hom.app
      ((CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f])) :=
    ⟨⟨(DerivedCategory.quotientCompQhIso _).inv.app _, Iso.hom_inv_id_app _ _,
      Iso.inv_hom_id_app _ _⟩⟩
  have : IsIso ((DerivedCategory.quotientCompQhIso C'.Modules).inv.app
      (((Scheme.Modules.pullback g').mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor C.Modules (-1)).obj DualizingLine[f]))) :=
    ⟨⟨(DerivedCategory.quotientCompQhIso _).hom.app _, Iso.inv_hom_id_app _ _,
      Iso.hom_inv_id_app _ _⟩⟩
  exact (isIso_comp_right_iff _ _).mp ((isIso_comp_left_iff _ _).mp h')


/-- The shifted comparison of the nodal line along an isomorphism is an isomorphism. -/
theorem nodalLineShiftIsIso {S C C' : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f]
    (g' : C' ⟶ C) {L' : C'.Modules} (β : (pullback g').obj DualizingLine[f] ≅ L') :
    IsIso (Shift[C, C', g', DualizingLine[f], β.hom]) := by
  have := nodalLineDerivedPullbackCounitIsIso f g'
  infer_instance

/-- A prestable family over a quasi-compact quasi-separated base has such a total space. -/
theorem nodalTotalSpace_compact {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S]
    [QuasiSeparatedSpace S] [PrestableFamily f] : CompactSpace C ∧ QuasiSeparatedSpace C :=
  ⟨QuasiCompact.compactSpace_of_compactSpace f, quasiSeparatedSpace_of_quasiSeparated f⟩

/-- The comparison map on direct images of the nodal lines of a Cartesian square of prestable
families over quasi-compact quasi-separated schemes is an isomorphism. -/
theorem nodalDirectImageBaseChange_isIso {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} [PrestableFamily f] [PrestableFamily f'] [CompactSpace S]
    [QuasiSeparatedSpace S] [CompactSpace S'] [QuasiSeparatedSpace S']
    (sq : IsPullback g' f' f g) : IsIso (nodalDirectImageBaseChange sq) := by
  obtain ⟨_, _⟩ := nodalTotalSpace_compact f
  have h₂ : IsIso (nodalShiftedLineMap sq) := by
    rw [nodalShiftedLineMap_eq]
    exact nodalLineShiftIsIso f g' _
  rw [nodalDirectImageBaseChange_eq sq (CommSq.mk sq.w)]
  exact derivedDirectImageMap_isIso _ _ (nodalLineDerivedBaseChangeIsIso f g g' f' sq) h₂

end HodgeAtoms

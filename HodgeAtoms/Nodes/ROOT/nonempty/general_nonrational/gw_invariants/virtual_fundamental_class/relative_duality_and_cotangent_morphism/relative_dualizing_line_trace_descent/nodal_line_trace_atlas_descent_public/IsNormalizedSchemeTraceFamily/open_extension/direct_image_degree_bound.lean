module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_direct_image_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.open_extension.module_hom_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.IsNormalizedSchemeTraceFamily.open_extension.homology_restriction
import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedBaseChangeGlobal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_derived_base_change_is_iso_of_stacks

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "Ls[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "Rs[" f "]" => Stacks.Duality.derivedPushforward f
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]
local notation "Es[" C "," p "]" => Functor.obj Rs[p] As[C,p]

open Scheme.Modules (derivedPushforwardBaseChange restrictFunctor)

/-- A module whose restrictions to all affine opens are zero is zero. -/
private theorem isZero_of_restrict_affine {T : Scheme.{u}} (M : T.Modules)
    (h : ∀ {U : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] [IsAffine U],
      IsZero ((restrictFunctor j).obj M)) : IsZero M := by
  obtain ⟨m, -, hm⟩ := existsUnique_hom_restrict_of_affine M M (fun {U} j _ _ => 0)
    (fun {V U} i j _ _ _ _ => (h (i ≫ j)).eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  exact (hm _ fun {U} j _ _ => (h j).eq_of_src _ _).trans
    (hm _ fun {U} j _ _ => (h j).eq_of_src _ _).symm

/-- The shifted line comparison along an open immersion is an isomorphism. -/
private theorem isIso_schemeShiftedLinePullback {C T C' T' : Scheme.{u}}
    (p : C ⟶ T) (r : C' ⟶ T') (g : T' ⟶ T) (k : C' ⟶ C) [IsOpenImmersion k]
    (sq : IsPullback k r p g) (hp : PrestableFamily p) :
    IsIso (schemeShiftedLinePullback p r g k sq hp) := by
  rw [schemeShiftedLinePullback_def]
  let _ := (Scheme.Modules.hasAbsoluteLeftDerivedPullback k).choose
  let K := (CochainComplex.singleFunctor C.Modules (-1)).obj ωs[p]
  obtain ⟨γ, hγ⟩ := exists_derivedPullback_iso_restrict.{u} k
  have hα := hγ K
  rw [← IsIso.comp_inv_eq] at hα
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ inferInstance
  rw [← hα]
  infer_instance

/-- The base change comparison along an open immersion of the base is an isomorphism. -/
private theorem isIso_baseChange_openImmersion {C T C' T' : Scheme.{u}}
    (p : C ⟶ T) (r : C' ⟶ T') (g : T' ⟶ T) (k : C' ⟶ C) [IsOpenImmersion g]
    (sq : IsPullback k r p g) (M : DerivedCategory C.Modules) :
    IsIso ((derivedPushforwardBaseChange p r g k ⟨sq.w⟩).app M) :=
  schemeDerivedPushforwardBaseChange_isIso_of_stacks p g k r sq.w M
    (Stacks.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersion k r p g sq M)

/-- Over any base the direct image of the shifted dualizing line of a prestable family has no
cohomology in positive degrees. -/
theorem isLE_nodalDirectImage {C T : Scheme.{u}} (p : C ⟶ T) [hp : PrestableFamily p] :
    DerivedCategory.IsLE Es[C,p] 0 := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  refine isZero_of_restrict_affine _ fun {U} j _ _ => ?_
  obtain ⟨β, -⟩ := exists_homology_derivedPullback_restrict.{u} i
  let k := pullback.fst p j
  let r := pullback.snd p j
  have sq : IsPullback k r p j := IsPullback.of_hasPullback p j
  have hr : PrestableFamily r := PrestableFamily.of_isPullback sq
  have : CompactSpace ↥(pullback p j) := QuasiCompact.compactSpace_of_compactSpace r
  have : QuasiSeparatedSpace ↥(pullback p j) := quasiSeparatedSpace_of_quasiSeparated r
  have hle : DerivedCategory.IsLE Es[pullback p j,r] 0 := (nodalDirectImageAmplitude r).2.2
  have : IsOpenImmersion k := inferInstance
  have h1 := isIso_baseChange_openImmersion p r j k sq As[C,p]
  have h2 := isIso_schemeShiftedLinePullback p r j k sq hp
  let e : Ls[j].obj Es[C,p] ≅ Es[pullback p j,r] :=
    @asIso _ _ _ _ _ h1 ≪≫ Rs[r].mapIso (@asIso _ _ _ _ _ h2)
  exact (DerivedCategory.isZero_of_isLE Es[pullback p j,r] 0 i hi).of_iso
    (((β j).app Es[C,p]).symm ≪≫ (DerivedCategory.homologyFunctor U.Modules i).mapIso e)

end HodgeAtoms

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.etale_dual.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.direct_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.qc_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.single_dual
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Der[" X "]" => DerivedCategory (Mod[X])
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

open Opposite TauCeti.AlgebraicGeometry.Spaces
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local irreducible] instCategoryDerivedCategory inducedEtaleRingedToposMorphism
set_option cleanup.letToHave false

/-- The dual tangent index is quasi-coherent before choosing a two-term resolution. -/
theorem mixedIntrinsicQcoh {Y U M : StackInGroupoids.{0}}
    (F : StackInGroupoids.Hom U Y) (π : StackInGroupoids.Hom U M)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (Ω : Mod[Y]) (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hf : IsRepresentableWith (fun _ _ _ => True) π) (hc : hasAffineNodalSchemeCharts π)
    {tr : SchemeNodalTraceFamily.{0}} (htr : IsNormalizedSchemeTraceFamily tr) :
    IsDmSmallQcoh hM (relativeMapObstructionComplex F π hY hU hM Ω) := by
  let FE := inducedEtaleRingedToposMorphism F hY hU
  let P := modulePullback (Ret[Y]) (Ret[U]) FE
  let := TauCeti.SheafOfModules.monoidalClosed (Ret[Y])
  let tangent := (ihom Ω).obj (SheafOfModules.unit (ringCatSheaf (Ret[Y])))
  let L := dmStackDerivedPullback F hY hU
  let := derivedSheafMonoidalClosedData (Ret[Y])
  let Ω₀ := (Single[Y]).obj Ω
  let V := L.obj ((ihom Ω₀).obj (𝟙_ Der[Y]))
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have hT : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) tangent := by
    have := hΩ.1
    have := hΩ.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit Ω
  have ht := singlePullbackIsIsoOfFiniteLocallyFree
    (Ret[Y]) (Ret[U]) FE tangent hT
  obtain ⟨e⟩ := ringedSiteSingleDualIso (Ret[Y]) Ω hΩ
  let eV : V ≅ (Single[U]).obj (P.obj tangent) :=
    L.mapIso e ≪≫ asIso (ringedToposSinglePullbackComparison FE 0 tangent)
  have hP := isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree
    (Ret[Y]) (Ret[U]) FE hT
  obtain ⟨B, ⟨b⟩⟩ := nodalDirectImage_perfect_of_affineCharts π s hU hM hf hc tr htr _ hP
  let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
  let := derivedSheafMonoidalClosedData (Ret[M])
  let D := (etalePerfectDual M hM).obj (op B)
  let eqv := etaleDerivedModuleEquivalence M hM
  obtain ⟨d⟩ := etalePerfectDual_obj_iso M hM B
  let V' := L.obj ((letI := (derivedSheafMonoidalClosed (Ret[Y])).some;
    (@ihom _ _ _ Ω₀ _).obj (𝟙_ Der[Y])))
  let inner := ihomObjUnitIsoOfInstances (derivedSheafMonoidalClosedData (Ret[Y]))
    ((derivedSheafMonoidalClosed (Ret[Y])).some) Ω₀
  let comparison := R.mapIso ((L.mapIso inner).symm ≪≫ eV) ≪≫ b
  let j : eqv.functor.obj D.obj.obj ≅ relativeMapObstructionComplex F π hY hU hM Ω :=
    d ≪≫ (MonoidalClosed.internalHom.mapIso (Iso.op comparison)).app (𝟙_ Der[M]) ≪≫
      ihomObjUnitIsoOfInstances (derivedSheafMonoidalClosedData (Ret[M]))
        ((derivedSheafMonoidalClosed (Ret[M])).some) (R.obj V')
  refine (isDmSmallQcoh_iff hM _).mpr ?_
  apply (etaleQcDerivedSubcategory_iff M hM _).mp
  let z := eqv.unitIso.app D.obj.obj ≪≫ eqv.inverse.mapIso j
  let e₀ := (structureSheafDerivedModuleEquivalence M hM).choose_spec.choose_spec.choose
  have hiff := (structureSheafDerivedModuleEquivalence M hM).choose_spec.choose_spec.choose_spec.2
  refine (hiff _).mpr fun i => ?_
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf (Ret[M]))).prop_of_iso
    ((@DerivedCategory.homologyFunctor (Mod[M]) _ _ (HasDerivedCategory.standard _) i).mapIso
      (e₀.functor.mapIso z)) ((hiff _).mp D.obj.property i)

end HodgeAtoms.Stack

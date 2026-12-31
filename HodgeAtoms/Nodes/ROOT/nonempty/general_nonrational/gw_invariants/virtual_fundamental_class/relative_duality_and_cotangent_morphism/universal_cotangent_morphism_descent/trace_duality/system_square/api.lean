module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.perfect_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] derivedSheafMonoidalClosedData
attribute [local instance] pullback_symmetric_monoidal

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
set_option quotPrecheck false in
local notation "Perfect[" X "]" => (etaleLocallyPerfect (StackInGroupoids.toSchPseudofunctor X)).FullSubcategory

local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)

/-- Compatibility with the descended trace on the base-changed family. -/
theorem etaleTraceSquare_of_system
    {X S Y : StackInGroupoids.{0}} {T : Scheme.{0}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom (schemeStack T) S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y (schemeStack T)}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford (schemeStack T))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hc : hasAffineNodalSchemeCharts f) (hc' : hasAffineNodalSchemeCharts q)
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (V : Mod[X]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (hP : ∃ P' : Perfect[S],
      Nonempty ((R(E[f,hS,hX])).obj ((Single[X]).obj V) ≅
        (etaleDerivedModuleEquivalence S hS).functor.obj P'.obj.obj))
    :
    let D := (system.descent f hX hS hc).data
    let D' := (system.descent q hY hT hc').data
    let H := (Shift[X]).obj D.line
    let H' := (Shift[Y]).obj D'.line
    let b := system.lineBaseChange sq hX hS hY hT hc hc'
    let ℓ := shiftedLinePullback E[k,hX,hY] D.line D'.line b.hom
    EtaleTraceDualityBaseChangeSquare sq hX hS hY hT ((Single[X]).obj V) H H'
      ℓ D.trace D'.trace := by
  intro D D' H H' b ℓ
  haveI := D.invertible
  have hD : SheafOfModules.isFiniteLocallyFree (Oet[X]) D.line :=
    ⟨inferInstance, inferInstance⟩
  have bc := nodalCartesianDerivedComparison_isIso_of_etale sq hX hS hY hT hf hg
  refine etaleTraceDualityBaseChangeSquare_of_perfect sq hX hS hY hT V hV hP H H'
    ℓ D.trace D'.trace (shiftedLinePullback_isIso_of_finiteLocallyFree _ _ _ b hD)
    (bc _) (bc _) ?_
  rw [← nodalCartesianDerivedComparison_eq_mate sq hX hS hY hT H, ← Category.assoc]
  exact (system.traceBaseChange sq hX hS hY hT hc hc').2

end HodgeAtoms

module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential_model.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundleNativeMate
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "ModE[" T "]" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
local notation "E[" U "]" => etaleZariskiRingedToposMorphism U
local notation "L[" U "]" => nativeZariskiModuleLift U
set_option quotPrecheck false in
local notation "η[" T ", " M ", " W ", " s "]" =>
  ((PresheafOfModules.sheafificationAdjunction (𝟙 _)).unit.app
    ((nativeZariskiPresheafLift T).obj M)).app (op (AsSmall.equiv.functor.obj W)) (ULift.up s)

/-- An étale realization with its adjoint identification and the resulting equivalences
on sections of ordinary opens. -/
structure schemeOpenRealization {U : Scheme.{0}} (M : U.Modules) (A : ModE[U]) where
  iso : (normalChartEtaleModule U).obj M ≅ A
  lift : (L[U]).obj M ≅ (Sheaf.moduleDirectImage (E[U])).obj A
  adj : (Sheaf.modulePullbackDirectImageAdjunction _ _ (E[U])).homEquiv
    ((L[U]).obj M) A iso.hom = lift.hom
  sections : ∀ W : U.Opens, Γ(M, W) ≃+ A.val.obj (op ((opensEtaleObjects U).obj W))
  unit : ∀ W (s : Γ(M, W)),
    lift.hom.val.app (op (AsSmall.equiv.functor.obj W)) (η[U, M, W, s]) = sections W s

end HodgeAtoms.Stack

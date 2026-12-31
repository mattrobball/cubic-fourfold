module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.dmCohomGroupToSchemeCharts_bijective.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pull_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_chart.api

public noncomputable section
namespace HodgeAtoms.Stack
universe u v w
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)


set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

/-- For a degree-zero class represented by an ordinary section, its signed value on each scheme chart of an algebraic space over the test stack is obtained by pulling the section back, evaluating on one, and applying the coefficient comparison and the same sign. -/
theorem dmCohomClassInFixedSource_zero_section
    {Y T P : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {F : Sheaf (Et X) AddCommGrpCat.{1}}
    (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X r A J) ≅ F)
    (x : dmCohomGroup hY hT hP f π A J 0) :
    let hX := algebraicSpace_isDeligneMumford X
    let M := dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J
    let g := inducedEtaleRingedToposMorphism r hP hX
    let G := modulePullback (Ret[P]) (Ret[ofAlgSpace X]) g
    letI := modulePullbackMonoidal (Ret[P]) (Ret[ofAlgSpace X]) g
    letI : HasExt.{1} (Sheaf (Et X) AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
    ∀ (σ : 𝟙_ (DifferentialStackModules P) ⟶ M),
      x = (etaleDerivedTensorUnitIso P).hom ≫ (S₀[P]).map σ →
    ∀ (sign : Bool) (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)),
    let D := dmCohomClassInFixedSource hY hT hP f π X r A J e 0 x
    let u := Functor.LaxMonoidal.ε G ≫ G.map σ
    let v := e.hom.hom.app (op V) (u.val.app (op V.object)
      (1 : (ringCatSheaf (Ret[ofAlgSpace X])).obj.obj (op V.object)))
    F.ΓRes (op V) (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafΓAdj (Et X) AddCommGrpCat.{1}).homEquiv _ F
        (Abelian.Ext.addEquiv₀ (if sign then -D else D)))) = if sign then -v else v := by
  refine fun σ hx sign V => ?_
  subst x
  refine dmTraceKernel_signed_ΓRes F (op V) _ _ sign ?_
  dsimp only [dmCohomClassInFixedSource]
  rw [dmCohomGroupToSchemeCharts_apply]
  exact dmCohomClass_zero_chart X F (ringCatSheaf (Ret[ofAlgSpace X])) _ e.hom _ _
    (dmTraceKernel_pull_section hP (algebraicSpace_isDeligneMumford X) r σ) V

end HodgeAtoms.Stack

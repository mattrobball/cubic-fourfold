module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.abelian_fixed_source.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

universe u

/-- A representative of the restricted tensor coefficient map acts on a chart
by the specified comparison, evaluated at the same section. -/
theorem dmTensorCoefficient_restricted_apply
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {F : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf
        (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
          Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F) :
    let hX := algebraicSpace_isDeligneMumford X
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism v hP hX
    let V := SheafOfModules.toSheaf (ringCatSheaf RX)
    let M := dmModulePullbackObj hY hP f A ⊗ dmModulePullbackObj hT hP π J
    letI := schemeChartsDense X
    let R : Sheaf (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1} ⥤
        Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        AddCommGrpCat.{u + 1} :=
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData
          (ofAlgSpace X).toSchPseudofunctor => Q.object)).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1}
        (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        (etaleTopology (ofAlgSpace X).toSchPseudofunctor)
    ∀ (a : R.obj (V.obj ((modulePullback RP RX φ).obj M)) ⟶ F),
      HEq a e.hom →
      ∀ (W : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
        (x : ((modulePullback RP RX φ).obj M).val.obj (op W.object)),
        a.hom.app (op W) x = e.hom.hom.app (op W) x := by
  dsimp only
  intro a ha W x
  have h := eq_of_heq ha
  exact congrArg (fun m => m.hom.app (op W) x) h

end HodgeAtoms.Stack

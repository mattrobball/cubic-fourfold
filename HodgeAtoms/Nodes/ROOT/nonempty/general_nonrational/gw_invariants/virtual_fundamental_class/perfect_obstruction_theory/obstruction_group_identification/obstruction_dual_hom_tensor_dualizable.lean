module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_dual_tensor_left_dual_of_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.SheafOfModules
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

/-- On the base change of a morphism with affine nodal scheme charts to any test scheme,
the derived pushforward of a finite locally free coefficient placed in degree zero is
dualizable: it has a left dual in the derived category over the test scheme. -/
@[blueprint "obstruction_dual_hom_tensor_dualizable"]
theorem obstructionDualHomTensorPushforwardDualizable
    {S : Scheme.{0}} {moduli : StackOver S} {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (A : DifferentialStackModules Y')
    (hAfin : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) A)
    (hCharts : hasAffineNodalSchemeCharts π) :
    ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' moduli.X := g.left
      let P := twoFibreProductStack π g'
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let πT : StackInGroupoids.Hom P T' :=
        TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' :=
        (TauCeti.Stack.twoFiberProduct.fst π g').vcomp F
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      ∃ D' : Der[T'], Nonempty (ExactPairing D'
        (RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
          (dmModulePullbackObj hY hP f A)))) := by
  intro T g
  let T' := schemeStack T.left
  let g' : StackInGroupoids.Hom T' moduli.X := g.left
  let P := twoFibreProductStack π g'
  let hT := schemeStack_isDeligneMumford T.left
  let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
  let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
  let f : StackInGroupoids.Hom P Y' := (TauCeti.Stack.twoFiberProduct.fst π g').vcomp F
  let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
  let R := Ret[T']
  let Y : Der[T'] := RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
    (dmModulePullbackObj hY hP f A))
  -- An affine étale cover of the test stack, from the affine objects covering the site.
  let I := {W : AlgebraicSpaceEtaleObject T'.toSchPseudofunctor // IsAffineEtaleObject W}
  let U : I → AlgebraicSpaceEtaleObject T'.toSchPseudofunctor := Subtype.val
  have hcov : (etaleTopology T'.toSchPseudofunctor).CoversTop U := by
    intro W
    refine (etaleTopology T'.toSchPseudofunctor).superset_covering ?_
      (affineEtale_coversByProperty T'.toSchPseudofunctor W)
    rintro Z f ⟨Y, h, g, hY, rfl⟩
    exact ⟨⟨Y, hY⟩, ⟨h⟩⟩
  have haff : ∀ i, IsAffineEtaleObject (U i) := fun i => i.2
  obtain ⟨hInv, hchart⟩ :=
    obstructionDualHomTensorChartPresentation π F hM hU hY A hAfin hCharts T g I U hcov haff
  have hY : ∀ i, ∃ (a b : ℤ)
      (E : CochainComplex (SheafOfModules.{1} ((ringCatSheaf R).over (U i))) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → IsZero (E.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree ((ringCatSheaf R).over (U i)) (E.X n)) ∧
      Nonempty ((Localization.lift
          (((SheafOfModules.overFunctor.{1} (ringCatSheaf R) (U i)).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙
            @DerivedCategory.Q (SheafOfModules.{1} ((ringCatSheaf R).over (U i))) _ _
              (HasDerivedCategory.standard (C := SheafOfModules.{1} ((ringCatSheaf R).over (U i)))))
          (hInv i)
          DerivedCategory.Q).obj Y ≅
        (@DerivedCategory.Q (SheafOfModules.{1} ((ringCatSheaf R).over (U i))) _ _
          (HasDerivedCategory.standard (C := SheafOfModules.{1} ((ringCatSheaf R).over (U i))))).obj E) :=
    fun i => hchart i
  obtain ⟨h⟩ := etalePerfectDualTensor_leftDual_of_chart_presentations
    (R := R) U hcov Y hInv hY
  exact ⟨h.leftDual, ⟨h.exact⟩⟩

end HodgeAtoms.Stack

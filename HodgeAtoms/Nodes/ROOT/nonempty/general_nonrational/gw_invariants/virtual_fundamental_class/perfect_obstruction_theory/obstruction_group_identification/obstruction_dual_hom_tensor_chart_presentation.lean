module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import Mathlib.Algebra.Homology.DerivedCategory.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_scheme_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_refinement

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_chart_presentation_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free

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
the derived pushforward of a finite locally free coefficient placed in degree zero has
étale-local bounded finite locally free presentations: given an affine étale cover of the
test stack, restriction to each slice inverts quasi-isomorphisms and on each slice the
object is represented by a bounded cochain complex of finite locally free modules. -/
@[blueprint "obstruction_dual_hom_tensor_chart_presentation"]
theorem obstructionDualHomTensorChartPresentation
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
      let R := Ret[T']
      let Y : Der[T'] := RT.obj ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
        (dmModulePullbackObj hY hP f A))
      ∀ (I : Type u) (U : I → AlgebraicSpaceEtaleObject T'.toSchPseudofunctor),
        (etaleTopology T'.toSchPseudofunctor).CoversTop U →
        (∀ i, IsAffineEtaleObject (U i)) →
        ∃ (hInv : ∀ i, (HomologicalComplex.quasiIso (DifferentialStackModules T')
          (ComplexShape.up ℤ)).IsInvertedBy
          (((SheafOfModules.overFunctor.{1} (ringCatSheaf R) (U i)).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙
            @DerivedCategory.Q (SheafOfModules.{1} ((ringCatSheaf R).over (U i))) _ _
              (HasDerivedCategory.standard (C := SheafOfModules.{1} ((ringCatSheaf R).over (U i)))))),
          ∀ i, ∃ (a b : ℤ)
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
                (HasDerivedCategory.standard (C := SheafOfModules.{1} ((ringCatSheaf R).over (U i))))).obj E) := by
  intro T g T' g' P hT hP πT f RT R Y I U hcov haff
  have hMfin : SheafOfModules.isFiniteLocallyFree (ringCatSheaf Ret[P])
      (dmModulePullbackObj hY hP f A) := by
    exact HodgeAtoms.modulePullback_preserves_isFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism f hY hP) A hAfin
  let M := dmModulePullbackObj hY hP f A
  let φ := inducedEtaleRingedToposMorphism πT hT hP
  let iP := HasDerivedCategory.standard (DifferentialStackModules P)
  let iT := HasDerivedCategory.standard (DifferentialStackModules T')
  let Y₂ := (@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iP iT _).obj
    ((@DerivedCategory.singleFunctor _ _ _ iP 0).obj M)
  obtain ⟨hInv, h⟩ :=
    affineEtale_presentations_of_scheme_charts T.left hT Y₂ (by
      intro B hB e he
      obtain ⟨J, W, r, ha, ht, hcover, hpres⟩ :=
        nodalChart_finite_refinement_presentations π hCharts g' hT hP M hMfin e
      exact ⟨↥J, inferInstance, W, r, ha, ht, hcover, hpres⟩) I U haff
  refine ⟨hInv, fun i => ?_⟩
  obtain ⟨a, b, E, hb, hf, ⟨e⟩⟩ := h i
  let jP := smallSheafModuleDerivedCategory_dm_derived_base_change_comparison (ringCatSheaf Ret[P])
  let jT := smallSheafModuleDerivedCategory_dm_derived_base_change_comparison (ringCatSheaf R)
  obtain ⟨c⟩ := lift_directImage_single_change_derived φ iP iT jP jT M _ (hInv i)
  exact ⟨a, b, E, hb, hf, ⟨c ≪≫ e⟩⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_perturbation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_chart_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pullback_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_curry_value
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening



set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

open scoped Bicategory Pseudofunctor.StrongTrans
theorem traceKernel_lifted_chart_restriction
    {S Y T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (i : T ⟶ T') (hi : Thickening i) (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q] {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b')) :
      let Lift := {g : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
      ∀ (g : Lift) (A : ChartsX),
      let p := AlgSpace.ofScheme.map q
      let X₀ := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
      let X₁ := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
      let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
      let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
        change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
        rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
      let hj := squareZeroBaseChange_nilpotent i hi j π π' square
      let restrictLifts := Equiv.ofBijective _ (HodgeAtoms.sheaf_of_local_lifts p f₀ j₀ hj).2
      let asOver (g : Lift) : {g' : X₁ ⟶ Over.mk p // j₀ ≫ g' = f₀} :=
        ⟨Over.homMk g.val g.property.2, Over.OverMorphism.ext g.property.1⟩
      let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
      let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
      let lift := invariance.choose
      let A' := lift.functor.obj A
      let asScheme (l : L.obj.obj (op A)) :=
        AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
      let gA := asScheme ((restrictLifts (asOver g)).val (op A))
      A'.toX.vcomp (algebraicSpaceStackMap g.val) = schemeStackMap gA := by
  intro Lift ChartsX g A p X₀ X₁ f₀ j₀ hj restrictLifts asOver L invariance lift A' asScheme gA
  let v' := invariance.choose_spec.choose_spec.choose
  have hv' := invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  let l := (restrictLifts (asOver g)).val (op A)
  have hl : l.val.left = v'.app A' ≫ g.val := rfl
  have hgA : gA = schemeChartToBase A' (algebraicSpaceStackMap g.val) := by
    apply AlgSpace.ofScheme.map_injective
    change AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)) =
      AlgSpace.ofScheme.map (schemeChartToBase A' (algebraicSpaceStackMap g.val))
    rw [AlgSpace.ofScheme.map_preimage, hl]
    change A'.chart.inv ≫ (v'.app A' ≫ g.val) =
      AlgSpace.ofScheme.map (schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom g.val.hom))
    rw [ofScheme_map_schemeChartToBase]
    have hfactor : (⟨homOfStrongTrans A'.object.v⟩ : A'.object.V ⟶ X') = v'.app A' := by
      ext1
      exact (hv' A').symm
    rw [hfactor]
  rw [hgA]
  change A'.toX.vcomp (algebraicSpaceStackMap g.val) =
    schemeStackMap (yoneda.preimage (homOfStrongTrans (A'.toX.vcomp (algebraicSpaceStackMap g.val))))
  exact (schemeStackMap_preimage_homOfStrongTrans _).symm

end HodgeAtoms.Stack

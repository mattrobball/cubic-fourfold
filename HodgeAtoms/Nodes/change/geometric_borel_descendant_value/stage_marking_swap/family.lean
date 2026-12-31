module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.curve_forgetting_reindex
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.def.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.target_map_relabel
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.rescaling

import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.families.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.scheme_stack_smooth_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.smooth_scheme_stack_has_dimension_at
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.total.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.base
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.lift
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.comp
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.curves.api
public noncomputable section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Simultaneously transport the two principal families through the lifted map, with
the natural transformation of their total curves. -/
theorem mixedSwap_curve_family
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    {B : Scheme.{0}} (b : B ⟶ S) (U : Over S) (Y : Over B)
    (cover : U ⊗ X.over ⟶ (Over.map b).obj Y)
    {C : SchPseudofunctor.{0}} (l : C ⟶ C)
    (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left)
    (hu : ∀ x, u ((map l).obj x) = u x) (σ : Equiv.Perm (Fin n)) :
  letI := degreeStableMapProperty_isClosed X n β
  let FX := (degreeStableMapProperty X n β).fullsubcategory
  let FY := stableMapSlicePseudofunctor Y.hom n
  ∀ (hP : ∀ i (ξ : (markedMapSlicePseudofunctor Y.hom n).obj i),
      (stableMapObjectProperty Y.hom n).prop i ξ →
      (stableMapObjectProperty Y.hom n).prop i ⟨⟨ξ.of.obj.reindex σ.toEmbedding, ξ.of.property⟩⟩)
    {M : SchPseudofunctor.{0}} (z : C ⟶ M) (r : M ⟶ M) (_hl : l.vcomp z = z.vcomp r)
    (p : C ⟶ sliceExtension FX) (Φ : M ⟶ sliceExtension FY),
  let GY := map (z ≫ Φ) ⋙ sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)
  let GX := map p ⋙ sliceExtensionTotalComparison FX
  let RX := markedMapReindexSlice X.structureMap n (degreeStableMapProperty X n β) σ
    (fun _ ξ h => degreeStableMapProperty_reindex X n β ξ σ h)
  let RY := markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP
  ∀ (hX : ∀ x, (GX.obj x).base.left = x.base) (hY : ∀ x, (GY.obj x).base.left = x.base)
      (κ : ∀ x, (GY.obj x).fiber.obj.of.obj.curve.total ≅ (GX.obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural (stableMapObjectProperty Y.hom n) (degreeStableMapProperty X n β) GY GX κ →
      (∀ x,
        let ξ := (GX.obj x).fiber.obj.of.obj
        let ζ := (GY.obj x).fiber.obj.of.obj
        (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hY x).trans (hX x).symm) ∧
        (∀ i, ζ.curve.marking i ≫ (κ x).hom = eqToHom ((hY x).trans (hX x).symm) ≫ ξ.curve.marking i) ∧
        ∃ j : ξ.curve.total ⟶ (U ⊗ X.over).left,
          j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left =
              ξ.curve.toBase ≫ eqToHom (hX x) ≫ (u x) ∧
          j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
              ξ.map ≫ pullback.fst X.structureMap (GX.obj x).base.hom ∧
          ζ.map ≫ pullback.fst Y.hom (GY.obj x).base.hom = (κ x).hom ≫ j ≫ cover.left) →
    let Ψ := (r.vcomp Φ).vcomp (sliceExtensionMap RY)
    let p' := (l.vcomp p).vcomp (sliceExtensionMap RX)
    let GY' := map (z ≫ Ψ) ⋙ sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)
    let GX' := map p' ⋙ sliceExtensionTotalComparison FX
    ∀ (P Q : ∀ x : C.CoGrothendieck, ∀ y : FX.CoGrothendieck, y.base.left = x.base → Prop),
      (∀ x, P x ((map RX).obj (GX.obj ((map l).obj x))) (hX ((map l).obj x)) ∧
          Q x ((map RX).obj (GX.obj ((map l).obj x))) (hX ((map l).obj x))) →
    ∃ (hX : ∀ x, (GX'.obj x).base.left = x.base) (hY : ∀ x, (GY'.obj x).base.left = x.base)
      (κ : ∀ x, (GY'.obj x).fiber.obj.of.obj.curve.total ≅ (GX'.obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural (stableMapObjectProperty Y.hom n) (degreeStableMapProperty X n β) GY' GX' κ ∧
      ∀ x,
        let ξ := (GX'.obj x).fiber.obj.of.obj
        let ζ := (GY'.obj x).fiber.obj.of.obj
        P x (GX'.obj x) (hX x) ∧ Q x (GX'.obj x) (hX x) ∧
        (κ x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hY x).trans (hX x).symm) ∧
        (∀ i, ζ.curve.marking i ≫ (κ x).hom = eqToHom ((hY x).trans (hX x).symm) ≫ ξ.curve.marking i) ∧
        ∃ j : ξ.curve.total ⟶ (U ⊗ X.over).left,
          j ≫ (SemiCartesianMonoidalCategory.fst U X.over).left =
              ξ.curve.toBase ≫ eqToHom (hX x) ≫ (u x) ∧
          j ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
              ξ.map ≫ pullback.fst X.structureMap (GX'.obj x).base.hom ∧
          ζ.map ≫ pullback.fst Y.hom (GY'.obj x).base.hom = (κ x).hom ≫ j ≫ cover.left := by
  letI := degreeStableMapProperty_isClosed X n β
  intro FX FY hP M z r hl p Φ GY GX RX RY hX hY κ hκ hpt Ψ p' GY' GX' P Q he
  exact mixedSwap_curves X n β b U Y cover l u hu σ hP GX GY hX hY κ hκ hpt GX' GY' P Q
    (mixedSwap_total_comp l p RX) (mixedSwap_total_pull l z r Φ RY hl) he

end HodgeAtoms

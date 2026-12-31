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
import all HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.comp
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.curves.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.atlas
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.section
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.family
public noncomputable section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] stableMapObjectProperty_isClosed
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))


attribute [local irreducible] stackActionQuotientSlicePresentation

/-- Lift a mixed endomorphism over the base without changing the point of the torsor. -/
theorem mixedSwap_principal_lift {v d : ℤ} (ap : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val) :
    let q := stackActionQuotientForget T F A
    let bm := (StackOver.twoFibreProductSnd q ap.classifying).left
    let z := (ap.principalProjection q).left
    ∀ (r : (ap.mixed q).X.toSchPseudofunctor ⟶ (ap.mixed q).X.toSchPseudofunctor),
    r.vcomp bm = bm →
    ∃ l : (ap.principalCover q).X.toSchPseudofunctor ⟶ (ap.principalCover q).X.toSchPseudofunctor,
      l.vcomp z = z.vcomp r ∧ ∀ x, ((map l).obj x).fiber.snd.down.as = x.fiber.snd.down.as := by
  intro q bm z r hb
  obtain ⟨l, hl, hu⟩ := mixedSwap_lift bm (overStackMap ap.pair.torsorObject.π) r hb
  refine ⟨l, hl, fun x => ?_⟩
  exact congrArg (fun k => ((Pseudofunctor.StrongTrans.app k ⟨op x.base⟩).toFunctor.obj x.fiber).down.as) hu



/-- Transport the witnesses on the principal cover to the family with the original labels restored. -/
theorem mixedSwap_principal
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (hT : IsSplitTorusOver T)
    {v d : ℤ} (ap : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (Z : Over ap.pair.quotient.left)
    (cover : ap.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map ap.pair.quotient.hom).obj Z)
    (σ : Equiv.Perm (Fin n))
    (hP : ∀ i (ξ : (markedMapSlicePseudofunctor Z.hom n).obj i),
      (stableMapObjectProperty Z.hom n).prop i ξ →
      (stableMapObjectProperty Z.hom n).prop i ⟨⟨ξ.of.obj.reindex σ.symm.toEmbedding, ξ.of.property⟩⟩) :
  let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let q := stackActionQuotientForget T X.stack X.action
  letI := degreeStableMapProperty_isClosed Y n β
  let RX := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ.symm
    (fun _ ξ h => degreeStableMapProperty_reindex Y n β ξ σ.symm h)
  ∀ (t' : X.action.action ⟶ X.action.action),
  (∀ i, (t'.app i).toFunctor.IsEquivalence) →
  (Eq.mp (congrArg (fun C : LocallyDiscrete (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0,1} =>
    C ⟶ C) X.action.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft t')).vcomp RX =
    Pseudofunctor.StrongTrans.id X.stack.val →
  let r := stackActionMixedQuotientMapAlong T X.stack X.action ap.classifying X.stack X.action t'
  let bm := (StackOver.twoFibreProductSnd q ap.classifying).left
  ∀ (Φ : (ap.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Z.hom n)),
    r.left.vcomp bm = bm →
    IsNaturalMixedStableMap Y T hT (𝟙 T) n β ap Z cover Φ →
    let R := markedMapReindexSlice Z.hom n (stableMapObjectProperty Z.hom n) σ.symm hP
    IsNaturalMixedStableMap Y T hT (𝟙 T) n β ap Z cover
      ((r.left.vcomp Φ).vcomp (sliceExtensionMap R)) := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro X q RX t' ht' hK r bm Φ hb hNat R
  let ap : EdidinGrahamStablePair (K := ℂ) 1 1 0 :=
    ⟨ap.codim, by omega, ap.pair, ap.classifying, ap.classifies⟩
  obtain ⟨l,hl,hU⟩ := mixedSwap_principal_lift ap X.stack X.action r.left hb
  delta IsNaturalMixedStableMap at hNat ⊢
  refine Exists.elim hNat fun p hp => ?_
  refine Exists.elim hp fun hAtlas hp => ?_
  refine Exists.elim hp fun ρs hp => ?_
  refine Exists.elim hp fun sec hp => ?_
  have hρ := hp.1
  have hs := hp.2.1
  let GX := map p ⋙ sliceExtensionTotalComparison (degreeStableMapProperty Y n β).fullsubcategory
  refine Exists.elim hp.2.2 fun hX hp => ?_
  refine Exists.elim hp fun hY hp => ?_
  refine Exists.elim hp fun κ hp => ?_
  have hpt := hp.2
  let p' := (l.vcomp p).vcomp (sliceExtensionMap RX)
  have secData := mixedSwap_section ap X.stack X.action t' RX hK l hl hU
    GX hX ρs sec hρ hs (fun x => ⟨(hpt x).1,(hpt x).2.1⟩)
  refine Exists.elim secData fun ρ' h => ?_
  refine Exists.elim h fun s' h => ?_
  have he' := h.2.2
  refine ⟨p', mixedSwap_atlas ap X.stack X.action t' RX ht' hK l hl p hAtlas, ρ',s',h.1,h.2.1,?_⟩
  let c := map (ap.toQuotient q).left
  let P := stackActionQuotientSlicePresentation T X.stack X.action
  let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let E := torsorTotalSpace T ⋙ Mod.forget (D := Over (Spec (CommRingCat.of ℂ))) (T).X
  let χ := Functor.isoWhiskerLeft (map (ap.principalProjection q).left ⋙ c) (actionQuotientUnderlyingTestMarking T X.stack X.action).val
  let test := fun (x : (ap.principalCover q).X.toSchPseudofunctor.CoGrothendieck)
      (v : X.stack.val.CoGrothendieck) (_ : v.base.left = x.base) =>
    (s'.app x ≫ E.map (ρ'.app ((map (ap.principalProjection q).left).obj x))).left = χ.hom.app x ≫ x.fiber.snd.down.as
  let Aux := fun (x : (ap.principalCover q).X.toSchPseudofunctor.CoGrothendieck)
      (v : X.stack.val.CoGrothendieck) (hv : v.base.left = x.base) =>
    let w := W.obj ((map (ap.principalProjection q).left).obj x)
    let V := w.base.base
    let y := coherentEquivariantMap_at T X.action ((torsorTotalSpace T).obj w.base) V (s'.app x) w.fiber
    (∃ e : (⟨V, y⟩ : X.stack.val.CoGrothendieck) ≅ v,
        e.hom.base.left = χ.hom.app x ≫ eqToHom hv.symm)
  exact mixedSwap_curve_family Y n β ap.pair.quotient.hom ap.pair.torsorObject.E
    Z cover l (fun x => x.fiber.snd.down.as) hU σ.symm hP (ap.principalProjection q).left r.left hl
    p Φ hX hY κ hp.1 (fun x => (hpt x).2.2) test Aux he'

end HodgeAtoms

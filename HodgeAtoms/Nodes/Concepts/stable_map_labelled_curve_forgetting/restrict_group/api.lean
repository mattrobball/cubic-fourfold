module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import Mathlib.CategoryTheory.Monoidal.Mod
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.curve_forgetting_reindex
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.restrict_group.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.Concepts.torus_fixed_equivariant_evaluation_of_stage_equivalence.section_lift

/-!
# Forgetting the map commutes with restriction of the acting torus
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe w₁ v₁ u₁ v u

/-- Equal pseudofunctors have equal maps. -/
private theorem pseudofunctor_map_heq {B : Type u₁} [Bicategory.{w₁, v₁} B] {P Q : B ⥤ᵖ Cat.{v, u}}
    (h : P = Q) {a b : B} (f : a ⟶ b) : HEq (P.map f) (Q.map f) := by
  subst h
  exact HEq.rfl

/-- Invertible transformations between equal functors are equal when a faithful functor sends their
components to equal arrows. -/
private theorem cat_iso_heq_of_faithful {C D : Cat.{v, u}} {E : Type*} [Category* E] (R : D ⥤ E) (hR : R.Faithful)
    {F F' G G' : C ⟶ D} (hF : F = F') (hG : G = G') (e : F ≅ G) (e' : F' ≅ G')
    (h : ∀ x : C, HEq (R.map (e.hom.toNatTrans.app x)) (R.map (e'.hom.toNatTrans.app x))) :
    HEq e e' := by
  subst hF hG
  refine heq_of_eq (Iso.ext (Cat.Hom₂.ext ?_))
  ext x
  exact R.map_injective (eq_of_heq (h x))

section

variable (Y : SmoothProjectiveComplexVariety)
  (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
  (T' : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT' : IsSplitTorusOver T') (ρ : T' ⟶ T) (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

set_option quotPrecheck false in
local notation "J" => (CategoryTheory.Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
  (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- The component functor of the curve-forgetting cocone does not depend on the acting torus. -/
private theorem forgettingApp_restrict
    (a : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T')))) :
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    HEq (stableMapLabelledCurveForgettingApp Y T hT n β ((J).obj a))
      (stableMapLabelledCurveForgettingApp Y T' hT' n β a) := HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The naturality comparisons of the curve-forgetting cocone do not depend on the acting torus. -/
private theorem forgettingNaturality_restrict
    {a b : LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj T')))} (f : a ⟶ b) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    HEq ((stableMapLabelledCurveForgettingWitness Y T hT n β).naturality ((J).map f))
      ((stableMapLabelledCurveForgettingWitness Y T' hT' n β).naturality f) := by
  let := degreeStableMapProperty_isClosed Y n β
  let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  have hP := congrArg CoherentGroupPresheafAction.action
    (degreeStableMapCoherentAction_restrictGroup Y T hT T' hT' ρ n β)
  have hm := eq_of_heq (pseudofunctor_map_heq hP f)
  have hR : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj b.as.base⟩)).Faithful := inferInstance
  exact cat_iso_heq_of_faithful
    (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ⟨(Over.forget (Spec (CommRingCat.of ℂ))).op.obj b.as.base⟩)) hR
    (congrArg (· ≫ stableMapLabelledCurveForgettingApp Y T' hT' n β b) hm) rfl _ _
    (fun x => (stableMapLabelledCurveForgettingWitness_naturality_app Y T hT n β ((J).map f)
      (ULiftHom.objUp.{1, 1} x)).trans
      (stableMapLabelledCurveForgettingWitness_naturality_app Y T' hT' n β f
        (ULiftHom.objUp.{1, 1} x)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The curve-forgetting cocone of a torus, restricted along a homomorphism of split tori, is the
curve-forgetting cocone of the source torus acting through that homomorphism. -/
theorem stableMapLabelledCurveForgetting_restrictGroup_heq :
    letI := degreeStableMapProperty_isClosed Y n β
    HEq (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
        (A := degreeStableMapCoherentAction Y T hT n β)
        (A' := trivialCoherentAction (yonedaGrp.obj T)
          (prestableCurveStack n (Spec (CommRingCat.of ℂ))))
        (stableMapLabelledCurveForgetting Y T hT n β).choose)
      (letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
       (stableMapLabelledCurveForgetting Y T' hT' n β).choose) := by
  let := degreeStableMapProperty_isClosed Y n β
  let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  rw [Stack.stableMapLabelledCurveForgetting_choose_eq_witness,
    Stack.stableMapLabelledCurveForgetting_choose_eq_witness,
    CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft]
  exact strongTrans_heq_of_components
    (congrArg CoherentGroupPresheafAction.action
      (degreeStableMapCoherentAction_restrictGroup Y T hT T' hT' ρ n β))
    (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ)
        (prestableCurveStack n (Spec (CommRingCat.of ℂ)))))
    (forgettingApp_restrict Y T hT T' hT' ρ n β)
    (forgettingNaturality_restrict Y T hT T' hT' ρ n β)

end

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.linearization_lift
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.action_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.face_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.unit_law.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
/-- The projection of the product of the group with the stack. -/
local notation "pr[" T ", " F "]" =>
  groupSchemeActionProjectionPseudofunctor (Grp.X T) (OnBase F)
/-- The points of the group over a test of the stack. -/
local notation "Label[" T ", " F ", " x "]" =>
  Σ g, ((schemeOverStack (Grp.X T)).toBase.app ⟨op (x).base⟩).toFunctor.obj g ≅
    ((StackOver.toBase (OnBase F)).app ⟨op (x).base⟩).toFunctor.obj (x).fiber
/-- The test of the product given by a point of the group. -/
local notation "pt[" T ", " F ", " x ", " g "]" =>
  (⟨(x).base, ⟨(g).1, (x).fiber, (g).2⟩⟩ :
    (StackOver.X (groupSchemeActionProduct (Grp.X T) (OnBase F))).toSchPseudofunctor.CoGrothendieck)
/-- The pullback of a bundle to the product of the group with the stack. -/
local notation "pull[" T ", " A ", " E "]" =>
  stackFiniteLocallyFree_pullback (Z := StackOver.X (groupSchemeActionProduct (Grp.X T) (OnBase A)))
    (Y := StackOver.X (OnBase A)) pr[T, A] E
/-- The endomorphism of the sections of a bundle over a test which a map of its pullback to the
product gives at a point of the group. -/
local notation "act[" T ", " A ", " E ", " c ", " x ", " g ", " v "]" =>
  (show (StackFiniteLocallyFreeModule.carrier E).val.obj (op x) from
    (SheafOfModules.Hom.val c).app (op pt[T, A, x, g])
      (show (StackFiniteLocallyFreeModule.carrier pull[T, A, E]).val.obj (op pt[T, A, x, g]) from v))
/-- The product of the group with the stack. -/
local notation "Prod[" T ", " F "]" => StackOver.X (groupSchemeActionProduct (Grp.X T) (OnBase F))
/-- The group element of a point of the group. -/
local notation "elt[" F ", " x ", " g "]" =>
  sliceExtensionActionGroupPoint (F).property.1 (F).property.2 (x).base ⟨(g).1, (x).fiber, (g).2⟩

variable {S : Scheme.{u}} (F : FppfSliceStack S) (T : Grp (Over S))
  (hF : IsDeligneMumford (OnBase F).X) (hP : IsDeligneMumford Prod[T, F])
  (hT : IsDeligneMumford (tripDom (S := S) (G := T.X) (OnBase F).toBase))

/-- The unit law of a linearization for a trivial action, read on one pullback. -/
theorem trivialAction_unitLaw_inv (M : DifferentialStackModules (OnBase F).X)
    (L : DmStackModuleLinearization S T.X hF (trivialDmStackGroupAction T F) hP hT M)
    (lin : (dmModulePullback (Y := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] hF hP).obj M ≅
      (dmModulePullback (Y := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] hF hP).obj M)
    (hlin : HEq lin L.lin) :
    (dmModulePullback (Y := (OnBase F).X) (Z := Prod[T, F])
      (trivialDmStackGroupAction T F).unitMap hP hF).map lin.inv = 𝟙 _ := by
  apply map_inv_eq_id_of_map_hom
  have h := twoTermUnitLaw_pullback_eq_id S T.X hF (trivialDmStackGroupAction T F) hP L.lin
    L.unit (trivialDmStackGroupAction_smul_eq_proj T F)
  rwa [linearization_congr_of_heq (P := Prod[T, F]) (F := (OnBase F).X) pr[T, F] hF hP M lin _
    (trivialDmStackGroupAction_smul_eq_proj T F) L.lin hlin] at h

variable (E : StackFiniteLocallyFreeModule (OnBase F).X)
  (M : DifferentialStackModules (OnBase F).X)
  (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
    (stackFiniteLocallyFree_toEtale E) ≅ M)
  (L : DmStackModuleLinearization S T.X hF (trivialDmStackGroupAction T F) hP hT M)
  (lin : (dmModulePullback (Y := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] hF hP).obj M ≅
    (dmModulePullback (Y := Prod[T, F]) (Z := (OnBase F).X) pr[T, F] hF hP).obj M)
  (hlin : HEq lin L.lin)
  (c : (pull[T, F, E]).carrier ⟶ (pull[T, F, E]).carrier)
  (hc : IsLinearizationLift (P := Prod[T, F]) (F := (OnBase F).X) pr[T, F] hF hP E M ε lin c)

include hlin hc

/-- The lift to the big flat site of the inverse of a linearization for a trivial action is the
identity at the unit of the group. -/
theorem carrierLinearization_one (x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck)
    (g : Label[T, F, x]) (hg : elt[F, x, g] = 1) (v : E.carrier.val.obj (op x)) :
    act[T, F, E, c, x, g, v] = v := by
  let e : E.carrier.val.obj (op x) ⟶ E.carrier.val.obj (op x) := c.val.app (op pt[T, F, x, g])
  have hfin : e = 𝟙 _ :=
    carrierLinearization_eq_id_at (P := Prod[T, F]) (F := (OnBase F).X) pr[T, F] hF hP E M ε
      lin c hc (trivialDmStackGroupAction T F).unitMap
      (trivialAction_unitLaw_inv F T hF hP hT M L lin hlin) x (unitMap_point F T x g hg) rfl
      e HEq.rfl
  exact ConcreteCategory.congr_hom hfin v

/-- The lift to the big flat site of the inverse of a linearization for a trivial action of a
commutative group turns products of points of the group into composites. -/
theorem carrierLinearization_mul
    (x : (OnBase F).X.toSchPseudofunctor.CoGrothendieck)
    (g h l : Label[T, F, x]) (hl : elt[F, x, l] = elt[F, x, g] * elt[F, x, h])
    (v : E.carrier.val.obj (op x)) :
    act[T, F, E, c, x, l, v] = act[T, F, E, c, x, h, act[T, F, E, c, x, g, v]] := by
  obtain ⟨y, hy₁, hy₂, hy₃⟩ := exists_face_point F T x g h l hl
  let e (t : Label[T, F, x]) : E.carrier.val.obj (op x) ⟶ E.carrier.val.obj (op x) :=
    c.val.app (op pt[T, F, x, t])
  have hfin : e l = e g ≫ e h :=
    carrierLinearization_comp_of_action T.X (OnBase F) hF hP hT (trivialDmStackGroupAction T F)
      (trivialDmStackGroupAction_smul_eq_proj T F) E M ε L lin hlin c hc y x hy₁ hy₂ hy₃ rfl
      (e l) (e g) (e h) HEq.rfl HEq.rfl HEq.rfl
  exact ConcreteCategory.congr_hom hfin v

end HodgeAtoms

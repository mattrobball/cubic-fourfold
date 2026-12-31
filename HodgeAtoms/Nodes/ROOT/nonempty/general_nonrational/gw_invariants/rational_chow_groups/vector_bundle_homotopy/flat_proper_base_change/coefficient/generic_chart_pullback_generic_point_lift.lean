module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Minted sub-step of `genericChartPullbackGenericPoint`: a field point
of `W` mapping to the generic point of `U_V` in `V` lifts through the
2-Cartesian chart pullback square to a point of `P` over the generic
point. Route: equality of stack points gives a common refinement test
scheme carrying compatible points of `W` and `U_V` (the latter the
residue-field point at the generic point); the comparison equivalence
of the 2-Cartesian square at that test scheme gives a point of `P`
whose image in `U_V` is the generic point. BRIDGED via
`pointedEtaleChartRefinementCommonFieldPoint` (common field `L` with
`iU : L ⟶ U_V` landing at the generic point and an isomorphism in `V`)
and essential surjectivity of the comparison equivalence of the
2-Cartesian square at `L`. -/
@[blueprint "generic_chart_pullback_generic_point_lift"]
theorem genericChartPullbackGenericPointLift {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (P : Scheme.{u}) (h0 : P ⟶ U_V)
    (aW0 : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
    (hcart0 : IsTwoCartesian aW0 (HodgeAtoms.schemeStackMap h0) q.left aV)
    (a : StackFieldPoint W.W.toStack.toSchPseudofunctor)
    (ha : StackPoints.ofScheme aV (genericPoint U_V) =
      (show dmFiniteTypeProperStacks.points V.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)) :
    ∃ x : P, h0.base x = genericPoint U_V := by
  classical
  set rW : StackInGroupoids.Hom (schemeStack a.S) V.W.toStack :=
    pointTrans V.W.toStack.toSchPseudofunctor a.S
      ((q.left.app ⟨op a.S⟩).toFunctor.obj a.x) with hrW
  obtain ⟨y0⟩ : Nonempty a.S := by
    obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
    letI := hK.toField
    exact ⟨e.inv (IsLocalRing.closedPoint K)⟩
  have hrw : StackPoints.ofScheme rW y0 =
      (show dmFiniteTypeProperStacks.points V.W.toStack from
        Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) := by
    rw [StackPoints.ofScheme_eq_ofObj, hrW, StackPoints.ofObj_eq_quot_mk,
      ← StackPoints.mk_eq_quot_mk]
    refine StackPoints.sound (StackPoints.rel_iff.mpr ⟨Spec (a.S.residueField y0),
      ⟨a.S.residueField y0, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      a.S.fromSpecResidueField y0, ⟨?_⟩⟩)
    let F := V.W.toStack.toSchPseudofunctor
    let eId : ∀ {T : Scheme.{u}} (z : F.obj ⟨op T⟩),
        (F.map (𝟙 T).op.toLoc).toFunctor.obj z ≅ z := fun z =>
      ⟨(Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).hom.app z,
        (Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).inv.app z, by simp, by simp⟩
    exact (eId _).trans
      ((F.map (a.S.fromSpecResidueField y0).op.toLoc).toFunctor.mapIso (eId _))
  have hEq : StackPoints.ofScheme aV (genericPoint U_V) =
      StackPoints.ofScheme rW y0 := by
    rw [hrw]
    exact ha
  obtain ⟨L, _hL, iU, jW, hiU, _hjW, ⟨hisoV⟩⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint aV rW (genericPoint U_V) y0 hEq
  obtain ⟨⟨_h1, _h2, _h3, apex, fst, snd, comm, hequiv⟩, hapex, hf, hs⟩ := hcart0
  subst hapex
  have hfst : fst = aW0 := eq_of_heq hf
  subst hfst
  have hsnd : snd = HodgeAtoms.schemeStackMap h0 := eq_of_heq hs
  subst hsnd
  set wL : W.W.toStack.toSchPseudofunctor.obj ⟨op L⟩ :=
    (W.W.toStack.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj a.x with hwL
  have hrWobj : (rW.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jW)) =
      (V.W.toStack.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj
        ((q.left.app ⟨op a.S⟩).toFunctor.obj a.x) := rfl
  rw [hrWobj] at hisoV
  have hiso : (q.left.app ⟨op L⟩).toFunctor.obj wL ≅
      (aV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU)) :=
    (q.left.naturalityObjIso jW.op.toLoc a.x).trans hisoV.symm
  have hess := (hequiv (op L)).essSurj
  obtain ⟨pL, ⟨e⟩⟩ := hess.mem_essImage
    { fst := wL
      snd := ULift.up (Discrete.mk iU)
      iso := hiso }
  set ℓ : L ⟶ P := pL.down.as with hℓdef
  have hℓ : ℓ ≫ h0 = iU := Discrete.eq_of_hom e.hom.snd
  obtain ⟨l0⟩ : Nonempty L := by
    obtain ⟨K, hK, ⟨eL⟩⟩ := _hL
    letI := hK.toField
    exact ⟨eL.inv (IsLocalRing.closedPoint K)⟩
  exact ⟨ℓ l0, by rw [show h0.base (ℓ l0) = (ℓ ≫ h0) l0 from rfl, hℓ]; exact hiU l0⟩

end HodgeAtoms.Stack

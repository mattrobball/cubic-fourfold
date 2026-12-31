module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.Transport
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.LciGysinFundamentalClass
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one_cover_lift
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.Concepts.closed_substack_eq_of_pointwise
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart.scheme_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.model_toStack_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import TauCeti.AlgebraicGeometry.Chow.DivisorClass

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The top class of an integral scheme stack is the rationalized fundamental
class on any isomorphic scheme model. -/
theorem schemeStack_fundamentalChowClass_of_iso {K : Type u} [Field K]
    (Z Y : Over (Spec (.of K))) [IsLocallyNoetherian Z.left]
    [hZft : LocallyOfFiniteType Z.hom] [LocallyOfFiniteType Y.hom]
    (f : Z.left ⟶ Y.left) [IsIso f] (hf : f ≫ Y.hom = Z.hom)
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    [AlgebraicGeometry.IsIntegral Z.left] (n : ℕ) (hn : topologicalKrullDim Z.left = n) :
    let : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
    have : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
    let C := Stacks.Chow.fieldChowSituation K
    let E := (exists_addEquiv_chowGroup_schemeStack K Z.left n).choose.trans
      ((tauCeti_chowEquiv Z.hom n).trans (Stacks.Chow.chowGroupEquivOfIso C Z.hom Y.hom f hf n))
    let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
    closedSubstackFundamentalChowClass X hZ (ClosedSubstack.top X.X) n =
      (1 : ℚ) ⊗ₜ[ℤ] E.symm (Stacks.Chow.fundamentalChowClass C Y.hom n) := by
  classical
  let : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  have : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hZft
  dsimp only
  let X : StackOver (Spec (.of K)) :=
    ⟨schemeStack Z.left, HodgeAtoms.Stack.ofPresheafHom (yoneda.map Z.hom)⟩
  obtain ⟨I, e, hdim, he⟩ := exists_integralClosedSubstack_of_closedSubscheme
    (hT := Z.hom) hZ (𝟙 Z.left)
  rw [schemeStackMap_id_eq] at he
  have htop : I.W = ClosedSubstack.top X.X := by
    apply closedSubstack_eq_of_pointwise
    intro T x
    rw [ClosedSubstack.top_objects_prop]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx := ((e.inv.left.app T).toFunctor.obj x).property
    change I.W.objects.prop T
      (((e.inv.left.vcomp (I.W.inclusionOver X).left).app T).toFunctor.obj x) at hx
    rw [he] at hx
    exact hx
  have hi : I.dimension = WithBot.some ((n : ℤ).toNat : ℕ∞) ∧ 0 ≤ (n : ℤ) := by
    exact ⟨by simpa using hdim.trans hn, Nat.cast_nonneg _⟩
  obtain ⟨U, t, ht, hs⟩ := I.etaleAtlas_exists
  obtain ⟨ξ, α, hcl, huniq, hα, hsingle⟩ :=
    (rationalCycleBasisComparison X hZ n).choose_spec ⟨I, hi⟩ U t ht hs
  have hall : closure {ξ} = Set.univ := by
    rw [← range_pointsMap_eq_closure_public X I.W ξ U t ht hs hcl]
    exact Set.range_eq_univ.mpr (I.W.pointsMap_surjective_of_objects_top
      (by rw [htop, ClosedSubstack.top_objects_prop]))
  let g := StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor)
  have hg : IsHomeomorph g := isHomeomorph_stackPointsOfScheme_id Z.left
  have hξ : g (genericPoint Z.left) = ξ := by
    apply huniq
    rw [hall, ← Set.image_singleton, ← hg.image_closure,
      show closure {genericPoint Z.left} = Set.univ from genericPoint_spec Z.left,
      Set.image_univ, Set.range_eq_univ.mpr hg.surjective]
  have hmem : genericPoint Z.left ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z.left n :=
    (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint K hn).2 rfl
  let β : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left n :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hmem⟩
  let S := (exists_addEquiv_chowGroup_schemeStack K Z.left n).choose
  have hS : S (ChowGroup.cycleClass α) = TauCeti.AlgebraicGeometry.Chow.cycleClass β := by
    apply (exists_addEquiv_chowGroup_schemeStack K Z.left n).choose_spec
    intro y
    change Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ) y =
      α.val (g y)
    rw [hα, ← hξ, Function.locallyFinsuppWithin.single_apply,
      Function.locallyFinsuppWithin.single_apply, hg.injective.eq_iff]
  let C := Stacks.Chow.fieldChowSituation K
  let E := S.trans ((tauCeti_chowEquiv Z.hom n).trans
    (Stacks.Chow.chowGroupEquivOfIso C Z.hom Y.hom f hf n))
  have hE : E (ChowGroup.cycleClass α) = Stacks.Chow.fundamentalChowClass C Y.hom n := by
    have hb : tauCeti_chowEquiv Z.hom n (TauCeti.AlgebraicGeometry.Chow.cycleClass β) =
        Stacks.Chow.fundamentalChowClass C Z.hom n :=
      HodgeAtoms.tauCeti_chowEquiv_genericPoint (k := K) n hmem
    unfold E
    rw [AddEquiv.trans_apply, hS,
      AddEquiv.trans_apply, hb, Stacks.Chow.chowGroupEquivOfIso_apply,
      Stacks.Chow.chowPushforwardOfIso_fundamentalChowClass]
  change closedSubstackFundamentalChowClass X hZ (ClosedSubstack.top X.X) n =
    (1 : ℚ) ⊗ₜ[ℤ] E.symm (Stacks.Chow.fundamentalChowClass C Y.hom n)
  erw [← htop, closedSubstackFundamentalChowClass_eq_quotient_single (X := X) hZ I _ hi,
    rationalChowQuotientComparison_mk X hZ, hsingle, LinearMap.lTensor_tmul,
    ← hE, AddEquiv.symm_apply_apply]
  rfl

end HodgeAtoms.Stack

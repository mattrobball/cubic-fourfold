module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_constant_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.List
import Mathlib.Topology.Order.WithTop
import TauCeti.AlgebraicGeometry.Geometrically.Integral

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms

@[blueprint "degree_zero_three_point_class_vanishing.fundamental_support.whole_integral"]
theorem degreeZero_threePoint_wholeIntegralSubstack (Y : SmoothProjectiveComplexVariety) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    let d := hd.choose
    let M₃ := stableMapDMRealization Y 3 0
    let wholeM₃ := (top_isClosedSubstack M₃.X).choose
    ∃ I : IntegralClosedSubstack M₃,
      I.W = wholeM₃ ∧ I.dimension = WithBot.some (d : ℕ∞) := by
  intro hd d M₃ wholeM₃
  have hSmooth : SmoothAlgebraicStackOfDimension M₃ (d : ℤ) :=
    degreeZero_threePoint_smoothModuli Y
  rcases hSmooth with ⟨hAlg, hSmoothOver, hDim⟩
  have hYirr : IrreducibleSpace Y.scheme :=
    irreducibleSpace_of_smooth_connectedSpace Y.structureMap
  obtain ⟨constant, hConstant, hEvaluation, hFamilies⟩ :=
    degreeZero_threePoint_constantFamily Y
  letI : ∀ b, (constant.left.app b).toFunctor.IsEquivalence := by
    intro b
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hConstant _
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence constant.left
  have hPhi : ∀ b, (eqv.inv.app b).toFunctor.IsEquivalence := by
    intro b
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    exact (constant.left.app b).toFunctor.asEquivalence.symm.isEquivalence_functor
  have hSection : ∀ b (z : (schemeStack Y.scheme).toSchPseudofunctor.obj b),
      Nonempty ((eqv.inv.app b).toFunctor.obj
        ((constant.left.app b).toFunctor.obj z) ≅ z) := by
    intro b z
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    exact ⟨((constant.left.app b).toFunctor.asEquivalence.unitIso.app z).symm⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack Y.scheme)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack Y.scheme)
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points M₃.X) :=
    dmFiniteTypeProperStacks.pointsTopology M₃.X
  have hHomeo :=
    isHomeomorph_choose_of_section eqv.inv constant.left hPhi hSection
  have hSchemeHomeo := isHomeomorph_stackPointsOfScheme_id Y.scheme
  have hYStackIrr : @IrreducibleSpace
      (dmFiniteTypeProperStacks.points (schemeStack Y.scheme))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack Y.scheme)) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack Y.scheme)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack Y.scheme)
    letI : IrreducibleSpace Y.scheme := hYirr
    exact Function.Surjective.irreducibleSpace hSchemeHomeo.continuous hSchemeHomeo.surjective
  have hM₃Irr : @IrreducibleSpace
      (dmFiniteTypeProperStacks.points M₃.X) (dmFiniteTypeProperStacks.pointsTopology M₃.X) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack Y.scheme)) :=
      dmFiniteTypeProperStacks.pointsTopology (schemeStack Y.scheme)
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points M₃.X) :=
      dmFiniteTypeProperStacks.pointsTopology M₃.X
    letI : IrreducibleSpace
        (dmFiniteTypeProperStacks.points (schemeStack Y.scheme)) := hYStackIrr
    let hStackHomeo := @IsHomeomorph.homeomorph
      (dmFiniteTypeProperStacks.points M₃.X)
      (dmFiniteTypeProperStacks.points (schemeStack Y.scheme))
      (dmFiniteTypeProperStacks.pointsTopology M₃.X)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack Y.scheme))
      _ hHomeo
    exact Function.Surjective.irreducibleSpace
      hStackHomeo.symm.continuous hStackHomeo.symm.surjective
  let hM₃data := stableMapDMRealization_properties.{0} Y 3 0
  have hM₃ : IsDeligneMumford M₃.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack M₃ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack M₃ :=
    ⟨hM₃data.2.2.2.1, hM₃data.2.2.2.2.1, hM₃data.2.2.1⟩
  have hTopIrr : @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology M₃.X)
      (Set.univ : Set (dmFiniteTypeProperStacks.points M₃.X)) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points M₃.X) :=
      dmFiniteTypeProperStacks.pointsTopology M₃.X
    letI : IrreducibleSpace (dmFiniteTypeProperStacks.points M₃.X) := hM₃Irr
    exact IrreducibleSpace.isIrreducible_univ _
  obtain ⟨I, hIField⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible
    M₃ hM₃ Set.univ isClosed_univ hTopIrr
  have hIConstant : ∀ (S : Scheme) (hS : IsSpecOfField S)
      (z : (schemeStack Y.scheme).toSchPseudofunctor.obj ⟨op S⟩),
      I.W.objects.prop ⟨op S⟩ ((constant.left.app ⟨op S⟩).toFunctor.obj z) := by
    intro S hS z
    exact (hIField ⟨S, hS, (constant.left.app ⟨op S⟩).toFunctor.obj z⟩).2 trivial
  have hIOnConstant : ∀ (T : LocallyDiscrete Schemeᵒᵖ)
      (z : (schemeStack Y.scheme).toSchPseudofunctor.obj T),
      I.W.objects.prop T ((constant.left.app T).toFunctor.obj z) := by
    exact ClosedSubstack.map_mem_of_isReduced_of_fieldPoints constant.left I.W hIConstant
  have hIVal : ∀ (T : LocallyDiscrete Schemeᵒᵖ)
      (z : M₃.X.toSchPseudofunctor.obj T), I.W.objects.prop T z := by
    intro T z
    have hEquiv : (constant.left.app T).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hConstant _
    letI : (constant.left.app T).toFunctor.IsEquivalence := hEquiv
    let y := (constant.left.app T).toFunctor.asEquivalence.inverse.obj z
    have hy := hIOnConstant T y
    have hyz : (constant.left.app T).toFunctor.obj y ≅ z :=
      (constant.left.app T).toFunctor.asEquivalence.counitIso.app z
    let P : M₃.X.toSchPseudofunctor.ObjectProperty := I.W.objects
    have : (P.prop T).IsClosedUnderIsomorphisms :=
      I.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (P.prop T).prop_of_iso hyz hy
  have hIW : I.W = wholeM₃ := by
    apply le_antisymm
    · intro T z hz
      rw [(top_isClosedSubstack M₃.X).choose_spec]
      trivial
    · intro T z hz
      exact hIVal T z
  refine ⟨I, hIW, ?_⟩
  let k : StackInGroupoids.Hom (schemeStack Y.scheme) I.W.toStack :=
    I.W.lift constant.left hIOnConstant
  have hkEquiv : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ, (k.app b).toFunctor.IsEquivalence := by
    let _ : (I.W.objects : M₃.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      I.W.isClosedUnderMapObj
    let ι : StackInGroupoids.Hom I.W.toStack M₃.X :=
      Pseudofunctor.ObjectProperty.ι I.W.objects
    have hι : ι.IsFiberwiseEquiv := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      have : (I.W.objects.prop ⟨op T⟩).ι.EssSurj :=
        ⟨fun z => ⟨⟨z, hIVal ⟨op T⟩ z⟩, ⟨Iso.refl z⟩⟩⟩
      change (I.W.objects.prop ⟨op T⟩).ι.IsEquivalence
      exact {}
    have hcomp : Pseudofunctor.StrongTrans.vcomp k ι = constant.left :=
      I.W.lift_comp_inclusion constant.left hIOnConstant
    have hkFE : k.IsFiberwiseEquiv :=
      StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right hι (hcomp.symm ▸ hConstant)
    intro b
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff k).mp hkFE b.as.unop
  have _ : ∀ b, (k.app b).toFunctor.IsEquivalence := hkEquiv
  let eqvK := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence k
  let a : (schemeStack Y.scheme).toSchPseudofunctor ⟶ (schemeStack Y.scheme).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 Y.scheme))
  have haE : IsRepresentableWith (HoldsViaSome @Etale) a :=
    schemeMap_isRepresentableWith (𝟙 Y.scheme) (P := @Etale) (inferInstance : Etale (𝟙 Y.scheme))
  have haS : IsRepresentableWith (HoldsViaSome @Surjective) a :=
    schemeMap_isRepresentableWith (𝟙 Y.scheme) (P := @Surjective)
      (inferInstance : Surjective (𝟙 Y.scheme))
  have hkFF : ∀ b : Scheme.{0}ᵒᵖ,
      (k.app ⟨b⟩).toFunctor.Full ∧ (k.app ⟨b⟩).toFunctor.Faithful :=
    fun b => ⟨inferInstance, inferInstance⟩
  let p : StackInGroupoids.Hom (schemeStack Y.scheme) I.W.toStack := a ≫ k
  have hpE : IsRepresentableWith (HoldsViaSome @Etale) p :=
    isRepresentableWith_comp_of_section (HoldsViaSome @Etale) a k eqvK.inv hkFF
      eqvK.counit I.W.toStack.isGroupoid haE
  have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p :=
    isRepresentableWith_comp_of_section (HoldsViaSome @Surjective) a k eqvK.inv hkFF
      eqvK.counit I.W.toStack.isGroupoid haS
  have hDimEq : topologicalKrullDim Y.scheme = I.dimension :=
    I.dimension_eq_atlas Y.scheme p hpE hpS
  have _ : Nonempty Y.scheme := hYirr.toNonempty
  have _ : SmoothOfRelativeDimension d Y.structureMap := hd.choose_spec
  rw [← hDimEq]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
    Y.structureMap

end HodgeAtoms

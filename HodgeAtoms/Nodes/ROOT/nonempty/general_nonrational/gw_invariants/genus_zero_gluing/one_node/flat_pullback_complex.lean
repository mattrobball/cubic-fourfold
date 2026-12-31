module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.class_of_matching
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.matching_witnesses
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- **Flat pullback of the virtual class.** Let `X' ⟶ B'` lie over `X ⟶ B` such that `B' ⟶ B` is
representable and flat and `X'` is étale over the fibre product of `X` and `B'`. If the complex of an
obstruction theory of `X'` over `B'` is the pullback of the complex of one of `X` over `B`, then the virtual
class of `X'` is the flat pullback of the virtual class of `X`. Nothing is asked of the arrows. -/
theorem behrendFantechiVirtualClass_flatPullback_of_complex {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B') (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : Cell(X'.X, B.X; g.left.vcomp p.left, p'.left.vcomp i.left))
    (het : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left i.left g.left p'.left e))
    (hi : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s) (hb : b + s = b')
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (E' : RelativePerfectObstructionTheory (X := X'.X) (Y := B'.X) p'.left hX'.1 hB'.1)
    (hE' : BehrendFantechiConeWitness (E := E') hX' hB' p' r₁ r₀)
    (θ : Nonempty (@Iso (DerivedCategory.{1} (DifferentialStackModules X'.X)) inferInstance
      (DerivedCategory.Q.obj E'.resolution)
      ((dmStackDerivedPullback g.left hX.1 hX'.1).obj (DerivedCategory.Q.obj E.resolution))))
    (hd : b + (r₀ : ℤ) - r₁ + (s : ℤ) = b' + (r₀ : ℤ) - r₁) :
    rationalChowReindex hd (rationalChowFlatPullback hX' hX g flat s pure _
      (behrendFantechiVirtualClass hX hB p E hE)) = behrendFantechiVirtualClass hX' hB' p' E' hE' := by
  obtain ⟨θ⟩ := θ
  have hdesc := relativeDmCotangentDescent_lowDegree_of_lift hX.1 hX'.1 hB.1 hB'.1 g.left i.left e het
    E.presentation E'.presentation
  obtain ⟨F, -, compatibleF, ranks, termwise⟩ :=
    RelativePerfectObstructionTheory.exists_compatibleBaseChange_termwise_of_comparison
      (hX' := hX'.1) (hB' := hB'.1) E g.left i.left e E'.presentation hdesc.1 hdesc.2
  obtain ⟨hE₀, hF, k, cartesian, coneEq⟩ := bfConeWitnesses_matching hX hX' hB hB' p p' g i e het hi
    E hE.geometry F compatibleF (ranks r₁ r₀ hE.geometry.ranks) termwise
  have h := behrendFantechiVirtualClass_pullback_of_matching (s := s) hX hX' hB hB' p p' g i e flat pure hb
    E F compatibleF hE hF hE₀ F compatibleF hF k cartesian coneEq
  obtain ⟨φ, -⟩ := compatibleF
  have h' := behrendFantechiVirtualClass_eq_of_arrows hX' hB' p' E' F hE' hF (φ.symm ≪≫ θ.symm) rfl
  rw [rationalChowReindex_rfl] at h'
  exact h.trans h'

end HodgeAtoms.Stack

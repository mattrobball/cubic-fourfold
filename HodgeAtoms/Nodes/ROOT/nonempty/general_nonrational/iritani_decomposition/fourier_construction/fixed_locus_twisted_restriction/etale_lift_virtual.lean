module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.matching_witnesses
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.class_of_matching
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change_descent

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Flat pullback of a compatible virtual class when the comparison
map to the fibre product is étale. This permits an ordering cover on the
source even when the base square itself is not Cartesian. -/
theorem behrendFantechiVirtualClass_etaleLift
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (lift : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left i.left g.left p'.left e))
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s)
    (degree : b + s = b')
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (E' : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (compatible : E.IsBaseChangeCompatible E' g.left i.left e)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) (hE' : BehrendFantechiConeWitness (E := E') hX' hB' p' r₁ r₀) :
    rationalChowReindex (X := X'.X) (show b + (r₀ : ℤ) - r₁ + s = b' + r₀ - r₁ by omega)
      (rationalChowFlatPullback hX' hX g flat s pure _ (behrendFantechiVirtualClass hX hB p E hE)) =
      behrendFantechiVirtualClass hX' hB' p' E' hE' := by
  obtain ⟨h₀,h₁⟩ := relativeDmCotangentDescent_lowDegree_of_lift hX.1 hX'.1 hB.1 hB'.1
    g.left i.left e lift E.presentation E'.presentation
  obtain ⟨F,_,hc,hr,hw⟩ := E.exists_compatibleBaseChange_termwise_of_comparison
    g.left i.left e E'.presentation h₀ h₁
  obtain ⟨hE₀,hF,k,cart,cone⟩ := bfConeWitnesses_matching hX hX' hB hB' p p' g i e lift
    baseFlat E hE.geometry F hc (hr r₁ r₀ hE.geometry.ranks) hw
  exact behrendFantechiVirtualClass_pullback_of_matching hX hX' hB hB' p p' g i e
    flat pure degree E E' compatible hE hE' hE₀ F hc hF k cart cone

end HodgeAtoms.Stack

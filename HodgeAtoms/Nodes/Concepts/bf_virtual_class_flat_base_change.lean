module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bf_cone_flat_base_change_witness
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.class_of_matching

@[expose] public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Flat base change pulls back the relative class, with the Chow shift of the flat map. -/
@[blueprint "bf_virtual_class_flat_base_change"]
theorem behrendFantechiVirtualClass_flatBaseChange
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (square : TwoCartesianSquare p.left i.left)
    (apex : square.apex = X'.X.toSchPseudofunctor)
    (first : HEq square.fst g.left) (second : HEq square.snd p'.left)
    (comm : HEq square.comm e)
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
  obtain ⟨hE₀, F, hF, k, -, compatibleF, cartesian₀, coneEq₀⟩ :=
    bfConeFlatBaseChangeWitness hX hX' hB hB' p p' g i e square apex first second comm
      baseFlat E hE.geometry E'.presentation
  exact behrendFantechiVirtualClass_pullback_of_matching hX hX' hB hB' p p' g i e flat pure degree
    E E' compatible hE hE' hE₀ F compatibleF hF k cartesian₀ coneEq₀

end HodgeAtoms.Stack

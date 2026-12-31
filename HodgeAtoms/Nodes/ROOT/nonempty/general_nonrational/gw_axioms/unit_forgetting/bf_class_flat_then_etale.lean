module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On a constant-rank piece of the source, apply flat base change to the intermediate
relative theory and then compare with the theory over the étale target of the new base. -/
@[blueprint "bf_class_flat_then_etale"]
theorem behrendFantechiVirtualClass_flatThenEtale
    {K : Type} [Field K]
    {X X' B C B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (hC : SmoothAlgebraicStackOfDimension C b')
    (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (d : StackOver.Hom X' C) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (π : StackOver.Hom C B) (i : StackOver.Hom C B')
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ d.left ≫ π.left)
    (e' : ((𝟙 X'.X : StackInGroupoids.Hom X'.X X'.X) ≫ p'.left :
      X'.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) ≅ d.left ≫ i.left)
    (square : TwoCartesianSquare p.left π.left)
    (apex : square.apex = X'.X.toSchPseudofunctor)
    (first : HEq square.fst g.left) (second : HEq square.snd d.left) (comm : HEq square.comm e)
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) π.left)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) i.left) (degree : b + s = b')
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (EC : RelativePerfectObstructionTheory d.left hX'.1 hC.1)
    (E' : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (hFlat : E.IsBaseChangeCompatible EC g.left π.left e)
    (hEtale : E'.IsBaseChangeCompatible EC (𝟙 X'.X) i.left e')
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hEC : BehrendFantechiConeWitness (E := EC) hX' hC d r₁ r₀)
    (hE' : BehrendFantechiConeWitness (E := E') hX' hB' p' r₁ r₀) :
    rationalChowReindex (X := X'.X) (show b + (r₀ : ℤ) - r₁ + s = b' + r₀ - r₁ by omega)
      (rationalChowFlatPullback hX' hX g flat s pure _ (behrendFantechiVirtualClass hX hB p E hE)) =
      behrendFantechiVirtualClass hX' hB' p' E' hE' :=
  (behrendFantechiVirtualClass_flatBaseChange hX hX' hB hC p d g π e square apex first second comm
    baseFlat flat pure degree E EC hFlat hE hEC).trans
    (behrendFantechiVirtualClass_etaleRelativeBase hX' hB' hC p' d i e' etale
      E' EC hEtale hE' hEC).symm

end HodgeAtoms.Stack

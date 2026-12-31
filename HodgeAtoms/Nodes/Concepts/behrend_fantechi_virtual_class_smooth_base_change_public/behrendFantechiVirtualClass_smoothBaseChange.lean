module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- Smooth base change pulls back the relative Behrend–Fantechi class in the shifted degree. -/
@[blueprint "behrend_fantechi_virtual_class_smooth_base_change"]
theorem behrendFantechiVirtualClass_smoothBaseChange
    {X X' B B' : StackOver S} {b b' : ℤ} {r₁ r₀ s : ℕ}
    (hX : DM X) (hX' : DM X')
    (hB : SmoothAlgebraicStackOfDimension B b)
    (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (f : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      p'.left ≫ f.left)
    (cartesian : IsObstructionBaseChangeSquare p p' g f e)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) f.left)
    (flat : IsFlatMorphismDMStacks g.left)
    (pure : IsPureRelativeDimensionDMStacks g.left s) (degree : b + s = b')
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (E' : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (pullbackComparison : RelativePerfectObstructionTheory.Pullback E E' g.left f.left e)
    (h : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) (h' : BehrendFantechiConeWitness (E := E') hX' hB' p' r₁ r₀) :
    (rationalChowReindex (X := X'.X) (show b + (r₀ : ℤ) - r₁ + s = b' + r₀ - r₁ by
      rw [← degree]
      ring))
      (rationalChowFlatPullback hX' hX g flat s pure _ (behrendFantechiVirtualClass hX hB p E h)) =
    behrendFantechiVirtualClass hX' hB' p' E' h' := by
  have baseFlat : IsRepresentableWith (HoldsViaSome @Flat) f.left := by
    refine ⟨smooth.1, smooth.2.1, ?_⟩
    intro U v
    obtain ⟨R, π, hπ⟩ := smooth.2.2 U v
    let _ := hπ
    exact ⟨R, π, inferInstance⟩
  obtain ⟨square, apex, first, second, comm⟩ := cartesian
  exact behrendFantechiVirtualClass_flatBaseChange hX hX' hB hB' p p' g f e
    square apex first second comm baseFlat flat pure degree E E'
    ⟨pullbackComparison.comparison, pullbackComparison.commutes⟩ h h'

end HodgeAtoms.Stack

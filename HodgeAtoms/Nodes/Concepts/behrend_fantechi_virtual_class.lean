module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.coneChartZeroSectionClass

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- Pull the intrinsic cone back along the marked quotient map to the degree `-1` dual
bundle. In Chow degree `b + r₀ - r₁`, apply the zero-section Gysin map (inverse to
flat pullback along the bundle projection) to the fundamental class of that inverse image. -/
@[blueprint "def.behrend_fantechi_virtual_class"]
def behrendFantechiVirtualClass
    {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (witness : BehrendFantechiConeWitness hX hB p E r₁ r₀) :
    rationalChowGroup X.X (b + (r₀ : ℤ) - (r₁ : ℤ)) :=
  let G := witness.presentation
  let M₁ := witness.M₁
  let V₁ := witness.V₁
  let hBundle := witness.bundleEq
  let hProj := witness.projectionEq
  let hV : DM ⟨V₁.total, V₁.proj.vcomp X.toBase⟩ :=
    Eq.mp (congrArg (fun Y => DM Y) hBundle) G.bundleDM
  let hProjLeft : (hBundle ▸ G.projection).left = V₁.proj := congrArg (·.left) hProj
  let hFlat : IsFlatMorphismDMStacks
      (Over.homMk V₁.proj rfl : StackOver.Hom ⟨V₁.total, V₁.proj.vcomp X.toBase⟩ X).left :=
    Eq.mp (congrArg IsFlatMorphismDMStacks hProjLeft)
      (Eq.rec (motive := fun Y (e : G.bundle = Y) =>
        IsFlatMorphismDMStacks (e ▸ G.projection).left) G.projectionFlat hBundle)
  let hDim : IsPureRelativeDimensionDMStacks
      (Over.homMk V₁.proj rfl : StackOver.Hom ⟨V₁.total, V₁.proj.vcomp X.toBase⟩ X).left r₁ :=
    Eq.mp (congrArg (fun f => IsPureRelativeDimensionDMStacks f r₁) hProjLeft)
      (Eq.rec (motive := fun Y (e : G.bundle = Y) =>
        IsPureRelativeDimensionDMStacks (e ▸ G.projection).left r₁) G.projectionDim hBundle)
  let coneSubstack : ClosedSubstack V₁.total :=
    cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hBundle)
      (G.cone.subcone.inverseImage G.quotient.left)
  coneChartZeroSectionClass X hX r₁ M₁ V₁ hV hFlat hDim coneSubstack (b + (r₀ : ℤ) - (r₁ : ℤ))

end HodgeAtoms.Stack

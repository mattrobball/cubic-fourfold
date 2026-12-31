module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
public import HodgeAtoms.Nodes.«def».chow.refined_gysin

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- The refined Gysin map of a regular closed immersion `i : U ⟶ A` of codimension `d` along
`g : X ⟶ A`, on all rational Chow groups of `X`. -/
def qrrFlowGRRGysin {U A X : StackOver B₀} (hU : IsSeparatedDMFiniteType U)
    (hA : IsSeparatedDMFiniteType A) (hX : IsSeparatedDMFiniteType X) (i : StackOver.Hom U A)
    (g : StackOver.Hom X A) (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left) :
    CH[X] →ₗ[ℚ] CH[StackOver.twoFibreProduct g i] :=
  DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ (m - (d : ℤ))).comp
    (refinedGysin hU hA hX i g d hi m)

/-- The refined Gysin map on a class of one degree. -/
theorem qrrFlowGRRGysin_lof {U A X : StackOver B₀} (hU : IsSeparatedDMFiniteType U)
    (hA : IsSeparatedDMFiniteType A) (hX : IsSeparatedDMFiniteType X) (i : StackOver.Hom U A)
    (g : StackOver.Hom X A) (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (m : ℤ) (x : rationalChowGroup X.X m) :
    qrrFlowGRRGysin hU hA hX i g d hi (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) m x) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup (StackOver.twoFibreProduct g i).X d) (m - (d : ℤ))
        (refinedGysin hU hA hX i g d hi m x) :=
  DirectSum.toModule_lof ℚ m x

end HodgeAtoms

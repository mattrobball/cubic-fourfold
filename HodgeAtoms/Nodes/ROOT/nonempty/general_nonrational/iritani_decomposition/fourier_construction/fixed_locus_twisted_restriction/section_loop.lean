module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Restriction of a universal loop to a group point using the section of the projection. -/
noncomputable def bigJFixed_section_loop {Q W D : SchPseudofunctor.{0}}
    {π : W ⟶ Q} {s : Q ⟶ W} (us : s ≫ π ≅ 𝟙 Q)
    (q : Q ⟶ D) (η : π ≫ q ≅ π ≫ q) : q ≅ q :=
  let d := (α_ s π q).symm ≪≫ whiskerRightIso us q ≪≫ (λ_ q)
  d.symm ≪≫ whiskerLeftIso s η ≪≫ d

end HodgeAtoms.Stack

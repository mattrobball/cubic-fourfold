module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_action_comparison_maps
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open Pseudofunctor.CoGrothendieck (map)
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false in
local notation "RingOnSchemes(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj

/-- The flattened action only depends on the projected point and the value of
the scalar, even if the two base points were identified by an equality. -/
theorem normalNativeScaledObject {Base : Scheme.{0}}
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget F).op ⋙ RingOnSchemes(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (a : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd (RingOnSchemes(Base)) F) (totalStackProj P)).CoGrothendieck)
    (x : P.CoGrothendieck) (r : (RingOnSchemes(Base)).obj (op x.base.base))
    (hx : (totalStackComparison P).obj ((map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (RingOnSchemes(Base)) F) (totalStackProj P))).obj a) = x)
    (hr : HEq a.fiber.fst.1.as.down r.down) :
    HEq a.fiber.fst.1.as r ∧
      (totalStackComparison P).obj ((map (nativeScalarAction L)).obj a) =
        ⟨x.base, (L.scalar x.base r).obj x.fiber⟩ := by
  subst x
  have h : a.fiber.fst.1.as = r := ULift.ext (eq_of_heq hr)
  subst r
  exact ⟨HEq.rfl, rfl⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q

/-- The curves `q : C ⟶ B` pulled back along `b : B' ⟶ B`. -/
abbrev pulledCurves {B C B' : StackInGroupoids.{0}} (b : StackInGroupoids.Hom B' B)
    (q : StackInGroupoids.Hom C B) : StackInGroupoids.Hom (twoFibreProductStack b q) B' :=
  fst(b,q)

/-- Let `M' ⟶ B'` lie over `M ⟶ B`. The curves `C ⟶ B`, pulled back first to `B'` and then to `M'`, map
to the curves pulled back to `M`. -/
abbrev pulledFamilyMap {M B C M' B' : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (p' : StackInGroupoids.Hom M' B') (g : StackInGroupoids.Hom M' M)
    (b : StackInGroupoids.Hom B' B) (c : Cell(M', B; g.vcomp p, p'.vcomp b)) :
    StackInGroupoids.Hom (twoFibreProductStack p' (pulledCurves b q)) (twoFibreProductStack p q) :=
  twoFibreProductLift.{0, 1} p q (fst(p',pulledCurves b q) ≫ g) (snd(p',pulledCurves b q) ≫ snd(b,q))
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ g p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ p' b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm p' (pulledCurves b q)) b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ (twoFibreProductComm b q) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ q).symm)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map

public section

open CategoryTheory Opposite

universe w v u

namespace HodgeAtoms.Stack

/-- The contracted-product map induced by a quotient-object morphism carries the canonical map
from the source torsor to the canonical map from the target torsor. -/
@[blueprint "pushforward_carrier_map_toMap"]
theorem QuotientIso.pushforwardCarrierMap_toMap
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    {A B A' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {x y : QuotientObject J A B d} (φ : A ⟶ A') (f : x ⟶ y) :
    x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ) ≫
      (f.pushforwardCarrierMap φ).hom =
    f.toIso.hom.hom ≫ y.torsor.toMap ((abelianSheafToGrpSheaf J).map φ) := by
  exact Sheaf.Torsor.toMap_mapLift _ _

end HodgeAtoms.Stack

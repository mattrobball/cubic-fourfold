module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.torsor_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack.api

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_carrier_map"]
def QuotientIso.pushforwardCarrierMap {d : A ⟶ B} {x y : QuotientObject J A B d}
    (φ₀ : A ⟶ A') (f : x ⟶ y) :
    (x.torsor.balancedTorsor φ₀).sheaf ⟶ (y.torsor.balancedTorsor φ₀).sheaf :=
  ObjectProperty.homMk
    { app := fun X => TypeCat.ofHom (fun s =>
        ⟨Functor.whiskerLeft (Over.forget X.unop).op f.carrierIso.inv.hom ≫ s.1, by
          intro W a p
          change s.1.app (op W) (f.carrierIso.inv.hom.app (op W.left) (y.torsor.act W.left a p)) = _
          rw [f.toIso.inv.map_smul, s.2 W a]
          rfl⟩)
      naturality := by intro X Y g; rfl }

end

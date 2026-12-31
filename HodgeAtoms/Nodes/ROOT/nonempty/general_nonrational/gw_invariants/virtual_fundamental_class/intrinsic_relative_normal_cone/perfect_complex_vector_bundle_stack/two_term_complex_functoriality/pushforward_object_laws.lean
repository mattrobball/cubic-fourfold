module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_toB
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.torsor_pushforward.api

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_object_laws"]
theorem QuotientObject.pushforward_object_laws {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d) :
    (∀ {X Y : C} (f : X ⟶ Y) (p : (x.torsor.balancedTorsor φ₀).sheaf.obj.obj (op Y)),
      B'.obj.map f.op (QuotientObject.pushforwardToB φ₀ φ₁ comm x Y p) =
        QuotientObject.pushforwardToB φ₀ φ₁ comm x X ((x.torsor.balancedTorsor φ₀).sheaf.obj.map f.op p)) ∧
    (∀ X (a : A'.obj.obj (op X)) (p : (x.torsor.balancedTorsor φ₀).sheaf.obj.obj (op X)),
      QuotientObject.pushforwardToB φ₀ φ₁ comm x X ((x.torsor.balancedTorsor φ₀).act X a p) =
        d'.hom.app (op X) a + QuotientObject.pushforwardToB φ₀ φ₁ comm x X p) := by
  constructor
  · intro X Y f p
    apply (Classical.choose_spec (QuotientObject.exists_unique_pushforward_toB φ₀ φ₁ comm x X _)).2
    intro Z g q
    have hc : B'.obj.map g.op (B'.obj.map f.op (QuotientObject.pushforwardToB φ₀ φ₁ comm x Y p)) = B'.obj.map (g ≫ f).op (QuotientObject.pushforwardToB φ₀ φ₁ comm x Y p) := by
      change (B'.obj.map f.op ≫ B'.obj.map g.op) _ = _
      rw [← B'.obj.map_comp, ← op_comp]
    exact hc.trans ((Classical.choose_spec (QuotientObject.exists_unique_pushforward_toB φ₀ φ₁ comm x Y p)).1 (g ≫ f) q)
  · intro X a p
    symm
    apply (Classical.choose_spec (QuotientObject.exists_unique_pushforward_toB φ₀ φ₁ comm x X _)).2
    intro Y g q
    erw [CategoryTheory.Sheaf.Torsor.balancedTorsor_act]
    have hd := ConcreteCategory.congr_hom (d'.hom.naturality g.op) a
    change d'.hom.app _ (A'.obj.map g.op a) = B'.obj.map g.op (d'.hom.app _ a) at hd
    let z : A'.obj.obj (op Y) := p.1.app (op (Over.mk g)) q
    change B'.obj.map g.op (d'.hom.app _ a + QuotientObject.pushforwardToB φ₀ φ₁ comm x X p) = φ₁.hom.app _ (x.toB Y q) + d'.hom.app _ (z + A'.obj.map g.op a)
    have hp : B'.obj.map g.op (QuotientObject.pushforwardToB φ₀ φ₁ comm x X p) = φ₁.hom.app (op Y) (x.toB Y q) + d'.hom.app (op Y) z := (Classical.choose_spec (QuotientObject.exists_unique_pushforward_toB φ₀ φ₁ comm x X p)).1 g q
    rw [(B'.obj.map _).hom.map_add, ← hd, hp, (d'.hom.app _).hom.map_add]
    change _ + (_ + d'.hom.app _ z) = _; abel

end

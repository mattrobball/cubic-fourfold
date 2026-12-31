module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_object_laws

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_object"]
noncomputable def QuotientObject.pushforwardObj {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d) :
    QuotientObject J A' B' d' where
  torsor := x.torsor.balancedTorsor φ₀
  toB := QuotientObject.pushforwardToB φ₀ φ₁ comm x
  toB_natural := (QuotientObject.pushforward_object_laws φ₀ φ₁ comm x).1
  equivariant := (QuotientObject.pushforward_object_laws φ₀ φ₁ comm x).2

end

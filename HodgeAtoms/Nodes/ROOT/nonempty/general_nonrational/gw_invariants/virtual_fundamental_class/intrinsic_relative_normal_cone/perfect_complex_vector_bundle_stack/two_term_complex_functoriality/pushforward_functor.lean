module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_map_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_object

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_functor"]
noncomputable def QuotientObject.pushforward {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') :
    QuotientObject J A B d ⥤ QuotientObject J A' B' d' where
  obj := QuotientObject.pushforwardObj φ₀ φ₁ comm
  map f :=
    HodgeAtoms.Stack.QuotientIso.ofCarrierIso
      { hom := QuotientIso.pushforwardCarrierMap φ₀ f
        inv := QuotientIso.pushforwardCarrierMap φ₀ (Groupoid.inv f)
        hom_inv_id := (QuotientIso.pushforward_map_laws φ₀ φ₁ comm f).2.2.1
        inv_hom_id := (QuotientIso.pushforward_map_laws φ₀ φ₁ comm f).2.2.2 }
      (QuotientIso.pushforward_map_laws φ₀ φ₁ comm f).1 (QuotientIso.pushforward_map_laws φ₀ φ₁ comm f).2.1
  map_id x := by
    apply HodgeAtoms.Stack.QuotientIso.carrierIso_injective
    apply Iso.ext
    ext X s
    apply Subtype.ext
    apply NatTrans.ext
    funext W
    ext p
    rfl
  map_comp f g := by
    apply HodgeAtoms.Stack.QuotientIso.carrierIso_injective
    apply Iso.ext
    ext X s
    apply Subtype.ext
    apply NatTrans.ext
    funext W
    ext p
    rfl

end

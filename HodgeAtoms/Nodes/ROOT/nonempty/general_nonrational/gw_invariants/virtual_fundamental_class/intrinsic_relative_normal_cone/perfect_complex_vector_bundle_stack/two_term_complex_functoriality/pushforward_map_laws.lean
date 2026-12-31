module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_carrier_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_toB
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.torsor_pushforward.api

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_map_laws"]
theorem QuotientIso.pushforward_map_laws {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    {x y : QuotientObject J A B d} (f : x ⟶ y) :
    (∀ X (a : A'.obj.obj (op X)) (p : (x.torsor.balancedTorsor φ₀).sheaf.obj.obj (op X)),
      (QuotientIso.pushforwardCarrierMap φ₀ f).hom.app (op X) ((x.torsor.balancedTorsor φ₀).act X a p) =
        (y.torsor.balancedTorsor φ₀).act X a ((QuotientIso.pushforwardCarrierMap φ₀ f).hom.app (op X) p)) ∧
    (∀ X (p : (x.torsor.balancedTorsor φ₀).sheaf.obj.obj (op X)),
      QuotientObject.pushforwardToB φ₀ φ₁ comm y X ((QuotientIso.pushforwardCarrierMap φ₀ f).hom.app (op X) p) =
        QuotientObject.pushforwardToB φ₀ φ₁ comm x X p) ∧
    QuotientIso.pushforwardCarrierMap φ₀ f ≫ QuotientIso.pushforwardCarrierMap φ₀ (Groupoid.inv f) = 𝟙 _ ∧
    QuotientIso.pushforwardCarrierMap φ₀ (Groupoid.inv f) ≫ QuotientIso.pushforwardCarrierMap φ₀ f = 𝟙 _ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X a p
    erw [CategoryTheory.Sheaf.Torsor.balancedTorsor_act, CategoryTheory.Sheaf.Torsor.balancedTorsor_act]
    apply Subtype.ext; apply NatTrans.ext; funext W; ext q; rfl
  · intro X p
    symm
    apply (Classical.choose_spec (QuotientObject.exists_unique_pushforward_toB φ₀ φ₁ comm y X _)).2
    intro Y g q
    have h := (Classical.choose_spec (QuotientObject.exists_unique_pushforward_toB φ₀ φ₁ comm x X p)).1
      g (f.carrierIso.inv.hom.app (op Y) q)
    change B'.obj.map g.op (QuotientObject.pushforwardToB φ₀ φ₁ comm x X p) = φ₁.hom.app (op Y) (y.toB Y q) + d'.hom.app (op Y) (p.1.app (op (Over.mk g)) (f.carrierIso.inv.hom.app (op Y) q))
    have hi : x.toB Y (f.carrierIso.inv.hom.app (op Y) q) = y.toB Y q :=
      (Groupoid.inv (f : x ⟶ y)).compatible Y q
    rw [hi] at h
    exact h
  · ext X s
    apply Subtype.ext; apply NatTrans.ext; funext W; ext p
    have h := ConcreteCategory.congr_hom (congrArg (fun h : x.torsor.sheaf ⟶ x.torsor.sheaf => h.hom.app (op W.unop.left)) f.carrierIso.hom_inv_id) p
    change f.carrierIso.inv.hom.app _ (f.carrierIso.hom.hom.app _ p) = p at h
    change s.1.app W (f.carrierIso.inv.hom.app _ (f.carrierIso.hom.hom.app _ p)) = s.1.app W p
    exact congrArg (fun q => s.1.app W q) h
  · ext X s
    apply Subtype.ext; apply NatTrans.ext; funext W; ext p
    have h := ConcreteCategory.congr_hom (congrArg (fun h : y.torsor.sheaf ⟶ y.torsor.sheaf => h.hom.app (op W.unop.left)) f.carrierIso.inv_hom_id) p
    change f.carrierIso.hom.hom.app _ (f.carrierIso.inv.hom.app _ p) = p at h
    change s.1.app W (f.carrierIso.hom.hom.app _ (f.carrierIso.inv.hom.app _ p)) = s.1.app W p
    exact congrArg (fun q => s.1.app W q) h

end

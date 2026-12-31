module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.torsor_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_well_defined"]
theorem QuotientObject.exists_unique_pushforward_toB {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d)
    (X : C) (s : (x.torsor.balancedTorsor φ₀).sheaf.obj.obj (op X)) :
    ∃! b : B'.obj.obj (op X), ∀ ⦃Y : C⦄ (g : Y ⟶ X) (p : x.torsor.sheaf.obj.obj (op Y)),
      B'.obj.map g.op b = φ₁.hom.app (op Y) (x.toB Y p) +
        d'.hom.app (op Y) (s.1.app (op (Over.mk g)) p) := by
  classical
  let v : ∀ (Y : C), (Y ⟶ X) → x.torsor.sheaf.obj.obj (op Y) → B'.obj.obj (op Y) := fun Y g p => φ₁.hom.app (op Y) (x.toB Y p) + d'.hom.app (op Y) (s.1.app (op (Over.mk g)) p)
  have vi : ∀ (Y : C) (g : Y ⟶ X) (p q : x.torsor.sheaf.obj.obj (op Y)), v Y g p = v Y g q := by
    intro Y g p q
    obtain ⟨a, ha, _⟩ := x.torsor.exists_unique_diff Y p q
    have hc := ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op Y)) comm) a
    change φ₁.hom.app _ (d.hom.app _ a) = d'.hom.app _ (φ₀.hom.app _ a) at hc
    rw [← ha]; dsimp only [v]
    have hs := s.2 (Over.mk g) a p
    change s.1.app (op (Over.mk g)) (x.torsor.act Y a p) = @Sub.sub (A'.obj.obj (op Y)) _ (s.1.app (op (Over.mk g)) p) (φ₀.hom.app _ a) at hs
    rw [x.equivariant, (φ₁.hom.app _).hom.map_add, hs]
    let z : A'.obj.obj (op Y) := s.1.app (op (Over.mk g)) p
    change φ₁.hom.app _ (x.toB Y p) + d'.hom.app _ z = φ₁.hom.app _ (d.hom.app _ a) + φ₁.hom.app _ (x.toB Y p) + d'.hom.app _ (z - φ₀.hom.app _ a)
    rw [(d'.hom.app _).hom.map_sub, hc]; abel
  have vn : ∀ (Y Z : C) (g : Y ⟶ X) (f : Z ⟶ Y) (p : x.torsor.sheaf.obj.obj (op Y)), B'.obj.map f.op (v Y g p) = v Z (f ≫ g) (x.torsor.sheaf.obj.map f.op p) := by
    intro Y Z g f p
    have hφ := ConcreteCategory.congr_hom (φ₁.hom.naturality f.op) (x.toB Y p)
    have hd := ConcreteCategory.congr_hom (d'.hom.naturality f.op) (s.1.app (op (Over.mk g)) p)
    have hs := ConcreteCategory.congr_hom (s.1.naturality (Over.homMk f : Over.mk (f ≫ g) ⟶ Over.mk g).op) p
    change s.1.app (op (Over.mk (f ≫ g))) (x.torsor.sheaf.obj.map f.op p) = A'.obj.map f.op (s.1.app (op (Over.mk g)) p) at hs
    change φ₁.hom.app _ (B.obj.map f.op (x.toB Y p)) = B'.obj.map f.op (φ₁.hom.app _ (x.toB Y p)) at hφ
    change d'.hom.app _ (A'.obj.map f.op (s.1.app (op (Over.mk g)) p)) = B'.obj.map f.op (d'.hom.app _ (s.1.app (op (Over.mk g)) p)) at hd
    dsimp only [v]; rw [(B'.obj.map _).hom.map_add, ← hφ, ← hd, x.toB_natural, ← hs]
  obtain ⟨S, hS, hl⟩ := x.torsor.locally_nonempty X
  let p : ∀ (Y : C) (f : Y ⟶ X), S f → x.torsor.sheaf.obj.obj (op Y) := fun Y f hf => Classical.choice (hl f hf)
  let F := B'.obj ⋙ forget AddCommGrpCat
  have hF : Presieve.IsSheaf J F := (isSheaf_iff_isSheaf_of_type _ _).mp ((Presheaf.isSheaf_iff_isSheaf_forget J B'.obj (forget AddCommGrpCat)).mp B'.property)
  let t : Presieve.FamilyOfElements F S.arrows := fun Y f hf => v Y f (p Y f hf)
  have ht : t.Compatible := (Presieve.compatible_iff_sieveCompatible t).mpr (by
    intro Y Z f g hf
    change v Z (g ≫ f) (p Z (g ≫ f) (S.downward_closed hf g)) = B'.obj.map g.op (v Y f (p Y f hf))
    exact (vi Z (g ≫ f) _ _).trans (vn Y Z f g (p Y f hf)).symm)
  obtain ⟨b, hb, hu⟩ := hF S hS t ht
  have hbr : ∀ (Y : C) (f : Y ⟶ X) (hf : S f), B'.obj.map f.op b = v Y f (p Y f hf) := fun Y f hf => hb f hf
  have all : ∀ ⦃Y : C⦄ (g : Y ⟶ X) (q : x.torsor.sheaf.obj.obj (op Y)), B'.obj.map g.op b = v Y g q := by
    intro Y g q
    apply (hF (S.pullback g) (J.pullback_stable g hS)).isSeparatedFor.ext
    intro Z f hf
    change B'.obj.map f.op (B'.obj.map g.op b) = B'.obj.map f.op (v Y g q)
    have hc : B'.obj.map f.op (B'.obj.map g.op b) = B'.obj.map (f ≫ g).op b := by
      change (B'.obj.map g.op ≫ B'.obj.map f.op) b = _
      rw [← B'.obj.map_comp, ← op_comp]
    rw [hc, hbr Z (f ≫ g) hf]
    exact (vi Z (f ≫ g) _ _).trans (vn Y Z g f q).symm
  refine ⟨b, all, ?_⟩
  intro c hc
  apply (hF S hS).isSeparatedFor.ext
  intro Y f hf
  change B'.obj.map f.op c = B'.obj.map f.op b
  exact (hc f (p Y f hf)).trans (hbr Y f hf).symm

end

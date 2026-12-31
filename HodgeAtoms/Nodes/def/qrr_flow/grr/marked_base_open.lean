module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_iso_open
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false in
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
open TauCeti.Stack.twoFiberProduct (fst snd)

/-- Sections matched by an isomorphism of two pulled back scheme families have a common open neighbourhood on the two pulled back stacks of sections. -/
theorem qrrMarkedBaseChangeOpen {Q M₁ M₂ U₁ U₂ : StackInGroupoids.{u}}
    (x : Q.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor)
    (g : Q.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor)
    (π₁ : U₁.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor)
    (π₂ : U₂.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor)
    (σ₁ : M₁.toSchPseudofunctor ⟶ U₁.toSchPseudofunctor)
    (σ₂ : M₂.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor) (r₁ : σ₁ ≫ π₁ ≅ 𝟙 _) (r₂ : σ₂ ≫ π₂ ≅ 𝟙 _)
    (K₁ : CoGrothendieck M₁.toSchPseudofunctor ⥤ Scheme.{u}) (b₁ : ∀ z, K₁.obj z ⟶ z.base)
    (h₁ : ∀ {z w} (f : z ⟶ w), IsPullback (K₁.map f) (b₁ z) (b₁ w) f.base)
    (K₂ : CoGrothendieck M₂.toSchPseudofunctor ⥤ Scheme.{u}) (b₂ : ∀ z, K₂.obj z ⟶ z.base)
    (h₂ : ∀ {z w} (f : z ⟶ w), IsPullback (K₂.map f) (b₂ z) (b₂ w) f.base)
    (A₁ : SectionStack K₁ b₁ h₁ π₁) (A₂ : SectionStack K₂ b₂ h₂ π₂)
    (k₁ : ∀ z, (sectionPresheaf K₁ b₁ h₁).obj (op z))
    (k₂ : ∀ z, (sectionPresheaf K₂ b₂ h₂).obj (op z))
    (hk₁ : ∀ (T : Scheme.{u}) (m : M₁.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : m ≅ val(π₁,T,val(σ₁,T,m))),
      (k₁ at(T,m)).1 ≫ K₁.map ((CoGrothendieck.ι _ T).map θ.hom) = (A₁.point at(T,val(σ₁,T,m))).1)
    (hk₂ : ∀ (T : Scheme.{u}) (m : M₂.toSchPseudofunctor.obj ⟨op T⟩)
      (θ : m ≅ val(π₂,T,val(σ₂,T,m))),
      (k₂ at(T,m)).1 ≫ K₂.map ((CoGrothendieck.ι _ T).map θ.hom) = (A₂.point at(T,val(σ₂,T,m))).1)
    (L : CoGrothendieck.map x ⋙ K₁ ⟶ CoGrothendieck.map g ⋙ K₂)
    (hL : ∀ z, L.app z ≫ b₂ ((CoGrothendieck.map g).obj z) = b₁ ((CoGrothendieck.map x).obj z))
    (hi : ∀ z, IsIso (L.app z))
    (hk : ∀ (T : Scheme.{u}) (q : Q.toSchPseudofunctor.obj ⟨op T⟩),
      (k₁ at(T,val(x,T,q))).1 ≫ L.app at(T,q) = (k₂ at(T,val(g,T,q))).1) :
    ∃ (t₁ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack x π₁).toSchPseudofunctor)
      (t₂ : Q.toSchPseudofunctor ⟶ (twoFibreProductStack g π₂).toSchPseudofunctor)
      (A : StackInGroupoids.{u})
      (u₁ : A.toSchPseudofunctor ⟶ (twoFibreProductStack x π₁).toSchPseudofunctor)
      (u₂ : A.toSchPseudofunctor ⟶ (twoFibreProductStack g π₂).toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor),
      representableOpenImmersion (twoFibreProductStack x π₁).toSchPseudofunctor
        A.toSchPseudofunctor u₁ ∧
      representableOpenImmersion (twoFibreProductStack g π₂).toSchPseudofunctor
        A.toSchPseudofunctor u₂ ∧
      Nonempty (u₁ ≫ (fst.{u + 1, u} x π₁) ≅ u₂ ≫ (fst.{u + 1, u} g π₂)) ∧ Nonempty (s ≫ u₁ ≅ t₁) ∧
      Nonempty (s ≫ u₂ ≅ t₂) ∧ Nonempty (t₁ ≫ (snd.{u + 1, u} x π₁) ≅ x ≫ σ₁) ∧
      Nonempty (t₂ ≫ (snd.{u + 1, u} g π₂) ≅ g ≫ σ₂) := by
  have matched_of_marks {T A A' B B' E : Scheme.{u}} {p : T ⟶ A}
      {a : A ⟶ A'} {l : A ⟶ B} {l' : A' ⟶ B'} {a' : B ⟶ B'} {q : T ⟶ E} {e : E ⟶ B'} {f : B' ⟶ E}
      {r : B ⟶ E} {k : T ⟶ A'} {k' : T ⟶ B'} (h₁ : p ≫ a = k) (h₂ : q ≫ e = k') (hk : k ≫ l' = k')
      (n : a ≫ l' = l ≫ a') (hf : e ≫ f = 𝟙 E) (hr : r = a' ≫ f) : p ≫ l ≫ r = q := by
    rw [hr, ← Category.assoc l, ← n, Category.assoc, ← Category.assoc, h₁, ← Category.assoc, hk, ← h₂,
      Category.assoc, hf, Category.comp_id]
  obtain ⟨B₁, e₁⟩ := exists_pulled_points x π₁ K₁ b₁ h₁ A₁
  obtain ⟨B₂, e₂⟩ := exists_pulled_points g π₂ K₂ b₂ h₂ A₂
  let cell₁ : 𝟙 _ ≫ x ≅ (x ≫ σ₁) ≫ π₁ :=
    λ_ x ≪≫ (α_ x σ₁ π₁ ≪≫ whiskerLeftIso x r₁ ≪≫ ρ_ x).symm
  let cell₂ : 𝟙 _ ≫ g ≅ (g ≫ σ₂) ≫ π₂ :=
    λ_ g ≪≫ (α_ g σ₂ π₂ ≪≫ whiskerLeftIso g r₂ ≪≫ ρ_ g).symm
  let t₁ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} x π₁ (𝟙 _) (x ≫ σ₁) cell₁
  let t₂ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g π₂ (𝟙 _) (g ≫ σ₂) cell₂
  let c₁ : t₁ ≫ (fst.{u + 1, u} x π₁) ≅ 𝟙 _ := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} x π₁ _ _ cell₁
  let c₂ : t₂ ≫ (fst.{u + 1, u} g π₂) ≅ 𝟙 _ := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} g π₂ _ _ cell₂
  let d₁ : t₁ ≫ (snd.{u + 1, u} x π₁) ≅ x ≫ σ₁ := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} x π₁ _ _ cell₁
  let d₂ : t₂ ≫ (snd.{u + 1, u} g π₂) ≅ g ≫ σ₂ := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} g π₂ _ _ cell₂
  clear_value c₁ c₂ d₁ d₂
  have p₁ := sectionStack_pulled_mark x π₁ K₁ b₁ h₁ A₁ B₁ e₁ σ₁ k₁ hk₁ t₁ c₁ d₁
  have p₂ := sectionStack_pulled_mark g π₂ K₂ b₂ h₂ A₂ B₂ e₂ σ₂ k₂ hk₂ t₂ c₂ d₂
  clear_value t₁ t₂
  clear e₁ e₂ hk₁ hk₂ cell₁ cell₂
  obtain ⟨A, u₁, u₂, s, o₁, o₂, i, j₁, j₂⟩ := qrrIsoMarkedOpen
    (P₁ := twoFibreProductStack x π₁) (P₂ := twoFibreProductStack g π₂) (fst.{u + 1, u} x π₁) (fst.{u + 1, u} g π₂)
    (CoGrothendieck.map x ⋙ K₁) (CoGrothendieck.map g ⋙ K₂)
    (fun z => b₁ ((CoGrothendieck.map x).obj z)) (fun z => b₂ ((CoGrothendieck.map g).obj z))
    (fun f => h₁ ((CoGrothendieck.map x).map f)) (fun f => h₂ ((CoGrothendieck.map g).map f))
    B₁ B₂ L hL hi t₁ t₂ (c₁ ≪≫ c₂.symm)
    (by
      intro T q
      let J := CoGrothendieck.ι Q.toSchPseudofunctor T ⋙ CoGrothendieck.map g ⋙ K₂
      let a₁ : val((fst.{u + 1, u} x π₁),T,val(t₁,T,q)) ⟶ q := (c₁.hom.as.app ⟨op T⟩).toNatTrans.app q
      let a₂ : val((fst.{u + 1, u} g π₂),T,val(t₂,T,q)) ⟶ q := (c₂.hom.as.app ⟨op T⟩).toNatTrans.app q
      let a₃ : q ⟶ val((fst.{u + 1, u} g π₂),T,val(t₂,T,q)) := (c₂.inv.as.app ⟨op T⟩).toNatTrans.app q
      have a₂₃ : a₂ ≫ a₃ = 𝟙 _ :=
        congrArg (fun k => (k.as.app ⟨op T⟩).toNatTrans.app q) c₂.hom_inv_id
      have he : J.map a₂ ≫ J.map a₃ = 𝟙 _ := by rw [← J.map_comp, a₂₃, J.map_id]
      exact matched_of_marks (e := J.map a₂) (f := J.map a₃) (a' := J.map a₁)
        (p₁ T q) (p₂ T q) (hk T q) (L.naturality ((CoGrothendieck.ι _ T).map a₁))
        he (J.map_comp a₁ a₃))
  exact ⟨t₁, t₂, A, u₁, u₂, s, o₁, o₂, i, j₁, j₂, ⟨d₁⟩, ⟨d₂⟩⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_localization

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

/-- Localize a functor of classes and choose an additive representative of each
localized class. The roof formula follows by cancelling the denominator class. -/
@[blueprint "localized_picard_assignment_of_classes"]
theorem exists_localizedAssignment_of_classes
    {B X D E : Type*} [Category* B] [Category* X] [Category* D] [Category* E]
    (H : X → PicardStackDiagram B) (h : ∀ K, (H K).Transition)
    (Q : X ⥤ D) (W : MorphismProperty X) [Q.IsLocalization W]
    (G : X ⥤ E) (hG : W.IsInvertedBy G)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (classOf : ∀ {K L}, (H K).Hom (H L) (h K) (h L) → (G.obj K ⟶ G.obj L))
    (class_surj : ∀ K L, Function.Surjective (@classOf K L))
    (class_eq : ∀ {K L} (a b : (H K).Hom (H L) (h K) (h L)),
      classOf a = classOf b ↔ a.IsIsomorphic b)
    (class_id : ∀ K, @classOf K K PicardStackMorphism.id = 𝟙 (G.obj K))
    (class_comp : ∀ {K L M} (a : (H K).Hom (H L) (h K) (h L))
        (b : (H L).Hom (H M) (h L) (h M)), classOf (a.comp b) = classOf a ≫ classOf b)
    (class_chain : ∀ {K L} (f : K ⟶ L), classOf (chain f) = G.map f) :
    ∃ F : LocalizedMaps H h Q.obj, IsLocalizedAssignment H h Q (@F) (@chain) := by
  classical
  let G' := Localization.lift G hG Q
  let e : Q ⋙ G' ≅ G := Localization.fac G hG Q
  let liftClass {K L : X} (f : Q.obj K ⟶ Q.obj L) : G.obj K ⟶ G.obj L :=
    e.inv.app K ≫ G'.map f ≫ e.hom.app L
  let F : LocalizedMaps H h Q.obj := fun {K L} f =>
    Classical.choose (class_surj K L (@liftClass K L f))
  have class_F {K L : X} (f : Q.obj K ⟶ Q.obj L) :
      classOf (@F K L f) = @liftClass K L f :=
    Classical.choose_spec (class_surj K L (@liftClass K L f))
  have lift_id (K : X) : @liftClass K K (𝟙 (Q.obj K)) = 𝟙 (G.obj K) := by
    simp [liftClass]
  have lift_comp {K L M : X} (f : Q.obj K ⟶ Q.obj L) (g : Q.obj L ⟶ Q.obj M) :
      @liftClass K M (f ≫ g) = @liftClass K L f ≫ @liftClass L M g := by
    simp [liftClass, Category.assoc]
  have lift_map {K L : X} (f : K ⟶ L) : liftClass (Q.map f) = classOf (chain f) := by
    change e.inv.app K ≫ (Q ⋙ G').map f ≫ e.hom.app L = _
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc, class_chain]
  have lift_iso {K L : X} (f : Q.obj K ⟶ Q.obj L) (hf : IsIso f) :
      IsIso (@liftClass K L f) := by
    have := hf
    dsimp only [liftClass]
    infer_instance
  have isEquiv {K L : X} (a : (H K).Hom (H L) (h K) (h L))
      (ha : IsIso (classOf a)) : IsEquivalence a := by
    have := ha
    obtain ⟨b, hb⟩ := class_surj L K (inv (classOf a))
    refine ⟨b, (class_eq _ _).mp ?_, (class_eq _ _).mp ?_⟩
    · rw [class_comp, class_id, hb, IsIso.hom_inv_id]
    · rw [class_comp, class_id, hb, IsIso.inv_hom_id]
  refine ⟨@F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K L f
    exact (class_eq _ _).mp ((class_F (Q.map f)).trans (lift_map f))
  · intro K
    apply (class_eq _ _).mp
    rw [class_F, lift_id, class_id]
  · intro K L M f g
    apply (class_eq _ _).mp
    rw [class_comp, class_F, class_F, class_F, lift_comp]
  · intro K L f hf
    apply isEquiv
    rw [class_F]
    exact lift_iso f hf
  · intro K P α hα
    apply isEquiv
    rw [← lift_map]
    exact lift_iso (Q.map α) hα
  · intro K L P α ψ f _ hroof inverse hinverse _
    have leftInv := (class_eq _ _).mpr hinverse
    rw [class_comp, class_id] at leftInv
    have roofClass : classOf (chain α) ≫ @liftClass K L f = classOf (chain ψ) := by
      rw [← lift_map α, ← lift_comp, hroof, lift_map]
    apply (class_eq _ _).mp
    rw [class_F, class_comp, ← roofClass, ← Category.assoc, leftInv, Category.id_comp]

end HodgeAtoms.Stack.PicardStackDiagram

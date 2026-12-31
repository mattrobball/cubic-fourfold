module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_diagram_section_translator

public section
open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Arbitrary choices of sections on the tests of a torsor diagram give
unique transition labels on all arrows. The labels compose in action
order and are trivial on section-preserving arrows. -/
theorem torsorSectionArrowLabels {S : Scheme.{u}} (G : Grp (Over S))
    {D : Type*} [Category* D]
    (R : D ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) :
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget _
    let T := R ⋙ torsorTotalSpace G
    let E := T ⋙ Mod.forget (D := Over S) G.X
    let p := Functor.whiskerLeft R (torsorTotalProjection G)
    ∀ (s : ∀ x, B.obj x ⟶ E.obj x) (_ : ∀ x, s x ≫ p.app x = 𝟙 _),
    ∃ k : ∀ {x y}, (x ⟶ y) → (B.obj x ⟶ G.X),
      (∀ {x y} (f : x ⟶ y),
        let a : B.obj x ⟶ (T.obj y).X := s x ≫ E.map f
        let b : B.obj x ⟶ (T.obj y).X := B.map f ≫ s y
        k f • a = b ∧ ∀ g : B.obj x ⟶ G.X, g • a = b → g = k f) ∧
      (∀ {x y} (f : x ⟶ y), s x ≫ E.map f = B.map f ≫ s y → k f = 1) ∧
      (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), k (f ≫ g) = (B.map f ≫ k g) * k f) := by
  intro B T E p s hs
  have lift (x y : D) (f : x ⟶ y) :
      ∃ k : B.obj x ⟶ G.X,
        let a : B.obj x ⟶ (T.obj y).X := s x ≫ E.map f
        let b : B.obj x ⟶ (T.obj y).X := B.map f ≫ s y
        k • a = b ∧ ∀ g : B.obj x ⟶ G.X, g • a = b → g = k := by
    let r : QuotientStackObj G.X (Over.mk (𝟙 S)) (R.obj y).base := (R.obj y).fiber
    let := r.act
    let := r.isTorsor
    have w : (s x ≫ E.map f) ≫ p.app y = (B.map f ≫ s y) ≫ p.app y := by
      have pn : E.map f ≫ p.app y = p.app x ≫ B.map f := p.naturality f
      rw [Category.assoc, pn, ← Category.assoc, hs, Category.id_comp,
        Category.assoc, hs, Category.comp_id]
    let h := fppfTorsorSectionTranslator (G := G.X) r.π (s x ≫ E.map f) (B.map f ≫ s y) w
    exact ⟨h.val, h.property⟩
  choose k hk using lift
  refine ⟨fun {_ _} f => k _ _ f, fun {_ _} f => hk _ _ f, ?_, ?_⟩
  · intro x y f hf
    exact ((hk x y f).2 1 ((one_smul _ _).trans hf)).symm
  · intro x y z f g
    apply Eq.symm
    apply (hk x z (f ≫ g)).2
    let : ModObj G.X (E.obj y) := (T.obj y).mod
    let : ModObj G.X (E.obj z) := (T.obj z).mod
    have hm : IsModHom G.X (E.map g) := (T.map g).isModHom
    have w := congrArg (· ≫ E.map g) (hk x y f).1
    dsimp only at w ⊢
    rw [IsModHom.map_smul, Category.assoc, Category.assoc] at w
    rw [E.map_comp, B.map_comp, mul_smul, w, ← ModObj.comp_smul, (hk y z g).1,
      Category.assoc]

end HodgeAtoms

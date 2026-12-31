module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_step

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The families of marked maps pulled back along a map to a stable-map stack. -/
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β

/-- Splitting off the last arm of an ordered simultaneous gluing gives
one-node gluing data natural in the test object. -/
theorem bigJFixed_binary_deck_step (Y : SmoothProjectiveComplexVariety) {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k) {Q : StackOver (Spec (.of ℂ))}
    (x : StackOver.Hom Q M(Y,n₁,β₁)) (y : StackOver.Hom Q M(Y,n₂,β₂))
    (g : StackOver.Hom Q M(Y,k,β)) {n : ℕ} :
    let A := fam(x,Y,n₁,β₁)
    let B := fam(y,Y,n₂,β₂)
    let G := fam(g,Y,k,β)
    ∀ (X : Q.X.toSchPseudofunctor.CoGrothendieck → Fin (n+2) → Scheme.{0})
      (s : ∀ z, Fin (n+1) → ((G.obj z).base.left ⟶ X z 0))
      (t : ∀ z (i : Fin (n+1)), (G.obj z).base.left ⟶ X z i.succ)
      (p : ∀ z (i : Fin (n+1)), X z i.castSucc ⟶ (A.obj z).fiber.of.obj.curve.total)
      (q : ∀ z i, X z i ⟶ (G.obj z).fiber.of.obj.curve.total)
      (_hp : ∀ z (i : Fin n), s z i.castSucc ≫ p z 0 = t z i.castSucc ≫ p z i.succ)
      (_hq : ∀ z i, s z i ≫ q z 0 = t z i ≫ q z i.succ)
      (_up : ∀ z (Z : Scheme.{0}) (f : ∀ i : Fin (n+1), X z i.castSucc ⟶ Z),
        (∀ i : Fin n, s z i.castSucc ≫ f 0 = t z i.castSucc ≫ f i.succ) →
          ∃! b : (A.obj z).fiber.of.obj.curve.total ⟶ Z, ∀ i, p z i ≫ b = f i)
      (_uq : ∀ z (Z : Scheme.{0}) (f : ∀ i, X z i ⟶ Z),
        (∀ i, s z i ≫ f 0 = t z i ≫ f i.succ) →
          ∃! b : (G.obj z).fiber.of.obj.curve.total ⟶ Z, ∀ i, q z i ≫ b = f i)
      (L : ∀ z, (A.obj z).base ≅ (G.obj z).base)
      (R : ∀ z, (B.obj z).base ≅ (G.obj z).base)
      (I : ∀ z, X z (Fin.last (n+1)) ≅ (B.obj z).fiber.of.obj.curve.total),
    (∀ z, ∃ h, (L z).hom.left = eqToHom h) →
    (∀ z, ∃ h, (R z).hom.left = eqToHom h) →
    (∀ z, s z (Fin.last n) ≫ p z 0 = (L z).inv.left ≫ (A.obj z).fiber.of.obj.curve.marking i₁) →
    (∀ z, t z (Fin.last n) ≫ (I z).hom = (R z).inv.left ≫ (B.obj z).fiber.of.obj.curve.marking i₂) →
    (∀ z (j : Fin (n+1)), q z j.castSucc ≫ (G.obj z).fiber.of.obj.curve.toBase =
      p z j ≫ (A.obj z).fiber.of.obj.curve.toBase ≫ (L z).hom.left) →
    (∀ z (j : Fin (n+1)), q z j.castSucc ≫ (G.obj z).fiber.of.obj.map ≫
      pullback.fst Y.structureMap (G.obj z).base.hom =
      p z j ≫ (A.obj z).fiber.of.obj.map ≫ pullback.fst Y.structureMap (A.obj z).base.hom) →
    (∀ z (u : {u // u ≠ i₁}), ∃ (j : Fin (n+1)) (l : (A.obj z).base.left ⟶ X z j.castSucc),
      l ≫ p z j = (A.obj z).fiber.of.obj.curve.marking u.1 ∧
      l ≫ q z j.castSucc = (L z).hom.left ≫ (G.obj z).fiber.of.obj.curve.marking (e (.inl u))) →
    (∀ ⦃z w⦄ (f : z ⟶ w) (j : Fin (n+1)), ∃ m : X z j.castSucc ⟶ X w j.castSucc,
      p z j ≫ markedMapCurveMap (A.map f) = m ≫ p w j ∧
      q z j.castSucc ≫ markedMapCurveMap (G.map f) = m ≫ q w j.castSucc) →
    let b := fun z => (I z).inv ≫ q z (Fin.last (n+1))
    (∀ z, b z ≫ (G.obj z).fiber.of.obj.curve.toBase =
      (B.obj z).fiber.of.obj.curve.toBase ≫ (R z).hom.left) →
    (∀ z, b z ≫ (G.obj z).fiber.of.obj.map ≫ pullback.fst Y.structureMap (G.obj z).base.hom =
      (B.obj z).fiber.of.obj.map ≫ pullback.fst Y.structureMap (B.obj z).base.hom) →
    (∀ z (u : {u // u ≠ i₂}), (B.obj z).fiber.of.obj.curve.marking u.1 ≫ b z =
      (R z).hom.left ≫ (G.obj z).fiber.of.obj.curve.marking (e (.inr u))) →
    (∀ ⦃z w⦄ (f : z ⟶ w), b z ≫ markedMapCurveMap (G.map f) =
      markedMapCurveMap (B.map f) ≫ b w) →
    ∃ cut : OneNodeCutGluing Y i₁ i₂ e x y g,
      (∀ z, ∃ a : (A.obj z).fiber.of.obj.curve.total ⟶ (G.obj z).fiber.of.obj.curve.total,
        HEq (cut.glue z).left a ∧ ∀ i, p z i ≫ a = q z i.castSucc) ∧
      (∀ z, HEq (cut.glue z).right (b z)) := by
  intro A B G X s t p q hp hq up uq L R I hL hR hs ht hb hm hl hc b rb rm rl rc
  choose a ha po using fun z => bigJFixed_star_step (X z) (s z) (t z) (p z) (q z)
    (hp z) (hq z) (up z) (uq z)
  have ext (z) {Z : Scheme.{0}} (u v : (A.obj z).fiber.of.obj.curve.total ⟶ Z)
      (h : ∀ j, p z j ≫ u = p z j ≫ v) : u = v := by
    have d := up z Z (fun j => p z j ≫ v) (fun i => by erw [← Category.assoc, hp, Category.assoc])
    exact d.unique h (fun _ => rfl)
  refine ⟨⟨fun z => ⟨L z,R z,a z,b z,?_,?_,rb z,?_,rm z,?_,rl z⟩,hL,hR,?_,fun f => rc f⟩,
    fun z => ⟨a z, HEq.rfl, ha z⟩, fun _ => HEq.rfl⟩
  · refine (po z).of_iso (Iso.refl _) (Iso.refl _) (I z) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).trans ((hs z).trans (Category.id_comp _).symm)
    · exact (ht z).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans ((I z).hom_inv_id_assoc _).symm
  · apply ext z
    intro j
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ha z j)).trans (hb z j))
  · apply ext z
    intro j
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ha z j)).trans (hm z j))
  · intro u
    obtain ⟨j,l,hp',hq'⟩ := hl z u
    exact (congrArg (· ≫ a z) hp'.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (l ≫ ·) (ha z j)).trans hq'))
  · intro z w f
    apply ext z
    intro j
    obtain ⟨m,h₁,h₂⟩ := hc f j
    erw [← Category.assoc, ha, h₂, ← Category.assoc (p z j), h₁, Category.assoc, ha]

end HodgeAtoms

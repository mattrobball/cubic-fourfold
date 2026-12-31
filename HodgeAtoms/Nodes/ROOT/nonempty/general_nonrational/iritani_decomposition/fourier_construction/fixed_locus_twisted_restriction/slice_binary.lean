module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_gluing
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.total.api
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.forget_curve.api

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
local notation "S" => Spec (CommRingCat.of ℂ)
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "real(" X "," Y "," n "," β "," p ")" =>
  StackOver.ofSliceMap (X).property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (X).property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p

/-- The family of a slice projection is the original total functor with
the degree condition forgotten. -/
theorem bigJFixed_sliceFamily (X : FppfSliceStack S) (Y : SmoothProjectiveComplexVariety)
    (n : ℕ) (β : H₂(Y)) :
    let P := degreeStableMapProperty Y n β
    let _hP := degreeStableMapProperty_isClosed Y n β
    ∀ p : X.val ⟶ P.fullsubcategory,
    let g : StackOver.Hom (OnBase X) M(Y,n,β) := real(X,Y,n,β,p)
    fam(g,Y,n,β) = (sliceExtensionTotalComparison X.val ⋙ Pseudofunctor.CoGrothendieck.map p) ⋙
      Pseudofunctor.CoGrothendieck.map P.ι := by
  intro P hP p g
  exact congrArg (fun F => F ⋙ Pseudofunctor.CoGrothendieck.map P.ι)
    (StackOver.ofSliceMap_total_eq X.property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      X.property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) p)

/-- A natural binary splitting on the total category of a slice stack
gives one-node gluing for the actual realized stack morphisms. -/
theorem bigJFixed_sliceBinary (Q : FppfSliceStack S) (Y : SmoothProjectiveComplexVariety)
    {β₁ β₂ β : H₂(Y)} {n₁ n₂ k n : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k) :
    let P₁ := degreeStableMapProperty Y n₁ β₁
    let P₂ := degreeStableMapProperty Y n₂ β₂
    let P := degreeStableMapProperty Y k β
    let _h₁ := degreeStableMapProperty_isClosed Y n₁ β₁
    let _h₂ := degreeStableMapProperty_isClosed Y n₂ β₂
    let _h := degreeStableMapProperty_isClosed Y k β
    ∀ (x : Q.val ⟶ P₁.fullsubcategory) (y : Q.val ⟶ P₂.fullsubcategory)
      (g : Q.val ⟶ P.fullsubcategory),
    let A := Pseudofunctor.CoGrothendieck.map x
    let B := Pseudofunctor.CoGrothendieck.map y
    let G := Pseudofunctor.CoGrothendieck.map g
    ∀ (X : Q.val.CoGrothendieck → Fin (n+2) → Scheme.{0})
      (s : ∀ z, Fin (n+1) → ((G.obj z).base.left ⟶ X z 0))
      (t : ∀ z (i : Fin (n+1)), (G.obj z).base.left ⟶ X z i.succ)
      (p : ∀ z (i : Fin (n+1)), X z i.castSucc ⟶ (A.obj z).fiber.obj.of.obj.curve.total)
      (q : ∀ z i, X z i ⟶ (G.obj z).fiber.obj.of.obj.curve.total)
      (_hp : ∀ z (i : Fin n), s z i.castSucc ≫ p z 0 = t z i.castSucc ≫ p z i.succ)
      (_hq : ∀ z i, s z i ≫ q z 0 = t z i ≫ q z i.succ)
      (_up : ∀ z (Z : Scheme.{0}) (f : ∀ i : Fin (n+1), X z i.castSucc ⟶ Z),
        (∀ i : Fin n, s z i.castSucc ≫ f 0 = t z i.castSucc ≫ f i.succ) →
          ∃! b : (A.obj z).fiber.obj.of.obj.curve.total ⟶ Z, ∀ i, p z i ≫ b = f i)
      (_uq : ∀ z (Z : Scheme.{0}) (f : ∀ i, X z i ⟶ Z),
        (∀ i, s z i ≫ f 0 = t z i ≫ f i.succ) →
          ∃! b : (G.obj z).fiber.obj.of.obj.curve.total ⟶ Z, ∀ i, q z i ≫ b = f i)
      (I : ∀ z, X z (Fin.last (n+1)) ≅ (B.obj z).fiber.obj.of.obj.curve.total),
    (∀ z, s z (Fin.last n) ≫ p z 0 = (A.obj z).fiber.obj.of.obj.curve.marking i₁) →
    (∀ z, t z (Fin.last n) ≫ (I z).hom = (B.obj z).fiber.obj.of.obj.curve.marking i₂) →
    (∀ z (j : Fin (n+1)), q z j.castSucc ≫ (G.obj z).fiber.obj.of.obj.curve.toBase =
      p z j ≫ (A.obj z).fiber.obj.of.obj.curve.toBase) →
    (∀ z (j : Fin (n+1)), q z j.castSucc ≫ (G.obj z).fiber.obj.of.obj.map ≫
      pullback.fst Y.structureMap (G.obj z).base.hom =
      p z j ≫ (A.obj z).fiber.obj.of.obj.map ≫ pullback.fst Y.structureMap (A.obj z).base.hom) →
    (∀ z (u : {u // u ≠ i₁}), ∃ (j : Fin (n+1)) (l : (A.obj z).base.left ⟶ X z j.castSucc),
      l ≫ p z j = (A.obj z).fiber.obj.of.obj.curve.marking u.1 ∧
      l ≫ q z j.castSucc = (G.obj z).fiber.obj.of.obj.curve.marking (e (.inl u))) →
    (∀ ⦃z w⦄ (f : z ⟶ w) (j : Fin (n+1)), ∃ m : X z j.castSucc ⟶ X w j.castSucc,
      p z j ≫ markedMapTotalCurveMap P₁ (A.map f) = m ≫ p w j ∧
      q z j.castSucc ≫ markedMapTotalCurveMap P (G.map f) = m ≫ q w j.castSucc) →
    let b := fun z => (I z).inv ≫ q z (Fin.last (n+1))
    (∀ z, b z ≫ (G.obj z).fiber.obj.of.obj.curve.toBase =
      (B.obj z).fiber.obj.of.obj.curve.toBase) →
    (∀ z, b z ≫ (G.obj z).fiber.obj.of.obj.map ≫ pullback.fst Y.structureMap (G.obj z).base.hom =
      (B.obj z).fiber.obj.of.obj.map ≫ pullback.fst Y.structureMap (B.obj z).base.hom) →
    (∀ z (u : {u // u ≠ i₂}), (B.obj z).fiber.obj.of.obj.curve.marking u.1 ≫ b z =
      (G.obj z).fiber.obj.of.obj.curve.marking (e (.inr u))) →
    (∀ ⦃z w⦄ (f : z ⟶ w), b z ≫ markedMapTotalCurveMap P (G.map f) =
      markedMapTotalCurveMap P₂ (B.map f) ≫ b w) →
    Nonempty (OneNodeCutGluing Y (β₁ := β₁) (β₂ := β₂) (β := β) (Q := OnBase Q) i₁ i₂ e
      real(Q,Y,n₁,β₁,x) real(Q,Y,n₂,β₂,y) real(Q,Y,k,β,g)) := by
  intro P₁ P₂ P h₁ h₂ h x y g A B G X s t p q hp hq up uq I hs ht hb hm hl hc b rb rm rl rc
  have step := bigJFixed_binary_step Y (β₁ := β₁) (β₂ := β₂) (β := β) (Q := OnBase Q)
    (n := n) i₁ i₂ e real(Q,Y,n₁,β₁,x) real(Q,Y,n₂,β₂,y) real(Q,Y,k,β,g)
  rw [bigJFixed_sliceFamily Q Y n₁ β₁ x, bigJFixed_sliceFamily Q Y n₂ β₂ y,
    bigJFixed_sliceFamily Q Y k β g] at step
  let D := sliceExtensionTotalComparison Q.val
  refine step (fun z => X (D.obj z)) (fun z => s (D.obj z)) (fun z => t (D.obj z))
    (fun z => p (D.obj z)) (fun z => q (D.obj z)) (fun z => hp (D.obj z))
    (fun z => hq (D.obj z)) (fun z => up (D.obj z)) (fun z => uq (D.obj z))
    (fun _ => Iso.refl _) (fun _ => Iso.refl _) (fun z => I (D.obj z))
    (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩) ?_ ?_ ?_ (fun z => hm (D.obj z)) ?_ ?_
    ?_ (fun z => rm (D.obj z)) ?_ ?_
  · exact fun z => (hs (D.obj z)).trans (Category.id_comp _).symm
  · exact fun z => (ht (D.obj z)).trans (Category.id_comp _).symm
  · exact fun z j => (hb (D.obj z) j).trans (congrArg (p (D.obj z) j ≫ ·) (Category.comp_id _).symm)
  · intro z u
    obtain ⟨j,l,hp',hq'⟩ := hl (D.obj z) u
    exact ⟨j,l,hp',hq'.trans (Category.id_comp _).symm⟩
  · intro z w f j
    obtain ⟨m,mp,mq⟩ := hc (D.map f) j
    exact ⟨m,(congrArg (p (D.obj z) j ≫ ·) (bigJFixed_curveForget P₁ (A.map (D.map f)))).trans mp,
      (congrArg (q (D.obj z) j.castSucc ≫ ·) (bigJFixed_curveForget P (G.map (D.map f)))).trans mq⟩
  · exact fun z => (rb (D.obj z)).trans (Category.comp_id _).symm
  · exact fun z u => (rl (D.obj z) u).trans (Category.id_comp _).symm
  · intro z w f
    exact (congrArg (b (D.obj z) ≫ ·) (bigJFixed_curveForget P (G.map (D.map f)))).trans
      ((rc (D.map f)).trans (congrArg (· ≫ b (D.obj w))
        (bigJFixed_curveForget P₂ (B.map (D.map f))).symm))

end HodgeAtoms

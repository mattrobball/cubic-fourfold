module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.EssentialImage
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.group_extension
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.actionLoop_isomPointwise
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.torusFixedStage_loopModel

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

open Stack.StacksBridge

/-- For an object of a slice stack with split torus action, after fixing a reparametrization, there is a smooth affine commutative group with geometrically connected fibres over its base and a pair of maps from this group to the stack over the same base map. The pointwise isomorphisms admit a natural product over group multiplication. A fixed lift on any monic base change yields a multiplicative section compatible at the unit, and a global multiplicative section gives a fixed lift. -/
theorem torusFixedStage_isomDictionary
    {S : Scheme.{u}} [IsLocallyNoetherian S] {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) {U : Scheme.{u}} (b : U ⟶ S)
    (x : X.val.obj ⟨op (Over.mk b)⟩) :
    let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
    ∃ (H : Grp (Over U)) (_ : IsCommMonObj H.X)
      (_ : IsAffineHom H.X.hom) (_ : Smooth H.X.hom) (_ : GeometricallyConnected H.X.hom)
      (p t : StackInGroupoids.Hom (Stack.schemeStack H.X.left) X₀.X),
      Pseudofunctor.StrongTrans.vcomp p X₀.toBase =
        Pseudofunctor.StrongTrans.vcomp t X₀.toBase ∧
      let I := isomPointwise p t
      let q := isomPointwiseToBase p t
      ∃ (e : U ⟶ H.X.left) (he : e ≫ H.X.hom = 𝟙 _)
        (eps : yoneda.obj U ⟶ I), eps ≫ q = yoneda.map e ∧
    let L (D : Over U) (a : D ⟶ H.X) :=
      {m : yoneda.obj D.left ⟶ I // m ≫ q = yoneda.map a.left}
    ∃ multiply : ∀ D a b, L D a → L D b → L D (a * b),
      (∀ {D E : Over U} (f : E ⟶ D) (a b : D ⟶ H.X)
        (x : L D a) (y : L D b) (x' : L E (f ≫ a)) (y' : L E (f ≫ b)),
        yoneda.map f.left ≫ x.val = x'.val → yoneda.map f.left ≫ y.val = y'.val →
        yoneda.map f.left ≫ (multiply D a b x y).val = (multiply E _ _ x' y').val) ∧
      (∀ {V : Scheme.{u}} (j : V ⟶ U) [Mono j],
        let r := pullback.fst H.X.hom j
        let u : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
        (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (j ≫ b))).essImage
          ((X.val.map u.op.toLoc).toFunctor.obj x) →
        ∃ s : yoneda.obj (pullback H.X.hom j) ⟶ I, s ≫ q = yoneda.map r ∧
          yoneda.map j ≫ eps =
            yoneda.map (pullback.lift (j ≫ e) (𝟙 V) (by simp [he])) ≫ s ∧
      (∀ (D : Over U) (v : D.left ⟶ V), v ≫ j = D.hom →
        ∀ (a b : D ⟶ H.X) (x : L D a) (y : L D b)
          (u w z : D.left ⟶ pullback H.X.hom j),
          u ≫ r = a.left → w ≫ r = b.left → z ≫ r = (a * b).left →
          x.val = yoneda.map u ≫ s → y.val = yoneda.map w ≫ s →
          (multiply D a b x y).val = yoneda.map z ≫ s)) ∧
      ∀ n : yoneda.obj H.X.left ⟶ I, n ≫ q = 𝟙 _ →
        (∀ (D : Over U) (a b : D ⟶ H.X) (x : L D a) (y : L D b),
          x.val = yoneda.map a.left ≫ n → y.val = yoneda.map b.left ≫ n →
          (multiply D a b x y).val = yoneda.map (a * b).left ≫ n) →
        (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk b)).essImage x := by
  classical
  intro X₀
  obtain ⟨H, hc, ha, hs, hg, Z, label, hbase, hvert, hnat, hone, hmul, forward, back⟩ :=
    torusFixedStage_loopModel hT X A i b x
  obtain ⟨p, t, hpt, φ, hφ⟩ := actionLoop_isomPointwise X A b H Z label hbase hvert hnat
  let q := isomPointwiseToBase p t
  let L (D : Over U) (a : D ⟶ H.X) :=
    {m : yoneda.obj D.left ⟶ isomPointwise p t // m ≫ q = yoneda.map a.left}
  let e : Over.mk (𝟙 U) ⟶ H.X := 1
  let eps := φ _ e ⟨𝟙 _, (hone _).symm⟩
  let multiply (D : Over U) (a b : D ⟶ H.X) (x : L D a) (y : L D b) : L D (a*b) :=
    φ D (a*b) ⟨((φ D a).symm x).val ≫ ((φ D b).symm y).val, by
      exact (congrArg₂ (fun f g => f ≫ g) ((φ D a).symm x).property
        ((φ D b).symm y).property).trans (hmul D a b).symm⟩
  refine ⟨H, hc, ha, hs, hg, p, t, hpt, e.left, Over.w e, eps.val, eps.property,
    multiply, ?_, ?_, ?_⟩
  · intro D E f a b x y x' y' hx hy
    have h (a : D ⟶ H.X) (x : L D a) (x' : L E (f ≫ a))
        (he : yoneda.map f.left ≫ x.val = x'.val) :=
      (hφ f a ((φ _ _).symm x) ((φ _ _).symm x')).mp (by simpa only [Equiv.apply_symm_apply])
    have hx' := h a x x' hx
    have hy' := h b y y' hy
    have pull (c : D ⟶ H.X) (d : E ⟶ H.X) (hd : f ≫ c = d)
        (z : L D c) (w : L E d)
        (he : ((φ D c).symm z).val ≫ Z.map f.op = Z.map f.op ≫ ((φ E d).symm w).val) :
        yoneda.map f.left ≫ z.val = w.val := by
      subst d
      simpa only [Equiv.apply_symm_apply] using (hφ f c _ _).mpr he
    apply pull _ _ (MonObj.comp_mul f a b)
    simp only [multiply, Equiv.symm_apply_apply]
    rw [Category.assoc, hy', ← Category.assoc, hx', Category.assoc]
  · intro V j _ r u hx
    obtain ⟨m, h1, hm, hn⟩ := forward j hx
    let D := Over.mk (r ≫ H.X.hom)
    let a : D ⟶ H.X := Over.homMk r
    let v := pullback.snd H.X.hom j
    have hv : v ≫ j = D.hom := pullback.condition.symm
    let s := φ D a (m D v hv a)
    refine ⟨s.val, s.property, ?_, ?_⟩
    all_goals
      have restrict (E : Over U) (w : E.left ⟶ V) (hw : w ≫ j = E.hom)
          (c : E ⟶ H.X) (t : E.left ⟶ pullback H.X.hom j) (ht : t ≫ r = c.left) :
          yoneda.map t ≫ s.val = (φ E c (m E w hw c)).val := by
        let f : E ⟶ D := Over.homMk t (by
          change t ≫ r ≫ H.X.hom = E.hom
          rw [← Category.assoc, ht, Over.w])
        have ha : f ≫ a = c := Over.OverMorphism.ext ht
        have hw' : f.left ≫ v = w := by rw [← cancel_mono j, Category.assoc, hv, Over.w, hw]
        change yoneda.map f.left ≫ s.val = _
        clear_value f
        subst c
        subst w
        exact (hφ f a _ _).mpr (hn f v hv a)
    · let E := Over.mk j
      let l : E ⟶ Over.mk (𝟙 U) := Over.homMk j (Category.comp_id _)
      have eq : l ≫ e = (1 : E ⟶ H.X) := MonObj.comp_one l
      have key := (hφ l e ⟨𝟙 _, (hone _).symm⟩
        (m E (𝟙 V) (Category.id_comp _) (l ≫ e))).mpr (by
          dsimp only
          rw [eq, h1, Category.id_comp, Category.comp_id])
      refine key.trans (restrict E (𝟙 V) (Category.id_comp _) (l ≫ e) _ ?_).symm
      exact pullback.lift_fst _ _ _
    · intro E w hw c d l₁ l₂ u₁ u₂ l₃ h₁ h₂ h₃ e₁ e₂
      have eq₁ : l₁ = φ E c (m E w hw c) := Subtype.ext (e₁.trans (restrict E w hw c _ h₁))
      have eq₂ : l₂ = φ E d (m E w hw d) := Subtype.ext (e₂.trans (restrict E w hw d _ h₂))
      subst l₁ l₂
      rw [restrict E w hw (c*d) _ h₃]
      apply congrArg Subtype.val
      unfold multiply
      apply congrArg (φ E _)
      apply Subtype.ext
      simp only [Equiv.symm_apply_apply, hm E w hw]
  · intro n hn hm
    let l (D : Over U) (a : D ⟶ H.X) : L D a :=
      ⟨yoneda.map a.left ≫ n, by rw [Category.assoc, hn, Category.comp_id]⟩
    refine back (fun D a => (φ D a).symm (l D a)) ?_ ?_
    · intro D a b
      have eq : multiply D a b (l D a) (l D b) = l D (a*b) :=
        Subtype.ext (hm D a b _ _ rfl rfl)
      rw [← eq]
      simp only [multiply, Equiv.symm_apply_apply]
    · intro D E f a
      apply (hφ f a _ _).mp
      simp only [Equiv.apply_symm_apply, l, ← Category.assoc, ← yoneda.map_comp]
      rfl

end HodgeAtoms

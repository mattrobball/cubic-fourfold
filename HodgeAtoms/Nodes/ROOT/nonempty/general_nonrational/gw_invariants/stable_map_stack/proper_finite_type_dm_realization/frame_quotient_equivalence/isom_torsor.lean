module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.isom_scheme
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack

/-- The scheme of isomorphisms from pullbacks of `u` to pullbacks of `ξ` is an object of
`[P/G](S)`: translating by `G` makes it an fppf torsor over `S` with an equivariant map to `P`. -/
@[blueprint "HodgeAtoms.Stack.isomTorsor_exists"]
theorem isomTorsor_exists {S0 : Scheme.{u}} {G P : Over S0} [GrpObj G] [ModObj G P]
    [Smooth G.hom]
    (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    [F.IsPrestack (Scheme.fppfTopology.over S0)]
    (u : F.obj ⟨op P⟩)
    (θ : ∀ (T : Over S0) (p q : T ⟶ P) (g : T ⟶ G), g • q = p →
      ((F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u))
    (hθnat : ∀ (T T' : Over S0) (a : T' ⟶ T) (p q : T ⟶ P) (g : T ⟶ G) (h : g • q = p)
      (h' : (a ≫ g) • (a ≫ q) = a ≫ p),
      pullHom (θ T p q g h) a (a ≫ p) (a ≫ q) = θ T' (a ≫ p) (a ≫ q) (a ≫ g) h')
    (hθmul : ∀ (T : Over S0) (p q r : T ⟶ P) (g g' : T ⟶ G) (h : g • q = p) (h' : g' • r = q)
      (h'' : (g * g') • r = p), θ T p q g h ≫ θ T q r g' h' = θ T p r (g * g') h'')
    (hθ : ∀ (T : Over S0) (p q : T ⟶ P)
      (φ : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u),
      ∃! g : T ⟶ G, ∃ h : g • q = p, θ T p q g h = φ)
    (S : Over S0) (ξ : F.obj ⟨op S⟩)
    (hloc : ∀ x : S.left, ∃ U : S.left.Opens, x ∈ U ∧ ∃ p : Over.mk (U.ι ≫ S.hom) ⟶ P,
      Nonempty ((F.map p.op.toLoc).toFunctor.obj u ≅
        (F.map (Over.homMk U.ι : Over.mk (U.ι ≫ S.hom) ⟶ S).op.toLoc).toFunctor.obj ξ)) :
    ∃ (x : QuotientStackObj G P S)
      (α : (F.map x.eps.op.toLoc).toFunctor.obj u ⟶ (F.map x.π.op.toLoc).toFunctor.obj ξ),
      (∀ (T : Over S0) (t : T ⟶ S) (p : T ⟶ P)
          (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ),
          ∃! l : T ⟶ x.E, ∃ (h1 : l ≫ x.π = t) (h2 : l ≫ x.eps = p), pullHom α l p t h2 h1 = β) ∧
        ∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ x.E) (p : T ⟶ P) (t : T ⟶ S)
          (h : (g • l) ≫ x.eps = p) (h' : g • (l ≫ x.eps) = p)
          (h1 : (g • l) ≫ x.π = t) (h2 : l ≫ x.π = t),
          pullHom α (g • l) p t h h1 = θ T p (l ≫ x.eps) g h' ≫ pullHom α l (l ≫ x.eps) t rfl h2 := by
  obtain ⟨E, π, e, α, huniv, hflat, hsurj, hlfp⟩ :=
    isomScheme_exists F hG u θ hθnat hθ S ξ hloc
  have hθnat' : ∀ (T T' : Over S0) (a : T' ⟶ T) (p q : T ⟶ P) (g : T ⟶ G) (h : g • q = p)
      (p' q' : T' ⟶ P) (hp : a ≫ p = p') (hq : a ≫ q = q') (h' : (a ≫ g) • q' = p'),
      pullHom (θ T p q g h) a p' q' hp hq = θ T' p' q' (a ≫ g) h' := by
    intro T T' a p q g h p' q' hp hq h'
    subst hp hq
    exact hθnat _ _ _ _ _ _ _ _
  have hθone : ∀ (T : Over S0) (q : T ⟶ P) (h : (1 : T ⟶ G) • q = q), θ T q q 1 h = 𝟙 _ := by
    intro T q h
    have : IsGroupoid (F.obj ⟨op T⟩) := hG (op T)
    have h1 : ((1 : T ⟶ G) * 1) • q = q := by rw [mul_one, h]
    have h2 := hθmul T q q q 1 1 h h h1
    have key : ∀ (g : T ⟶ G) (_ : g = 1) (k : g • q = q), θ T q q g k = θ T q q 1 h := by
      intro g hg k
      subst hg
      rfl
    rw [key _ (mul_one _) h1] at h2
    exact (cancel_epi (θ T q q 1 h)).1 (h2.trans (Category.comp_id _).symm)
  -- the action on points
  let IsAct (T : Over S0) (g : T ⟶ G) (l m : T ⟶ E) : Prop :=
    m ≫ π = l ≫ π ∧ m ≫ e = g • (l ≫ e) ∧
      ∀ (p : T ⟶ P) (t : T ⟶ S) (h : m ≫ e = p) (h' : g • (l ≫ e) = p) (h1 : m ≫ π = t)
        (h2 : l ≫ π = t),
        pullHom α m p t h h1 = θ T p (l ≫ e) g h' ≫ pullHom α l (l ≫ e) t rfl h2
  have act_ex : ∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ E), ∃ m, IsAct T g l m := by
    intro T g l
    obtain ⟨m, ⟨h1, h2, h3⟩, -⟩ := huniv T (l ≫ π) (g • (l ≫ e))
      (θ T (g • (l ≫ e)) (l ≫ e) g rfl ≫ pullHom α l (l ≫ e) (l ≫ π) rfl rfl)
    refine ⟨m, h1, h2, fun p t h h' h4 h5 => ?_⟩
    subst h' h5
    exact h3
  have act_unique : ∀ (T : Over S0) (g : T ⟶ G) (l m m' : T ⟶ E),
      IsAct T g l m → IsAct T g l m' → m = m' := by
    intro T g l m m' hm hm'
    exact (huniv T (l ≫ π) (g • (l ≫ e))
      (θ T (g • (l ≫ e)) (l ≫ e) g rfl ≫ pullHom α l (l ≫ e) (l ≫ π) rfl rfl)).unique
      ⟨hm.1, hm.2.1, hm.2.2 _ _ _ _ _ _⟩ ⟨hm'.1, hm'.2.1, hm'.2.2 _ _ _ _ _ _⟩
  have act_nat : ∀ (T T' : Over S0) (a : T' ⟶ T) (g : T ⟶ G) (l m : T ⟶ E),
      IsAct T g l m → IsAct T' (a ≫ g) (a ≫ l) (a ≫ m) := by
    intro T T' a g l m hm
    have he : (a ≫ m) ≫ e = (a ≫ g) • ((a ≫ l) ≫ e) := by
      rw [Category.assoc, hm.2.1, ModObj.comp_smul, Category.assoc]
    refine ⟨by rw [Category.assoc, hm.1, Category.assoc], he, fun p t h h' h1 h2 => ?_⟩
    have key := hm.2.2 (m ≫ e) (l ≫ π) rfl hm.2.1.symm hm.1 rfl
    have hp : a ≫ (m ≫ e) = p := by rw [← Category.assoc, h]
    have ht : a ≫ (l ≫ π) = t := by rw [← Category.assoc, h2]
    have hq : a ≫ (l ≫ e) = (a ≫ l) ≫ e := (Category.assoc _ _ _).symm
    have key' := congrArg (fun z => pullHom z a p t hp ht) key
    rw [Pseudofunctor.pullHom_comp _ _ a p ((a ≫ l) ≫ e) t hp hq ht,
      pullHom_pullHom _ _ _ _ _ p t _ _ hp ht,
      pullHom_pullHom _ _ _ _ _ ((a ≫ l) ≫ e) t _ _ hq ht,
      hθnat' T T' a _ _ g _ p _ hp hq h'] at key'
    exact key'
  choose act hact using act_ex
  have act_comp : ∀ (T T' : Over S0) (a : T' ⟶ T) (g : T ⟶ G) (l : T ⟶ E),
      a ≫ act T g l = act T' (a ≫ g) (a ≫ l) := fun T T' a g l =>
    act_unique _ _ _ _ _ (act_nat _ _ a _ _ _ (hact T g l)) (hact _ _ _)
  have act_one : ∀ (T : Over S0) (l : T ⟶ E), act T 1 l = l := by
    intro T l
    refine act_unique _ _ _ _ _ (hact T 1 l) ⟨rfl, (one_smul _ _).symm, fun p t h h' h1 h2 => ?_⟩
    subst h
    rw [hθone, Category.id_comp]
  have act_mul : ∀ (T : Over S0) (g g' : T ⟶ G) (l : T ⟶ E),
      act T (g * g') l = act T g (act T g' l) := by
    intro T g g' l
    have h1' := hact T g' l
    have h2' := hact T g (act T g' l)
    refine act_unique _ _ _ _ _ (hact T (g * g') l)
      ⟨h2'.1.trans h1'.1, ?_, fun p t h h' h1 h2 => ?_⟩
    · rw [h2'.2.1, h1'.2.1, mul_smul]
    · have hm1 : act T g' l ≫ π = t := h1'.1.trans h2
      have hq : g • (act T g' l ≫ e) = p := by rw [h1'.2.1, ← mul_smul, h']
      rw [h2'.2.2 p t h hq h1 hm1, h1'.2.2 _ t rfl h1'.2.1.symm hm1 h2, ← Category.assoc,
        hθmul T p (act T g' l ≫ e) (l ≫ e) g g' hq h1'.2.1.symm h']
  -- the module object
  let actObj : ModObj G E :=
    { smul := act (G ⊗ E) (fst G E) (snd G E)
      one_smul := by
        change η[G] ▷ E ≫ act (G ⊗ E) (fst G E) (snd G E) = (λ_ E).hom
        rw [act_comp]
        have h1 : η[G] ▷ E ≫ fst G E = (1 : 𝟙_ (Over S0) ⊗ E ⟶ G) := by
          rw [whiskerRight_fst, Hom.one_def, toUnit_unique (fst _ _) (toUnit _)]
        rw [h1, act_one, whiskerRight_snd, leftUnitor_hom]
      mul_smul := by
        change μ[G] ▷ E ≫ act (G ⊗ E) (fst G E) (snd G E) =
          (α_ G G E).hom ≫ G ◁ act (G ⊗ E) (fst G E) (snd G E) ≫
            act (G ⊗ E) (fst G E) (snd G E)
        rw [act_comp, act_comp, act_comp]
        have h1 : μ[G] ▷ E ≫ fst G E =
            (fst (G ⊗ G) E ≫ fst G G) * (fst (G ⊗ G) E ≫ snd G G) := by
          rw [whiskerRight_fst, Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
        have h2 : μ[G] ▷ E ≫ snd G E = snd (G ⊗ G) E := whiskerRight_snd _ _
        have h3 : (α_ G G E).hom ≫ G ◁ act (G ⊗ E) (fst G E) (snd G E) ≫ fst G E =
            fst (G ⊗ G) E ≫ fst G G := by
          rw [whiskerLeft_fst, associator_hom_fst]
        have h4 : (α_ G G E).hom ≫ G ◁ act (G ⊗ E) (fst G E) (snd G E) ≫ snd G E =
            act ((G ⊗ G) ⊗ E) (fst (G ⊗ G) E ≫ snd G G) (snd (G ⊗ G) E) := by
          rw [whiskerLeft_snd, ← Category.assoc, act_comp]
          rw [Category.assoc, associator_hom_snd_fst, Category.assoc, associator_hom_snd_snd]
        rw [h1, h2, act_mul]
        rw [h3, h4] }
  have hsmul : ∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ E),
      letI := actObj
      g • l = act T g l := by
    intro T g l
    let := actObj
    change lift g l ≫ act (G ⊗ E) (fst G E) (snd G E) = act T g l
    rw [act_comp, lift_fst, lift_snd]
  have hover : γ[G, E] ≫ π = snd G E ≫ π := (hact _ (fst G E) (snd G E)).1
  have hfree : ∀ (T : Over S0) (l1 l2 : T ⟶ E), l1 ≫ π = l2 ≫ π →
      ∃! g : T ⟶ G, act T g l2 = l1 := by
    intro T l1 l2 h
    have : IsGroupoid (F.obj ⟨op T⟩) := hG (op T)
    let β1 := pullHom α l1 (l1 ≫ e) (l2 ≫ π) rfl h
    let β2 := pullHom α l2 (l2 ≫ e) (l2 ≫ π) rfl rfl
    obtain ⟨g, ⟨hg, hθg⟩, huni⟩ := hθ T (l1 ≫ e) (l2 ≫ e) (β1 ≫ inv β2)
    refine ⟨g, ?_, fun g' hg' => huni g' ?_⟩
    · have hm := hact T g l2
      have he : act T g l2 ≫ e = l1 ≫ e := hm.2.1.trans hg
      refine (huniv T (l2 ≫ π) (l1 ≫ e) β1).unique ⟨hm.1, he, ?_⟩ ⟨h, rfl, rfl⟩
      rw [hm.2.2 _ _ he hg hm.1 rfl, hθg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · have hm := hact T g' l2
      subst hg'
      have hg'' : g' • (l2 ≫ e) = act T g' l2 ≫ e := hm.2.1.symm
      refine ⟨hg'', ?_⟩
      have h3 : β1 = θ T _ (l2 ≫ e) g' hg'' ≫ β2 := hm.2.2 _ _ rfl hg'' h rfl
      rw [h3, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hiso : IsIso (fppfTorsorMap π hover) := by
    let κ : G ⊗ E ⟶ pullback π π := pullback.lift γ[G, E] (snd G E) hover
    have hκ : IsIso κ := by
      rw [isIso_iff_yoneda_map_bijective]
      intro T
      have happ : ∀ (g : T ⟶ G) (l : T ⟶ E),
          (lift g l ≫ κ) ≫ pullback.fst π π = act T g l ∧
            (lift g l ≫ κ) ≫ pullback.snd π π = l := by
        intro g l
        refine ⟨?_, ?_⟩
        · rw [Category.assoc, pullback.lift_fst]
          exact hsmul T g l
        · rw [Category.assoc, pullback.lift_snd, lift_snd]
      have hsplit : ∀ z : T ⟶ G ⊗ E, z = lift (z ≫ fst G E) (z ≫ snd G E) := fun z => by
        rw [← comp_lift, lift_fst_snd, Category.comp_id]
      refine ⟨fun z z' hz => ?_, fun w => ?_⟩
      · change z ≫ κ = z' ≫ κ at hz
        rw [hsplit z, hsplit z'] at hz ⊢
        generalize z ≫ fst G E = g at hz ⊢
        generalize z ≫ snd G E = l at hz ⊢
        generalize z' ≫ fst G E = g' at hz ⊢
        generalize z' ≫ snd G E = l' at hz ⊢
        have h2 : l = l' := by
          rw [← (happ g l).2, ← (happ g' l').2, hz]
        have h1 : act T g l = act T g' l' := by
          rw [← (happ g l).1, ← (happ g' l').1, hz]
        subst h2
        have h3 := (hfree T (act T g l) l (hact T g l).1).unique rfl h1.symm
        rw [h3]
      · have hw : (w ≫ pullback.fst π π) ≫ π = (w ≫ pullback.snd π π) ≫ π := by
          rw [Category.assoc, Category.assoc, pullback.condition]
        obtain ⟨g, hg, -⟩ := hfree T _ _ hw
        refine ⟨lift g (w ≫ pullback.snd π π), ?_⟩
        apply pullback.hom_ext
        · exact (happ _ _).1.trans hg
        · exact (happ _ _).2
    have e1 : fppfTorsorMap π hover =
        κ.left ≫ (PreservesPullback.iso (Over.forget S0) π π).hom := by
      apply pullback.hom_ext
      · rw [Category.assoc]
        refine (pullback.lift_fst _ _ _).trans ?_
        exact (congrArg CommaMorphism.left (pullback.lift_fst γ[G, E] (snd G E) hover)).symm.trans
          (congrArg (κ.left ≫ ·) (PreservesPullback.iso_hom_fst (Over.forget S0) π π)).symm
      · rw [Category.assoc]
        refine (pullback.lift_snd _ _ _).trans ?_
        exact (congrArg CommaMorphism.left (pullback.lift_snd γ[G, E] (snd G E) hover)).symm.trans
          (congrArg (κ.left ≫ ·) (PreservesPullback.iso_hom_snd (Over.forget S0) π π)).symm
    rw [e1]
    have : IsIso κ.left := inferInstanceAs (IsIso ((Over.forget S0).map κ))
    infer_instance
  have hequiv : letI := actObj
      IsModHom G e := by
    let := actObj
    refine { smul_hom := ?_ }
    change act (G ⊗ E) (fst G E) (snd G E) ≫ e = (G ◁ e) ≫ γ[G, P]
    rw [(hact _ (fst G E) (snd G E)).2.1]
    change lift (fst G E) (snd G E ≫ e) ≫ γ[G, P] = (G ◁ e) ≫ γ[G, P]
    congr 1
  let x : QuotientStackObj G P S :=
    { E := E
      π := π
      act := actObj
      isTorsor :=
        letI := actObj
        { actOver := hover
          isFlat := hflat
          isSurjective := hsurj
          locallyOfFinitePresentation := hlfp
          isTorsorIso := hiso }
      eps := e
      isEquivariant := hequiv }
  refine ⟨x, α, huniv, fun T g l p t h h' h1 h2 => ?_⟩
  let := actObj
  have key : ∀ (m : T ⟶ E) (_ : m = act T g l) (k : m ≫ e = p) (k1 : m ≫ π = t),
      pullHom α m p t k k1 = θ T p (l ≫ e) g h' ≫ pullHom α l (l ≫ e) t rfl h2 := by
    intro m hm k k1
    subst hm
    exact (hact T g l).2.2 p t k h' k1 h2
  exact key _ (hsmul T g l) h h1

end HodgeAtoms.Stack

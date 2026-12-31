module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import HodgeAtoms.Nodes.«def».stack_layer.two_cell_total
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.isom_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.arrow_groupoid
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# The groupoid of isomorphisms between the points of a chart and their translates
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

theorem stackArrow_id {N V : Scheme.{u}} (a : V ⟶ N) (h : 𝟙 V ≫ a = a) :
    stackArrow (𝟙 V) a a h = 𝟙 _ := by
  refine CoGrothendieck.Hom.ext _ _ ?_ (schemeStack_hom_subsingleton _ _ _)
  rw [stackArrow_base]
  rfl

theorem stackArrow_comp {N U V W : Scheme.{u}} (f : U ⟶ V) (g : V ⟶ W) (a : U ⟶ N) (b : V ⟶ N)
    (c : W ⟶ N) (hf : f ≫ b = a) (hg : g ≫ c = b) (h : (f ≫ g) ≫ c = a) :
    stackArrow (f ≫ g) a c h = stackArrow f a b hf ≫ stackArrow g b c hg := by
  refine CoGrothendieck.Hom.ext _ _ ?_ (schemeStack_hom_subsingleton _ _ _)
  change (stackArrow (f ≫ g) a c h).base =
    (stackArrow f a b hf).base ≫ (stackArrow g b c hg).base
  rw [stackArrow_base, stackArrow_base, stackArrow_base]

/-- A fibre arrow of a slice extension has, on total categories, a vertical base. -/
theorem sliceExtensionFibreArrow_vertical {S : Scheme.{u}}
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {Q : Scheme.{u}}
    {x y : (sliceExtension Z).obj ⟨op Q⟩} (w : x ⟶ y) :
    (Over.forget S).IsHomLift (𝟙 Q) ((sliceExtensionTotalComparison Z).map
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension Z) Q).map w)).base := by
  refine (congrArg (fun k => (Over.forget S).IsHomLift (𝟙 Q) k.base)
    (sliceExtensionTotalComparison_map_vertical Z w)).mpr ?_
  have := w.2
  exact totalProj_vertical_base w.1 w.2

private theorem eqToHom_map_over {C E : Type*} [Category* C] [Category* E] {W : C}
    (Ξ : Over W ⥤ E) {T T' : C} (c : T ⟶ W) (x y : T' ⟶ W) (f : T' ⟶ T) (h : x = y)
    (hx : f ≫ c = x) (hy : f ≫ c = y) :
    eqToHom (congrArg (fun z => Ξ.obj (Over.mk z)) h) ≫
        Ξ.map (Over.homMk f hy : Over.mk y ⟶ Over.mk c) =
      Ξ.map (Over.homMk f hx : Over.mk x ⟶ Over.mk c) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- A scheme which represents the isomorphisms between the points of a chart and their translates
has a unit, a composition and a section over the fixed points. -/
theorem exists_groupoid_of_translation {S : Scheme.{u}} (G : Grp (Over S))
    {Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {𝒜 : Type*} [Category* 𝒜]
    (J : Z.CoGrothendieck ⥤ 𝒜) [J.Faithful]
    (hZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩))
    (Lab : ∀ {T : Over S} (_ : T ⟶ G.X) {x y : Z.CoGrothendieck}, (J.obj x ⟶ J.obj y) → Prop)
    (Lab_comp : ∀ {T : Over S} {g h : T ⟶ G.X} {x y z : Z.CoGrothendieck}
      {φ : J.obj x ⟶ J.obj y} {ψ : J.obj y ⟶ J.obj z}, Lab g φ → Lab h ψ → Lab (g * h) (φ ≫ ψ))
    (Lab_inv : ∀ {T : Over S} {g : T ⟶ G.X} {x y : Z.CoGrothendieck}
      {φ : J.obj x ⟶ J.obj y} {ψ : J.obj y ⟶ J.obj x}, φ ≫ ψ = 𝟙 _ → ψ ≫ φ = 𝟙 _ → Lab g φ →
      Lab g⁻¹ ψ)
    (Lab_map_comp : ∀ {T : Over S} {g : T ⟶ G.X} {x y z : Z.CoGrothendieck}
      {ψ : J.obj y ⟶ J.obj z}, Lab g ψ → ∀ f : x ⟶ y,
      (Over.forget S).IsHomLift (𝟙 T.left) f.base → Lab g (J.map f ≫ ψ))
    (Lab_exists : ∀ {T : Over S} {x y : Z.CoGrothendieck} {φ : J.obj x ⟶ J.obj y},
      Lab (1 : T ⟶ G.X) φ → ∃ f : x ⟶ y, (Over.forget S).IsHomLift (𝟙 T.left) f.base ∧ J.map f = φ)
    (Lab_cancel : ∀ {T : Over S} {g : T ⟶ G.X} {x y z : Z.CoGrothendieck}
      {φ ψ : J.obj x ⟶ J.obj y} [IsIso φ], Lab g φ → Lab g ψ → ∀ k : y ⟶ z,
      φ ≫ J.map k = ψ ≫ J.map k → φ = ψ)
    {U W V : Over S} (incl : U ⟶ W) (m : V ⟶ G.X ⊗ W) (n : V ⟶ W)
    (a : (schemeStack W.left).toSchPseudofunctor ⟶
      sliceExtension Z)
    (b : (schemeStack (G.X ⊗ W).left).toSchPseudofunctor ⟶
      sliceExtension Z)
    (s : (schemeStack ((G.X ⊗ W) ⊗ W).left).toSchPseudofunctor ⟶
      (schemeStack W.left).toSchPseudofunctor)
    (hs : s = ofPresheafHom (yoneda.map (snd (G.X ⊗ W) W).left))
    (t : (schemeStack ((G.X ⊗ W) ⊗ W).left).toSchPseudofunctor ⟶
      (schemeStack (G.X ⊗ W).left).toSchPseudofunctor)
    (ht : t = ofPresheafHom (yoneda.map (fst (G.X ⊗ W) W).left))
    (E : yoneda.obj V.left ≅ isomPointwise (Pseudofunctor.StrongTrans.vcomp s a)
      (Pseudofunctor.StrongTrans.vcomp t b))
    (hE : E.hom ≫ isomPointwiseToBase _ _ = yoneda.map (lift m n).left)
    (w : (schemeStack (G.X ⊗ W).left).toSchPseudofunctor ⟶
      (schemeStack W.left).toSchPseudofunctor)
    (hw : w = ofPresheafHom (yoneda.map (snd G.X W).left))
    (θ : totalAfter J b ≅
      totalAfter J
        (Pseudofunctor.StrongTrans.vcomp w a))
    (θ_label : ∀ (T : Over S) (q : T ⟶ G.X ⊗ W),
      Lab (q ≫ fst _ _)
        (x := (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map b).obj ⟨T.left, mapObj q.left⟩))
        (y := (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp w a)).obj ⟨T.left, mapObj q.left⟩))
        (θ.hom.app ⟨T.left, mapObj q.left⟩))
    (σ : ∀ {T : Over S} (_ : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W}, x ≫ incl = c →
      ((totalAfter J a).obj
          ⟨T.left, mapObj c.left⟩ ⟶
        (totalAfter J a).obj
          ⟨T.left, mapObj c.left⟩))
    (σ_iso : ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W} (h : x ≫ incl = c),
      IsIso (σ g x h))
    (σ_label : ∀ {T : Over S} (g : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W} (h : x ≫ incl = c),
      Lab g (x := (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩))
        (y := (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩)) (σ g x h))
    (σ_one : ∀ {T : Over S} (x : T ⟶ U) {c : T ⟶ W} (h : x ≫ incl = c), σ 1 x h = 𝟙 _)
    (σ_mul : ∀ {T : Over S} (g g' : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W} (h : x ≫ incl = c),
      σ g x h ≫ σ g' x h = σ (g * g') x h)
    (σ_nat : ∀ {T T' : Over S} (f : T' ⟶ T) (g : T ⟶ G.X) (x : T ⟶ U) {c : T ⟶ W}
      (h : x ≫ incl = c) {g' : T' ⟶ G.X} {x' : T' ⟶ U} (_ : f ≫ g = g') (_ : f ≫ x = x')
      {c' : T' ⟶ W} (h' : x' ≫ incl = c') (hf : f.left ≫ c.left = c'.left),
      σ g' x' h' ≫ (totalAfter J a).map
            (stackArrow f.left c'.left c.left hf) =
        (totalAfter J a).map
            (stackArrow f.left c'.left c.left hf) ≫ σ g x h) :
    ∃ (s₀ : G.X ⊗ U ⟶ V) (u : W ⟶ V)
      (comp : ∀ (T : Over S) (v v' : T ⟶ V), v ≫ n = v' ≫ m ≫ snd _ _ → (T ⟶ V)),
      s₀ ≫ m = G.X ◁ incl ∧ s₀ ≫ n = snd _ _ ≫ incl ∧
      u ≫ m = (λ_ W).inv ≫ η[G.X] ▷ W ∧ u ≫ n = 𝟙 _ ∧
      incl ≫ u = ((λ_ U).inv ≫ η[G.X] ▷ U) ≫ s₀ ∧
      (∀ T v v' h, comp T v v' h ≫ m =
        lift ((v' ≫ m ≫ fst _ _) * (v ≫ m ≫ fst _ _)) (v ≫ m ≫ snd _ _)) ∧
      (∀ T v v' h, comp T v v' h ≫ n = v' ≫ n) ∧
      (∀ (T T' : Over S) (f : T' ⟶ T) (v v' : T ⟶ V) (h h'),
        f ≫ comp T v v' h = comp T' (f ≫ v) (f ≫ v') h') ∧
      ∀ (T : Over S) (g g' : T ⟶ G.X) (x : T ⟶ U) (h),
        comp T (lift g x ≫ s₀) (lift g' x ≫ s₀) h = lift (g' * g) x ≫ s₀ := by
  let Ξ : Over W ⥤ 𝒜 :=
    { obj := fun z => (totalAfter J a).obj ⟨z.left.left, mapObj z.hom.left⟩
      map := fun {x y} f => (totalAfter J a).map
            (stackArrow f.left.left x.hom.left y.hom.left
              (congrArg CommaMorphism.left (Over.w f)))
      map_id := fun x => by
        refine Eq.trans (congrArg _ ?_) (CategoryTheory.Functor.map_id _ _)
        exact stackArrow_id _ _
      map_comp := fun {x y z} f g => by
        refine Eq.trans (congrArg _ ?_) (CategoryTheory.Functor.map_comp _ _ _)
        exact stackArrow_comp _ _ _ _ _ _ _ _ }
  -- the schemes of isomorphisms
  obtain ⟨ρ, hnat, hinj, hsurj⟩ := exists_isomArrows (snd (G.X ⊗ W) W).left
    (fst (G.X ⊗ W) W).left s hs t ht a b (lift m n).left E hE
  have hn : ∀ {T : Over S} (v : T ⟶ V) (p : T ⟶ W), v ≫ n = p →
      v.left ≫ (lift m n).left ≫ (snd (G.X ⊗ W) W).left = p.left := by
    intro T v p h
    rw [← Over.comp_left, ← Over.comp_left, lift_snd, h]
  have hm : ∀ {T : Over S} (v : T ⟶ V) (q : T ⟶ G.X ⊗ W), v ≫ m = q →
      v.left ≫ (lift m n).left ≫ (fst (G.X ⊗ W) W).left = q.left := by
    intro T v q h
    rw [← Over.comp_left, ← Over.comp_left, lift_fst, h]
  -- the translation arrows
  have hτ : ∀ {T : Over S} (q : T ⟶ G.X ⊗ W) (c : T ⟶ W), q ≫ snd _ _ = c →
      (totalAfter J
          (Pseudofunctor.StrongTrans.vcomp w a)).obj ⟨T.left, mapObj q.left⟩ =
        Ξ.obj (Over.mk c) := by
    intro T q c h
    subst h
    exact congrArg (fun z => J.obj ((sliceExtensionTotalComparison _).obj z))
      (coGrothendieck_obj_vcomp_sch (snd G.X W).left w hw a q.left)
  have τ_label : ∀ {T : Over S} (q : T ⟶ G.X ⊗ W) (c : T ⟶ W) (h : q ≫ snd _ _ = c),
      Lab (T := T) (q ≫ fst _ _)
        (x := (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map b).obj ⟨T.left, mapObj q.left⟩))
        (y := (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩))
        (θ.hom.app ⟨T.left, mapObj q.left⟩ ≫ eqToHom (hτ q c h)) := by
    intro T q c h
    subst h
    have key : ∀ (z : Z.CoGrothendieck)
        (hz : (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp w a)).obj
            ⟨T.left, mapObj q.left⟩) = z)
        (e : J.obj ((sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp w a)).obj
            ⟨T.left, mapObj q.left⟩)) = J.obj z),
        Lab (T := T) (q ≫ fst _ _) (θ.hom.app ⟨T.left, mapObj q.left⟩ ≫ eqToHom e) := by
      intro z hz e
      subst hz
      rw [eqToHom_refl, Category.comp_id]
      exact θ_label T q
    exact key _ (congrArg (sliceExtensionTotalComparison _).obj
      (coGrothendieck_obj_vcomp_sch (snd G.X W).left w hw a q.left)) _
  have τ_nat : ∀ {T T' : Over S} (f : T' ⟶ T) (q : T ⟶ G.X ⊗ W) (q' : T' ⟶ G.X ⊗ W)
      (_ : f ≫ q = q') (c : T ⟶ W) (c' : T' ⟶ W) (h : q ≫ snd _ _ = c) (h' : q' ≫ snd _ _ = c')
      (hq : f.left ≫ q.left = q'.left) (hf : f ≫ c = c'),
      (totalAfter J b).map
            (stackArrow f.left q'.left q.left hq) ≫
          (θ.hom.app ⟨T.left, mapObj q.left⟩ ≫ eqToHom (hτ q c h)) =
        (θ.hom.app ⟨T'.left, mapObj q'.left⟩ ≫ eqToHom (hτ q' c' h')) ≫
          Ξ.map (Over.homMk f hf : Over.mk c' ⟶ Over.mk c) := by
    intro T T' f q q' hfq c c' h h' hq hf
    subst h h' hfq
    have θn := θ.hom.naturality (stackArrow f.left (f ≫ q).left q.left hq)
    have e : (totalAfter J
          (Pseudofunctor.StrongTrans.vcomp w a)).map (stackArrow f.left (f ≫ q).left q.left hq) =
        eqToHom (hτ (f ≫ q) _ rfl) ≫
          Ξ.map (Over.homMk f hf : Over.mk ((f ≫ q) ≫ snd _ _) ⟶ Over.mk (q ≫ snd _ _)) ≫
            eqToHom (hτ q _ rfl).symm := by
      refine (congrArg (fun k => J.map
            ((sliceExtensionTotalComparison _).map k))
        (map_sch_vcomp_stackArrow (snd G.X W).left w hw a f.left (f ≫ q).left q.left hq)).trans ?_
      simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
      rfl
    rw [← Category.assoc, θn, e]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- the arrows of a point of the scheme of isomorphisms
  let r : ∀ {T : Over S} (v : T ⟶ V) (p : T ⟶ W) (q : T ⟶ G.X ⊗ W) (c : T ⟶ W), v ≫ n = p →
      v ≫ m = q → q ≫ snd _ _ = c → (Ξ.obj (Over.mk p) ⟶ Ξ.obj (Over.mk c)) :=
    fun {T} v p q c hp hq hc =>
      J.map
          ((sliceExtensionTotalComparison _).map
            ((CoGrothendieck.ι (sliceExtension _) T.left).map
              (ρ v.left p.left q.left (hn v p hp) (hm v q hq)).hom)) ≫
        (θ.hom.app ⟨T.left, mapObj q.left⟩ ≫ eqToHom (hτ q c hc))
  have r_nat : ∀ {T T' : Over S} (f : T' ⟶ T) (v : T ⟶ V) (v' : T' ⟶ V) (_ : f ≫ v = v')
      (p : T ⟶ W) (q : T ⟶ G.X ⊗ W) (c : T ⟶ W) (hp : v ≫ n = p) (hq : v ≫ m = q)
      (hc : q ≫ snd _ _ = c) (p' : T' ⟶ W) (q' : T' ⟶ G.X ⊗ W) (c' : T' ⟶ W) (hp' : v' ≫ n = p')
      (hq' : v' ≫ m = q') (hc' : q' ≫ snd _ _ = c') (_ : f ≫ q = q') (hfp : f ≫ p = p')
      (hfc : f ≫ c = c'),
      r v' p' q' c' hp' hq' hc' ≫ Ξ.map (Over.homMk f hfc : Over.mk c' ⟶ Over.mk c) =
        Ξ.map (Over.homMk f hfp : Over.mk p' ⟶ Over.mk p) ≫ r v p q c hp hq hc := by
    intro T T' f v v' hv p q c hp hq hc p' q' c' hp' hq' hc' hfq hfp hfc
    have h₁ : f.left ≫ p.left = p'.left := by rw [← Over.comp_left, hfp]
    have h₂ : f.left ≫ q.left = q'.left := by rw [← Over.comp_left, hfq]
    have hv' : f.left ≫ v.left = v'.left := by rw [← Over.comp_left, hv]
    have k := hnat f.left v.left v'.left hv' p.left q.left (hn v p hp) (hm v q hq) p'.left q'.left
      (hn v' p' hp') (hm v' q' hq') h₁ h₂
    have k' := congrArg (fun z => J.map
        ((sliceExtensionTotalComparison _).map z)) k
    simp only [CategoryTheory.Functor.map_comp] at k'
    refine (Category.assoc _ _ _).trans ((congrArg (fun z => _ ≫ z)
      (τ_nat f q q' hfq c c' hc hc' h₂ hfc).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) k').trans ?_)
    exact Category.assoc _ _ _
  have r_label : ∀ {T : Over S} (v : T ⟶ V) (p : T ⟶ W) (q : T ⟶ G.X ⊗ W) (c : T ⟶ W)
      (hp : v ≫ n = p) (hq : v ≫ m = q) (hc : q ≫ snd _ _ = c),
      IsIso (r v p q c hp hq hc) ∧
        Lab (T := T) (q ≫ fst _ _)
          (x := (sliceExtensionTotalComparison _).obj
            ((CoGrothendieck.map a).obj ⟨T.left, mapObj p.left⟩))
          (y := (sliceExtensionTotalComparison _).obj
            ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩))
          (r v p q c hp hq hc) := by
    intro T v p q c hp hq hc
    refine ⟨?_, Lab_map_comp (τ_label q c hc) _ (sliceExtensionFibreArrow_vertical _)⟩
    exact IsIso.comp_isIso
  -- labels
  have L_one : ∀ {T : Over S} (c : T ⟶ W),
      Lab (T := T) (1)
        (x := (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩))
        (y := (sliceExtensionTotalComparison _).obj
          ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩)) (𝟙 _) := by
    intro T c
    have h := τ_label (lift 1 c) c (lift_snd _ _)
    have h' := Lab_comp (Lab_inv (IsIso.hom_inv_id _) (IsIso.inv_hom_id _) h) h
    rw [inv_mul_cancel, IsIso.inv_hom_id] at h'
    exact h'
  refine exists_groupoid_maps_of_arrows G incl m n Ξ
    (fun {T c d} g φ => IsIso φ ∧ Lab (T := T) (g)
      (x := (sliceExtensionTotalComparison _).obj
        ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩))
      (y := (sliceExtensionTotalComparison _).obj
        ((CoGrothendieck.map a).obj ⟨T.left, mapObj d.left⟩)) φ)
    (fun c => ⟨inferInstance, L_one c⟩)
    (fun h h' => ?_) (fun {T T'} f {c d e} h {g φ ψ} hφ hψ hk => ?_)
    (fun {T} v {c d} hc hd => r v c (v ≫ m) d hc rfl ((Category.assoc _ _ _).trans hd))
    (fun {T} v {c d} hc hd => ?_) (fun {T T'} f v {c d} hc hd {c' d'} hc' hd' hv hv' => ?_)
    (fun {T} v v' {c d} hc hd hc' hd' hg hr => ?_) (fun {T} g c d φ hφ => ?_)
    σ (fun g x c h => ⟨σ_iso g x h, σ_label g x h⟩) σ_one σ_mul
    (fun f g x c h g' x' hg hx c' h' hf => σ_nat f g x h hg hx h' (by rw [← Over.comp_left, hf]))
  · have := h.1
    have := h'.1
    exact ⟨IsIso.comp_isIso, Lab_comp h.2 h'.2⟩
  · have := hφ.1
    exact Lab_cancel hφ.2 hψ.2 _ hk
  · have h := r_label v c (v ≫ m) d hc rfl ((Category.assoc _ _ _).trans hd)
    exact ⟨h.1, Category.assoc v m (fst _ _) ▸ h.2⟩
  · exact r_nat f v (f ≫ v) rfl c (v ≫ m) d hc rfl ((Category.assoc _ _ _).trans hd) c'
      ((f ≫ v) ≫ m) d' hv rfl ((Category.assoc _ _ _).trans hv') (Category.assoc _ _ _).symm hc' hd'
  · have hvm : v ≫ m = v' ≫ m := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc]
        exact hg
      · rw [Category.assoc, Category.assoc, hd, hd']
    have key : ∀ (q : T ⟶ G.X ⊗ W) (hq : v' ≫ m = q) (hq₂ : q ≫ snd _ _ = d),
        r v' c (v' ≫ m) d hc' rfl ((Category.assoc _ _ _).trans hd') = r v' c q d hc' hq hq₂ := by
      intro q hq hq₂
      subst hq
      rfl
    have h := hr.trans (key (v ≫ m) hvm.symm ((Category.assoc _ _ _).trans hd))
    have h₁ := (cancel_mono _).mp h
    have h₂ := J.map_injective h₁
    have h₃ := ((sliceExtensionTotalComparison_map_vertical _ _).symm.trans h₂).trans
      (sliceExtensionTotalComparison_map_vertical _ _)
    have h₄ := hinj v.left v'.left c.left (v ≫ m).left (hn v c hc) (hm v _ rfl)
      (hn v' c hc') (hm v' _ hvm.symm) (by
        rw [← Over.comp_left, ← Over.comp_left, comp_lift, comp_lift, hvm, hc, hc'])
      (Iso.ext (Subtype.ext h₃))
    exact Over.OverMorphism.ext h₄
  · have := hφ.1
    have hτl := τ_label (lift g d) d (lift_snd _ _)
    rw [lift_fst] at hτl
    have hinv := Lab_inv (IsIso.hom_inv_id _) (IsIso.inv_hom_id _) hτl
    have h₁ := Lab_comp hφ.2 hinv
    rw [mul_inv_cancel] at h₁
    obtain ⟨f, hf, hf'⟩ := Lab_exists h₁
    let u : ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩).fiber ⟶
        ((CoGrothendieck.map b).obj ⟨T.left, mapObj (lift g d).left⟩).fiber :=
      ⟨f, totalProj_vertical_of_base f hf⟩
    have : IsGroupoid ((sliceExtension Z).obj
        ⟨op ((CoGrothendieck.map a).obj ⟨T.left, mapObj c.left⟩).base⟩) :=
      sliceExtension_isGroupoid hZ _
    have hu : IsIso u := IsGroupoid.all_isIso u
    have hz₁ : (lift (lift g d) c).left ≫ (snd (G.X ⊗ W) W).left = c.left := by
      rw [← Over.comp_left, lift_snd]
    have hz₂ : (lift (lift g d) c).left ≫ (fst (G.X ⊗ W) W).left = (lift g d).left := by
      rw [← Over.comp_left, lift_fst]
    obtain ⟨y, hp, hp', hy, hρ⟩ := hsurj (lift (lift g d) c).left c.left (lift g d).left hz₁ hz₂
      (@asIso _ _ _ _ u hu)
    have hyV : y ≫ V.hom = T.hom := by
      rw [← Over.w (lift m n), ← Category.assoc, hy, Over.w]
    obtain ⟨v, rfl⟩ : ∃ v : T ⟶ V, v.left = y := ⟨Over.homMk y hyV, rfl⟩
    have hv : v ≫ lift m n = lift (lift g d) c := Over.OverMorphism.ext hy
    have hvm : v ≫ m = lift g d := by
      rw [← lift_fst m n, ← Category.assoc, hv, lift_fst]
    have hvn : v ≫ n = c := by
      rw [← lift_snd m n, ← Category.assoc, hv, lift_snd]
    have hvd : v ≫ m ≫ snd _ _ = d := by rw [← Category.assoc, hvm, lift_snd]
    refine ⟨v, hvn, hvd, by rw [← Category.assoc, hvm, lift_fst], ?_⟩
    have key : ∀ (q : T ⟶ G.X ⊗ W) (hq : v ≫ m = q) (hq₂ : q ≫ snd _ _ = d),
        r v c (v ≫ m) d hvn rfl ((Category.assoc _ _ _).trans hvd) = r v c q d hvn hq hq₂ := by
      intro q hq hq₂
      subst hq
      rfl
    refine (key (lift g d) hvm (lift_snd _ _)).trans ?_
    have e : (sliceExtensionTotalComparison _).map
        ((CoGrothendieck.ι (sliceExtension _) T.left).map
          (ρ v.left c.left (lift g d).left (hn v c hvn) (hm v _ hvm)).hom) = f := by
      rw [show ρ v.left c.left (lift g d).left (hn v c hvn) (hm v _ hvm) = @asIso _ _ _ _ u hu
        from hρ]
      exact sliceExtensionTotalComparison_map_vertical _ u
    change J.map _ ≫ _ = φ
    rw [e, hf', Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms

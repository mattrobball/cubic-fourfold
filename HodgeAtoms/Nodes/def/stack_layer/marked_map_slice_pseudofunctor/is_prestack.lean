module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

/-!
# The pseudofunctor of genus-zero marked maps is a prestack

For marked maps `M`, `N` over `U` in `Sch/S`, the presheaf of isomorphisms between their base
changes is identified, through the maps of total spaces followed by the projections, with the
subpresheaf of pairs of maps `M ×_U T ⟶ N`, `N ×_U T ⟶ M` satisfying finitely many equations.
Pairs of maps out of `M ×_U T` form an fppf sheaf because representable presheaves are fppf sheaves
and `T ↦ M ×_U T` is continuous; the equations are fppf-local for the same reason.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

namespace MarkedMapPrestack

/-! ### Sheaf-theoretic preliminaries -/

section Sheaf

universe w

variable {C : Type*} [Category* C] {K : GrothendieckTopology C}

/-- The product of two sheaves of types is a sheaf. -/
lemma isSheaf_prod {P₁ P₂ : Cᵒᵖ ⥤ Type w} (h₁ : Presieve.IsSheaf K P₁)
    (h₂ : Presieve.IsSheaf K P₂) : Presieve.IsSheaf K (FunctorToTypes.prod P₁ P₂) := by
  intro T R hR x hx
  let x₁ : Presieve.FamilyOfElements P₁ R.arrows := fun _ g hg => (x g hg).1
  let x₂ : Presieve.FamilyOfElements P₂ R.arrows := fun _ g hg => (x g hg).2
  have hx₁ : x₁.Compatible := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ w =>
    congrArg Prod.fst (hx g₁ g₂ hf₁ hf₂ w)
  have hx₂ : x₂.Compatible := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ w =>
    congrArg Prod.snd (hx g₁ g₂ hf₁ hf₂ w)
  obtain ⟨t₁, ht₁, hu₁⟩ := h₁ R hR x₁ hx₁
  obtain ⟨t₂, ht₂, hu₂⟩ := h₂ R hR x₂ hx₂
  refine ⟨(t₁, t₂), fun _ g hg => Prod.ext (ht₁ g hg) (ht₂ g hg), fun y hy => Prod.ext ?_ ?_⟩
  · exact hu₁ y.1 fun _ g hg => congrArg Prod.fst (hy g hg)
  · exact hu₂ y.2 fun _ g hg => congrArg Prod.snd (hy g hg)

end Sheaf

/-! ### Pairs of maps coming from isomorphisms of base changed marked maps -/

section Pure

variable {n : ℕ} {XM XN U₀ T₀ Y₀ : Scheme.{u}} (pM : XM ⟶ U₀) (pN : XN ⟶ U₀) (t : T₀ ⟶ U₀)
  (mM : Fin n → (U₀ ⟶ XM)) (mN : Fin n → (U₀ ⟶ XN)) (hmM : ∀ i, mM i ≫ pM = 𝟙 _)
  (fM : XM ⟶ Y₀) (fN : XN ⟶ Y₀)

/-- The conditions under which maps `a : XM ×_U T ⟶ XN`, `b : XN ×_U T ⟶ XM` come from an
isomorphism of the base changes to `T` of two marked maps. -/
structure PCond (a : pullback pM t ⟶ XN) (b : pullback pN t ⟶ XM) : Prop where
  wa : a ≫ pN = pullback.snd _ _ ≫ t
  wb : b ≫ pM = pullback.snd _ _ ≫ t
  ab : pullback.lift a (pullback.snd _ _) wa ≫ b = pullback.fst _ _
  ba : pullback.lift b (pullback.snd _ _) wb ≫ a = pullback.fst _ _
  mark : ∀ i, pullback.lift (t ≫ mM i) (𝟙 _) (by simp [hmM]) ≫ a = t ≫ mN i
  map : a ≫ fN = pullback.fst _ _ ≫ fM

variable {pM pN t mM mN hmM fM fN}

lemma pcond_of_iso (c : pullback pM t ⟶ pullback pN t) (c' : pullback pN t ⟶ pullback pM t)
    (hc : c ≫ pullback.snd _ _ = pullback.snd _ _) (hc' : c' ≫ pullback.snd _ _ = pullback.snd _ _)
    (h₁ : c ≫ c' = 𝟙 _) (h₂ : c' ≫ c = 𝟙 _)
    (hmk : ∀ i, pullback.lift (t ≫ mM i) (𝟙 _) (by simp [hmM]) ≫ c ≫ pullback.fst _ _ =
      t ≫ mN i)
    (hmap : c ≫ pullback.fst _ _ ≫ fN = pullback.fst _ _ ≫ fM) :
    PCond pM pN t mM mN hmM fM fN (c ≫ pullback.fst _ _) (c' ≫ pullback.fst _ _) := by
  have hl : ∀ w, pullback.lift (c ≫ pullback.fst _ _) (pullback.snd _ _) w = c := fun w => by
    apply pullback.hom_ext <;> simp [hc]
  have hl' : ∀ w, pullback.lift (c' ≫ pullback.fst _ _) (pullback.snd _ _) w = c' := fun w => by
    apply pullback.hom_ext <;> simp [hc']
  refine ⟨?_, ?_, ?_, ?_, hmk, by rw [Category.assoc]; exact hmap⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hc]
  · rw [Category.assoc, pullback.condition, reassoc_of% hc']
  · rw [hl, reassoc_of% h₁]
  · rw [hl', reassoc_of% h₂]

lemma comp_fst_of_eq_lift {W P A B Z : Scheme.{u}} {f : A ⟶ Z} {g : B ⟶ Z} (s : W ⟶ P)
    (c : P ⟶ pullback f g) (x : W ⟶ A) (y : W ⟶ B) (w : x ≫ f = y ≫ g)
    (h : s ≫ c = pullback.lift x y w) : s ≫ c ≫ pullback.fst f g = x := by
  rw [reassoc_of% h, pullback.lift_fst]

lemma hmap_aux {P Q R XM' XN' Y' : Scheme.{u}} (c : P ⟶ Q) (Gm : Q ⟶ R) (Fm : P ⟶ R)
    (π : R ⟶ Y') (qQ : Q ⟶ XN') (qP : P ⟶ XM') (fN' : XN' ⟶ Y') (fM' : XM' ⟶ Y')
    (h : c ≫ Gm = Fm) (hG : Gm ≫ π = qQ ≫ fN') (hF : Fm ≫ π = qP ≫ fM') :
    c ≫ qQ ≫ fN' = qP ≫ fM' := by
  rw [← hG, reassoc_of% h, hF]

lemma hom_eq_aux {P Q A B Z XM' XN' : Scheme.{u}} {f : A ⟶ Z} {g : B ⟶ Z} (c : P ⟶ Q)
    (Gm : Q ⟶ pullback f g) (Fm : P ⟶ pullback f g) (qQ : Q ⟶ XN') (qP : P ⟶ XM')
    (fN' : XN' ⟶ A) (fM' : XM' ⟶ A) (sQ : Q ⟶ B) (sP : P ⟶ B)
    (hG : Gm ≫ pullback.fst _ _ = qQ ≫ fN') (hF : Fm ≫ pullback.fst _ _ = qP ≫ fM')
    (hG' : Gm ≫ pullback.snd _ _ = sQ) (hF' : Fm ≫ pullback.snd _ _ = sP)
    (hc : c ≫ qQ ≫ fN' = qP ≫ fM') (hc' : c ≫ sQ = sP) : c ≫ Gm = Fm := by
  apply pullback.hom_ext
  · rw [Category.assoc, hG, hc, hF]
  · rw [Category.assoc, hG', hc', hF']

namespace PCond

variable {a : pullback pM t ⟶ XN} {b : pullback pN t ⟶ XM}
  (h : PCond pM pN t mM mN hmM fM fN a b)

/-- The isomorphism `XM ×_U T ≅ XN ×_U T` over `T` given by a pair satisfying the conditions. -/
@[no_expose] def iso : pullback pM t ≅ pullback pN t where
  hom := pullback.lift a (pullback.snd _ _) h.wa
  inv := pullback.lift b (pullback.snd _ _) h.wb
  hom_inv_id := by apply pullback.hom_ext <;> simp [h.ab]
  inv_hom_id := by apply pullback.hom_ext <;> simp [h.ba]

include h in
lemma iso_hom_snd : h.iso.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by simp [iso]

include h in
lemma iso_hom_fst : h.iso.hom ≫ pullback.fst _ _ = a := by simp [iso]

include h in
lemma iso_inv_fst : h.iso.inv ≫ pullback.fst _ _ = b := by simp [iso]

include h in
lemma iso_hom_fst_map : h.iso.hom ≫ pullback.fst _ _ ≫ fN = pullback.fst _ _ ≫ fM := by
  simp [iso, h.map]

include h in
lemma mark_iso (hmN : ∀ i, mN i ≫ pN = 𝟙 _) (i : Fin n) :
    pullback.lift (t ≫ mM i) (𝟙 _) (by simp [hmM]) ≫ h.iso.hom =
      pullback.lift (t ≫ mN i) (𝟙 _) (by simp [hmN]) := by
  apply pullback.hom_ext
  · simp [iso, h.mark i]
  · simp [iso]

end PCond

lemma eq_of_fst_aux {P A B Z : Scheme.{u}} {f : A ⟶ Z} {g : B ⟶ Z} (c c' : P ⟶ pullback f g)
    (s : P ⟶ B) (h₁ : c ≫ pullback.fst _ _ = c' ≫ pullback.fst _ _)
    (hs : c ≫ pullback.snd _ _ = s) (hs' : c' ≫ pullback.snd _ _ = s) : c = c' :=
  pullback.hom_ext h₁ (hs.trans hs'.symm)

end Pure

variable {S : Scheme.{u}} {U : Over S}

/-- For a scheme `X` over `U.left` (via `p`), the scheme `X ×_{U} T` as a functor of `T` over
`U`. This is the library composite: pass to the slice over `U.left`, pull back along `p`,
then forget the structure map to `X`. -/
abbrev basePull {X : Scheme.{u}} (p : X ⟶ U.left) : Over U ⥤ Scheme.{u} :=
  U.iteratedSliceForward ⋙ Over.pullback p ⋙ Over.forget X

/-- `basePull p` is that composite, so the comparison is the identity. -/
@[no_expose] def basePullIso {X : Scheme.{u}} (p : X ⟶ U.left) :
    U.iteratedSliceForward ⋙ Over.pullback p ⋙ Over.forget X ≅ basePull p :=
  Iso.refl _

instance {X : Scheme.{u}} (p : X ⟶ U.left) :
    (basePull p).IsContinuous ((Scheme.fppfTopology.over S).over U) Scheme.fppfTopology := by
  have : (Over.pullback p ⋙ Over.forget X).IsContinuous (Scheme.fppfTopology.over U.left)
      Scheme.fppfTopology :=
    Functor.isContinuous_comp _ _ _ (Scheme.fppfTopology.over X) _
  have : (U.iteratedSliceForward ⋙ Over.pullback p ⋙ Over.forget X).IsContinuous
      ((Scheme.fppfTopology.over S).over U) Scheme.fppfTopology :=
    Functor.isContinuous_comp _ _ _ (Scheme.fppfTopology.over U.left) _
  exact Functor.isContinuous_of_iso (basePullIso p) _ _

/-- The scheme underlying an object of `Over U`, `U` itself over `S`. -/
abbrev baseFun : Over U ⥤ Scheme.{u} := Over.forget U ⋙ Over.forget S

/-- Equality of morphisms out of `Ψ T` is local for the fppf topology when `Ψ` is continuous. -/
lemma eq_of_cover (Ψ : Over U ⥤ Scheme.{u})
    [Ψ.IsContinuous ((Scheme.fppfTopology.over S).over U) Scheme.fppfTopology]
    {T : Over U} (R : Sieve T) (hR : R ∈ ((Scheme.fppfTopology.over S).over U) T)
    {Z : Scheme.{u}} (x y : Ψ.obj T ⟶ Z)
    (h : ∀ ⦃T' : Over U⦄ (g : T' ⟶ T), R g → Ψ.map g ≫ x = Ψ.map g ≫ y) : x = y := by
  have hs := Ψ.op_comp_isSheaf_of_types ((Scheme.fppfTopology.over S).over U) Scheme.fppfTopology
    (Scheme.fppfTopology.yoneda.obj Z)
  exact (hs R hR).isSeparatedFor.ext (fun T' g hg => h g hg)

instance : (baseFun (U := U)).IsContinuous ((Scheme.fppfTopology.over S).over U)
    Scheme.fppfTopology :=
  Functor.isContinuous_comp _ _ _ (Scheme.fppfTopology.over S) _

set_option backward.isDefEq.respectTransparency false in
/-- `basePull p` returns `T₀ ×_{U₀} X`. Marked-map pullbacks use `X ×_{U₀} T₀`. -/
@[no_expose] def basePullToStd {X : Scheme.{u}} (p : X ⟶ U.left) (T : Over U) :
    (basePull p).obj T ≅ pullback p T.hom.left :=
  pullbackSymmetry (U.iteratedSliceForward.obj T).hom p

/-- Base change along `g` in the `pullback p t` orientation. -/
@[no_expose] def basePullStdMap {X : Scheme.{u}} (p : X ⟶ U.left) {T T' : Over U} (g : T' ⟶ T) :
    pullback p T'.hom.left ⟶ pullback p T.hom.left :=
  (basePullToStd p T').inv ≫ (basePull p).map g ≫ (basePullToStd p T).hom

set_option backward.isDefEq.respectTransparency false in
lemma basePull_map_std_fst {X : Scheme.{u}} (p : X ⟶ U.left) {T T' : Over U}
    (g : T' ⟶ T) :
    ((basePull p).map g ≫ (basePullToStd p T).hom) ≫ pullback.fst p T.hom.left =
      ((basePullToStd p T').hom ≫ pullback.map p T'.hom.left p T.hom.left (𝟙 X)
        g.left.left (𝟙 U.left) (by simp) (by simp [← Over.comp_left, Over.w])) ≫
          pullback.fst p T.hom.left := by
  have hT : (basePullToStd p T).hom ≫ pullback.fst p T.hom.left =
      pullback.snd T.hom.left p := pullbackSymmetry_hom_comp_fst _ _
  have hT' : (basePullToStd p T').hom ≫ pullback.fst p T'.hom.left =
      pullback.snd T'.hom.left p := pullbackSymmetry_hom_comp_fst _ _
  have hmap : (basePull p).map g ≫ pullback.snd T.hom.left p =
      pullback.snd T'.hom.left p := by
    have hmap' : (basePull p).map g ≫ pullback.snd (U.iteratedSliceForward.obj T).hom p =
        pullback.snd (U.iteratedSliceForward.obj T').hom p := by
      simp [basePull]
    exact hmap'
  conv_lhs => rw [Category.assoc, hT, hmap, ← hT']
  rw [Category.assoc]
  congr 1
  simp

set_option backward.isDefEq.respectTransparency false in
lemma basePull_map_std_snd {X : Scheme.{u}} (p : X ⟶ U.left) {T T' : Over U}
    (g : T' ⟶ T) :
    ((basePull p).map g ≫ (basePullToStd p T).hom) ≫ pullback.snd p T.hom.left =
      ((basePullToStd p T').hom ≫ pullback.map p T'.hom.left p T.hom.left (𝟙 X)
        g.left.left (𝟙 U.left) (by simp) (by simp [← Over.comp_left, Over.w])) ≫
          pullback.snd p T.hom.left := by
  have hT : (basePullToStd p T).hom ≫ pullback.snd p T.hom.left =
      pullback.fst T.hom.left p := pullbackSymmetry_hom_comp_snd _ _
  have hT' : (basePullToStd p T').hom ≫ pullback.snd p T'.hom.left =
      pullback.fst T'.hom.left p := pullbackSymmetry_hom_comp_snd _ _
  have hmap : (basePull p).map g ≫ pullback.fst T.hom.left p =
      pullback.fst T'.hom.left p ≫ g.left.left := by
    have hmap' : (basePull p).map g ≫ pullback.fst (U.iteratedSliceForward.obj T).hom p =
        pullback.fst (U.iteratedSliceForward.obj T').hom p ≫ g.left.left := by
      simp [basePull]
    exact hmap'
  conv_lhs => rw [Category.assoc, hT, hmap]
  rw [← hT', Category.assoc, Category.assoc]
  congr 1
  simp

set_option backward.isDefEq.respectTransparency false in
lemma basePull_map_std {X : Scheme.{u}} (p : X ⟶ U.left) {T T' : Over U} (g : T' ⟶ T) :
    (basePull p).map g ≫ (basePullToStd p T).hom =
      (basePullToStd p T').hom ≫ pullback.map p T'.hom.left p T.hom.left (𝟙 X) g.left.left
        (𝟙 U.left) (by simp) (by simp [← Over.comp_left, Over.w]) := by
  apply pullback.hom_ext
  · exact basePull_map_std_fst p g
  · exact basePull_map_std_snd p g

lemma basePullStdMap_eq_map {X : Scheme.{u}} (p : X ⟶ U.left) {T T' : Over U} (g : T' ⟶ T) :
    basePullStdMap p g = pullback.map p T'.hom.left p T.hom.left (𝟙 X) g.left.left (𝟙 U.left)
      (by simp) (by simp [← Over.comp_left, Over.w]) := by
  rw [← cancel_epi (basePullToStd p T').hom]
  simp only [basePullStdMap, Iso.hom_inv_id_assoc]
  exact basePull_map_std p g

lemma basePullStdMap_snd {X : Scheme.{u}} (p : X ⟶ U.left) {T T' : Over U} (g : T' ⟶ T) :
    basePullStdMap p g ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g.left.left := by
  simp [basePullStdMap_eq_map]

lemma basePullStdMap_fst {X : Scheme.{u}} (p : X ⟶ U.left) {T T' : Over U} (g : T' ⟶ T) :
    basePullStdMap p g ≫ pullback.fst _ _ = pullback.fst _ _ := by
  simp [basePullStdMap_eq_map]

section Local

variable {n : ℕ} {XM XN Y₀ : Scheme.{u}} {pM : XM ⟶ U.left} {pN : XN ⟶ U.left}
  {mM : Fin n → (U.left ⟶ XM)} {mN : Fin n → (U.left ⟶ XN)} {hmM : ∀ i, mM i ≫ pM = 𝟙 _}
  {fM : XM ⟶ Y₀} {fN : XN ⟶ Y₀}

/-- Equality of morphisms out of `X ×_U T` is local, by continuity of `basePull`. -/
lemma eq_of_cover_std {X : Scheme.{u}} (p : X ⟶ U.left) {T : Over U}
    (R : Sieve T) (hR : R ∈ ((Scheme.fppfTopology.over S).over U) T)
    {Z : Scheme.{u}} (x y : pullback p T.hom.left ⟶ Z)
    (h : ∀ ⦃T' : Over U⦄ (g : T' ⟶ T), R g →
      basePullStdMap p g ≫ x = basePullStdMap p g ≫ y) : x = y := by
  rw [← cancel_epi (basePullToStd p T).hom]
  refine eq_of_cover (basePull p) R hR _ _ fun T' g hg => ?_
  have hnat : (basePull p).map g ≫ (basePullToStd p T).hom =
      (basePullToStd p T').hom ≫ basePullStdMap p g := by
    rw [basePullStdMap, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  simp only [← Category.assoc, hnat]
  simp only [Category.assoc, h g hg]

/-- The conditions on a pair of maps are local for the fppf topology. -/
lemma pcond_local {T : Over U} (R : Sieve T) (hR : R ∈ ((Scheme.fppfTopology.over S).over U) T)
    (a : pullback pM T.hom.left ⟶ XN) (b : pullback pN T.hom.left ⟶ XM)
    (H : ∀ ⦃T' : Over U⦄ (g : T' ⟶ T), R g →
      PCond pM pN T'.hom.left mM mN hmM fM fN (basePullStdMap pM g ≫ a)
        (basePullStdMap pN g ≫ b)) :
    PCond pM pN T.hom.left mM mN hmM fM fN a b := by
  have comp_hom_left : ∀ {T₁ T₂ : Over U} (g : T₂ ⟶ T₁),
      g.left.left ≫ T₁.hom.left = T₂.hom.left := fun g => by
    simp only [← Over.comp_left]
    exact congrArg Over.Hom.left (Over.w g)
  have wa : a ≫ pN = pullback.snd _ _ ≫ T.hom.left := by
    refine eq_of_cover_std pM R hR _ _ fun T' g hg => ?_
    rw [← Category.assoc, (H g hg).wa, reassoc_of% basePullStdMap_snd, comp_hom_left]
  have wb : b ≫ pM = pullback.snd _ _ ≫ T.hom.left := by
    refine eq_of_cover_std pN R hR _ _ fun T' g hg => ?_
    rw [← Category.assoc, (H g hg).wb, reassoc_of% basePullStdMap_snd, comp_hom_left]
  refine ⟨wa, wb, ?_, ?_, ?_, ?_⟩
  · refine eq_of_cover_std pM R hR _ _ fun T' g hg => ?_
    have e : basePullStdMap pM g ≫ pullback.lift a (pullback.snd _ _) wa =
        pullback.lift (basePullStdMap pM g ≫ a) (pullback.snd _ _) (H g hg).wa ≫
          basePullStdMap pN g := by
      apply pullback.hom_ext
      · simp [basePullStdMap_fst]
      · simp [basePullStdMap_snd]
    rw [reassoc_of% e, (H g hg).ab, basePullStdMap_fst]
  · refine eq_of_cover_std pN R hR _ _ fun T' g hg => ?_
    have e : basePullStdMap pN g ≫ pullback.lift b (pullback.snd _ _) wb =
        pullback.lift (basePullStdMap pN g ≫ b) (pullback.snd _ _) (H g hg).wb ≫
          basePullStdMap pM g := by
      apply pullback.hom_ext
      · simp [basePullStdMap_fst]
      · simp [basePullStdMap_snd]
    rw [reassoc_of% e, (H g hg).ba, basePullStdMap_fst]
  · intro i
    refine eq_of_cover baseFun R hR _ _ fun T' g hg => ?_
    change g.left.left ≫ _ = g.left.left ≫ _
    have e : g.left.left ≫ pullback.lift (T.hom.left ≫ mM i) (𝟙 _) (by simp [hmM]) =
        pullback.lift (T'.hom.left ≫ mM i) (𝟙 _) (by simp [hmM]) ≫ basePullStdMap pM g := by
      apply pullback.hom_ext
      · simp [basePullStdMap_fst, reassoc_of% comp_hom_left]
      · simp [basePullStdMap_snd]
    rw [reassoc_of% e, (H g hg).mark i, ← comp_hom_left g, Category.assoc]
  · refine eq_of_cover_std pM R hR _ _ fun T' g hg => ?_
    rw [← Category.assoc, (H g hg).map, reassoc_of% basePullStdMap_fst]

end Local

/-! ### The structure maps of the pseudofunctor on total spaces -/

section Pseudo

variable {Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ}

lemma pullHom_aux {C' C'' A₀ A₁ A₂ : Scheme.{u}} (p : C' ⟶ A₀) (p' : C'' ⟶ A₀) (k₁ : A₁ ⟶ A₀)
    (k₂ : A₂ ⟶ A₁) (c : pullback p k₁ ⟶ pullback p' k₁)
    (hc : c ≫ pullback.snd _ _ = pullback.snd _ _) :
    ((pullbackLeftPullbackSndIso p k₁ k₂).inv ≫
      pullback.map (pullback.snd p k₁) k₂ (pullback.snd p' k₁) k₂ c (𝟙 _) (𝟙 _)
        (by simp [hc]) (by simp) ≫ (pullbackLeftPullbackSndIso p' k₁ k₂).hom) ≫
        pullback.fst p' (k₂ ≫ k₁) =
      pullback.map p (k₂ ≫ k₁) p k₁ (𝟙 _) k₂ (𝟙 _) (by simp) (by simp) ≫ c ≫
        pullback.fst p' k₁ := by
  have e : (pullbackLeftPullbackSndIso p k₁ k₂).hom ≫
      pullback.map p (k₂ ≫ k₁) p k₁ (𝟙 _) k₂ (𝟙 _) (by simp) (by simp) = pullback.fst _ _ := by
    apply pullback.hom_ext <;> simp [pullback.condition]
  rw [← cancel_epi (pullbackLeftPullbackSndIso p k₁ k₂).hom, reassoc_of% e]
  simp

lemma nat_aux {XM XN U₀ T₁ T₂ : Scheme.{u}} (pM : XM ⟶ U₀) (pN : XN ⟶ U₀) (t₁ : T₁ ⟶ U₀)
    (t₂ : T₂ ⟶ U₀) (k : T₂ ⟶ T₁) (hk : k ≫ t₁ = t₂) (ψ : pullback pM t₂ ⟶ pullback pN t₂)
    (φ : pullback pM t₁ ⟶ pullback pN t₁) (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hφ : φ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hfst : ψ ≫ pullback.fst _ _ = pullback.map pM t₂ pM t₁ (𝟙 _) k (𝟙 _) (by simp)
      (by simp [hk]) ≫ φ ≫ pullback.fst _ _) :
    ψ ≫ pullback.map pN t₂ pN t₁ (𝟙 _) k (𝟙 _) (by simp) (by simp [hk]) =
      pullback.map pM t₂ pM t₁ (𝟙 _) k (𝟙 _) (by simp) (by simp [hk]) ≫ φ := by
  apply pullback.hom_ext
  · simp [hfst]
  · simp [reassoc_of% hψ, hφ]

lemma nat_inv_aux {XM XN U₀ T₁ T₂ : Scheme.{u}} (pM : XM ⟶ U₀) (pN : XN ⟶ U₀) (t₁ : T₁ ⟶ U₀)
    (t₂ : T₂ ⟶ U₀) (k : T₂ ⟶ T₁) (hk : k ≫ t₁ = t₂) (ψ : pullback pM t₂ ⟶ pullback pN t₂)
    (ψ' : pullback pN t₂ ⟶ pullback pM t₂)
    (φ : pullback pM t₁ ⟶ pullback pN t₁) (φ' : pullback pN t₁ ⟶ pullback pM t₁)
    (hψ : ψ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hφ : φ ≫ pullback.snd _ _ = pullback.snd _ _)
    (hfst : ψ ≫ pullback.fst _ _ = pullback.map pM t₂ pM t₁ (𝟙 _) k (𝟙 _) (by simp)
      (by simp [hk]) ≫ φ ≫ pullback.fst _ _)
    (hψ₁ : ψ ≫ ψ' = 𝟙 _) (hψ₂ : ψ' ≫ ψ = 𝟙 _) (hφ₁ : φ ≫ φ' = 𝟙 _) :
    ψ' ≫ pullback.fst _ _ = pullback.map pN t₂ pN t₁ (𝟙 _) k (𝟙 _) (by simp)
      (by simp [hk]) ≫ φ' ≫ pullback.fst _ _ := by
  have key := nat_aux pM pN t₁ t₂ k hk ψ φ hψ hφ hfst
  have key' : ψ' ≫ pullback.map pM t₂ pM t₁ (𝟙 _) k (𝟙 _) (by simp) (by simp [hk]) =
      pullback.map pN t₂ pN t₁ (𝟙 _) k (𝟙 _) (by simp) (by simp [hk]) ≫ φ' := by
    have : IsIso ψ := ⟨⟨ψ', hψ₁, hψ₂⟩⟩
    rw [← cancel_epi ψ, reassoc_of% hψ₁, reassoc_of% key, hφ₁]
    exact (Category.comp_id _).symm
  have := key' =≫ pullback.fst _ _
  simp only [Category.assoc, pullback.lift_fst, Category.comp_id] at this
  simpa using this

lemma pullComp_hom_curve {A B C : Over S} (a : B ⟶ A) (b : C ⟶ B)
    (X : MarkedMapObject sY A.hom n) :
    ((markedMapPullComp sY n a b).hom.app X).iso.hom.hom.curve.hom =
      (pullbackLeftPullbackSndIso X.of.obj.curve.toBase a.left b.left).inv := by
  simp only [markedMapPullComp, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
  erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
  simp
  rfl

lemma pullComp_inv_curve {A B C : Over S} (a : B ⟶ A) (b : C ⟶ B)
    (X : MarkedMapObject sY A.hom n) :
    ((markedMapPullComp sY n a b).inv.app X).iso.hom.hom.curve.hom =
      (pullbackLeftPullbackSndIso X.of.obj.curve.toBase a.left b.left).hom := by
  simp only [markedMapPullComp, NatIso.ofComponents_inv_app, Core.isoMk_inv_iso, Iso.symm_hom]
  erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, PrestableMap.isoMk_inv_curve]
  simp
  rfl

lemma pull_map_curve {A B : Over S} (a : B ⟶ A) {X X' : MarkedMapObject sY A.hom n}
    (φ : X ⟶ X') :
    ((markedMapPull sY n a).map φ).iso.hom.hom.curve.hom =
      pullback.map _ _ _ _ φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _) (by simp) (by simp) := by
  simp only [markedMapPull, Functor.core_map_iso_hom, ObjectProperty.lift_map,
    ObjectProperty.homMk_hom, Functor.comp_map, ObjectProperty.ι_map,
    PrestableMap.pullbackFunctor_map]
  dsimp only [PrestableMap.postcompFunctor]
  simp only [PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom]
  rfl

lemma crv_comp {A : Over S} {X X' X'' : MarkedMapObject sY A.hom n} (φ₁ : X ⟶ X')
    (φ₂ : X' ⟶ X'') : (φ₁ ≫ φ₂).iso.hom.hom.curve.hom =
      φ₁.iso.hom.hom.curve.hom ≫ φ₂.iso.hom.hom.curve.hom := rfl

lemma curve_hom_inv {A : Over S} {X X' : MarkedMapObject sY A.hom n} (φ : X ⟶ X') :
    φ.iso.hom.hom.curve.hom ≫ φ.iso.inv.hom.curve.hom = 𝟙 _ := by
  rw [← PointedPrestableFamily.comp_hom, ← PrestableMap.comp_curve,
    ← ObjectProperty.FullSubcategory.comp_hom, φ.iso.hom_inv_id]
  rfl

lemma curve_inv_hom {A : Over S} {X X' : MarkedMapObject sY A.hom n} (φ : X ⟶ X') :
    φ.iso.inv.hom.curve.hom ≫ φ.iso.hom.hom.curve.hom = 𝟙 _ := by
  rw [← PointedPrestableFamily.comp_hom, ← PrestableMap.comp_curve,
    ← ObjectProperty.FullSubcategory.comp_hom, φ.iso.inv_hom_id]
  rfl

lemma pullHom_curve_fst {A B C : Over S} (f : B ⟶ A) (g : C ⟶ B) (gf : C ⟶ A)
    (h : g ≫ f = gf) (X X' : MarkedMapObject sY A.hom n)
    (φ : (markedMapPull sY n f).obj X ⟶ (markedMapPull sY n f).obj X') :
    (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := markedMapSlicePseudofunctor sY n)
      (X₁ := A) (X₂ := A) (M₁ := X) (M₂ := X') (f₁ := f) (f₂ := f) φ g gf gf h h).iso.hom.hom.curve.hom ≫
        pullback.fst X'.of.obj.curve.toBase gf.left =
      pullback.map X.of.obj.curve.toBase gf.left X.of.obj.curve.toBase f.left (𝟙 _) g.left (𝟙 _)
        (by simp) (by simp [← h]) ≫ φ.iso.hom.hom.curve.hom ≫
          pullback.fst X'.of.obj.curve.toBase f.left := by
  subst h
  simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  change ((markedMapPullComp sY n f g).hom.app X ≫ (markedMapPull sY n g).map φ ≫
    (markedMapPullComp sY n f g).inv.app X').iso.hom.hom.curve.hom ≫ _ = _
  rw [crv_comp, crv_comp, pullComp_hom_curve, pullComp_inv_curve, pull_map_curve]
  exact pullHom_aux _ _ _ _ _ φ.iso.hom.hom.curve.hom_comp_toBase

lemma pull_map_fst {A B : Over S} (a : B ⟶ A) (X : MarkedMapObject sY A.hom n) :
    ((markedMapPull sY n a).obj X).of.obj.map ≫ pullback.fst sY B.hom =
      pullback.fst X.of.obj.curve.toBase a.left ≫ X.of.obj.map ≫ pullback.fst sY A.hom := by
  change (pullback.lift (pullback.fst X.of.obj.curve.toBase a.left ≫ X.of.obj.map)
    (pullback.snd X.of.obj.curve.toBase a.left) (by simp [X.of.obj.w, pullback.condition]) ≫
      (pullback.map (pullback.snd sY A.hom) a.left sY B.hom
        (pullback.fst sY A.hom) (𝟙 B.left) A.hom (by simp [pullback.condition]) (by simp) :
        pullback (pullback.snd sY A.hom) a.left ⟶ pullback sY B.hom)) ≫ _ = _
  simp

end Pseudo

/-! ### The presheaf of isomorphisms -/

section Main

variable {Y : Scheme.{u}} {sY : Y ⟶ S} {n : ℕ} (M N : MarkedMapObject sY U.hom n)

/-- The presheaf of pairs of maps `X_M ×_U T ⟶ X_N`, `X_N ×_U T ⟶ X_M`, a sheaf for the fppf
topology. -/
def pairPresheaf : (Over U)ᵒᵖ ⥤ Type u :=
  FunctorToTypes.prod ((basePull M.of.obj.curve.toBase).op ⋙ yoneda.obj N.of.obj.curve.total)
    ((basePull N.of.obj.curve.toBase).op ⋙ yoneda.obj M.of.obj.curve.total)

lemma isSheaf_pairPresheaf :
    Presieve.IsSheaf ((Scheme.fppfTopology.over S).over U) (pairPresheaf M N) :=
  isSheaf_prod
    ((basePull M.of.obj.curve.toBase).op_comp_isSheaf_of_types _ Scheme.fppfTopology
      (Scheme.fppfTopology.yoneda.obj N.of.obj.curve.total))
    ((basePull N.of.obj.curve.toBase).op_comp_isSheaf_of_types _ Scheme.fppfTopology
      (Scheme.fppfTopology.yoneda.obj M.of.obj.curve.total))

lemma presheafHom_map_hom_fst {T₁ T₂ : Over U} (q : T₂ ⟶ T₁)
    (φ : ((markedMapSlicePseudofunctor sY n).presheafHom (S := U) M N).obj (op T₁)) :
    (((markedMapSlicePseudofunctor sY n).presheafHom (S := U) M N).map q.op φ).iso.hom.hom.curve.hom ≫
      pullback.fst _ _ =
      basePullStdMap M.of.obj.curve.toBase q ≫ φ.iso.hom.hom.curve.hom ≫ pullback.fst _ _ := by
  rw [basePullStdMap_eq_map]
  exact pullHom_curve_fst T₁.hom q.left T₂.hom (Over.w q) M N φ

lemma presheafHom_map_inv_fst {T₁ T₂ : Over U} (q : T₂ ⟶ T₁)
    (φ : ((markedMapSlicePseudofunctor sY n).presheafHom (S := U) M N).obj (op T₁)) :
    (((markedMapSlicePseudofunctor sY n).presheafHom (S := U) M N).map q.op φ).iso.inv.hom.curve.hom ≫
      pullback.fst _ _ =
      basePullStdMap N.of.obj.curve.toBase q ≫ φ.iso.inv.hom.curve.hom ≫ pullback.fst _ _ := by
  rw [basePullStdMap_eq_map]
  have hfst := presheafHom_map_hom_fst M N q φ
  rw [basePullStdMap_eq_map] at hfst
  exact nat_inv_aux _ _ _ _ q.left.left (by simp [← Over.comp_left, Over.w]) _ _ _ _
    (((markedMapSlicePseudofunctor sY n).presheafHom (S := U) M N).map q.op
      φ).iso.hom.hom.curve.hom_comp_toBase
    φ.iso.hom.hom.curve.hom_comp_toBase hfst
    (curve_hom_inv _) (curve_inv_hom _) (curve_hom_inv _)

/-- An isomorphism of marked maps over `T` gives the pair of maps of its total spaces followed by
the projections. The factors `X ×_U T` are the library pullbacks, transported along
`basePullToStd` from `basePull`. -/
@[no_expose] def toPair : (markedMapSlicePseudofunctor sY n).presheafHom (S := U) M N ⟶ pairPresheaf M N where
  app T := ↾fun φ =>
    ((basePullToStd M.of.obj.curve.toBase T.unop).hom ≫ φ.iso.hom.hom.curve.hom ≫ pullback.fst _ _,
      (basePullToStd N.of.obj.curve.toBase T.unop).hom ≫ φ.iso.inv.hom.curve.hom ≫ pullback.fst _ _)
  naturality := by
    intro T₁ T₂ p
    ext φ
    dsimp [pairPresheaf]
    apply Prod.ext
    · have h := presheafHom_map_hom_fst M N p.unop φ
      have hnat : (basePullToStd M.of.obj.curve.toBase T₂.unop).hom ≫
          basePullStdMap M.of.obj.curve.toBase p.unop =
          (basePull M.of.obj.curve.toBase).map p.unop ≫
            (basePullToStd M.of.obj.curve.toBase T₁.unop).hom := by
        rw [basePullStdMap, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      simp only [FunctorToTypes.prod_map, Functor.comp_map, Functor.op_map, yoneda_obj_map]
      change (basePullToStd M.of.obj.curve.toBase T₂.unop).hom ≫
          (((markedMapSlicePseudofunctor sY n).presheafHom M N).map p.unop.op φ).iso.hom.hom.curve.hom ≫
            pullback.fst _ _ =
        (basePull M.of.obj.curve.toBase).map p.unop ≫
          (basePullToStd M.of.obj.curve.toBase T₁.unop).hom ≫
            φ.iso.hom.hom.curve.hom ≫ pullback.fst _ _
      set_option backward.isDefEq.respectTransparency false in
        simp only [← Category.assoc, h]
      set_option backward.isDefEq.respectTransparency false in
        simp only [Category.assoc, hnat]
    · have h := presheafHom_map_inv_fst M N p.unop φ
      have hnat : (basePullToStd N.of.obj.curve.toBase T₂.unop).hom ≫
          basePullStdMap N.of.obj.curve.toBase p.unop =
          (basePull N.of.obj.curve.toBase).map p.unop ≫
            (basePullToStd N.of.obj.curve.toBase T₁.unop).hom := by
        rw [basePullStdMap, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      simp only [FunctorToTypes.prod_map, Functor.comp_map, Functor.op_map, yoneda_obj_map]
      change (basePullToStd N.of.obj.curve.toBase T₂.unop).hom ≫
          (((markedMapSlicePseudofunctor sY n).presheafHom M N).map p.unop.op φ).iso.inv.hom.curve.hom ≫
            pullback.fst _ _ =
        (basePull N.of.obj.curve.toBase).map p.unop ≫
          (basePullToStd N.of.obj.curve.toBase T₁.unop).hom ≫
            φ.iso.inv.hom.curve.hom ≫ pullback.fst _ _
      set_option backward.isDefEq.respectTransparency false in
        simp only [← Category.assoc, h]
      set_option backward.isDefEq.respectTransparency false in
        simp only [Category.assoc, hnat]

lemma pcond_toPair (T : Over U)
    (φ : ((markedMapSlicePseudofunctor sY n).presheafHom (S := U) M N).obj (op T)) :
    PCond M.of.obj.curve.toBase N.of.obj.curve.toBase T.hom.left M.of.obj.curve.marking
      N.of.obj.curve.marking M.of.obj.curve.marking_comp_toBase
      (M.of.obj.map ≫ pullback.fst sY U.hom) (N.of.obj.map ≫ pullback.fst sY U.hom)
      (φ.iso.hom.hom.curve.hom ≫ pullback.fst _ _)
      (φ.iso.inv.hom.curve.hom ≫ pullback.fst _ _) :=
  pcond_of_iso _ _ φ.iso.hom.hom.curve.hom_comp_toBase φ.iso.inv.hom.curve.hom_comp_toBase
    (curve_hom_inv φ) (curve_inv_hom φ)
    (fun i => comp_fst_of_eq_lift _ _ _ _ _ (φ.iso.hom.hom.curve.marking_comp_hom i))
    (hmap_aux _ _ _ _ _ _ _ _ φ.iso.hom.hom.hom_comp_map (pull_map_fst T.hom N)
      (pull_map_fst T.hom M))

lemma exists_of_pcond (T : Over U) (a : pullback M.of.obj.curve.toBase T.hom.left ⟶ N.of.obj.curve.total)
    (b : pullback N.of.obj.curve.toBase T.hom.left ⟶ M.of.obj.curve.total)
    (h : PCond M.of.obj.curve.toBase N.of.obj.curve.toBase T.hom.left M.of.obj.curve.marking
      N.of.obj.curve.marking M.of.obj.curve.marking_comp_toBase
      (M.of.obj.map ≫ pullback.fst sY U.hom) (N.of.obj.map ≫ pullback.fst sY U.hom) a b) :
    ∃ φ, (toPair M N).app (op T) φ =
      ((basePullToStd M.of.obj.curve.toBase T).hom ≫ a,
        (basePullToStd N.of.obj.curve.toBase T).hom ≫ b) := by
  let P := ((markedMapPull sY n T.hom).obj M).of.obj
  let Q := ((markedMapPull sY n T.hom).obj N).of.obj
  let ec : P.curve ≅ Q.curve := PointedPrestableFamily.isoMk h.iso h.iso_hom_snd
    (h.mark_iso N.of.obj.curve.marking_comp_toBase)
  have hec : ec.hom.hom = h.iso.hom := PointedPrestableFamily.isoMk_hom_hom _ _ _
  have hec' : ec.inv.hom = h.iso.inv := PointedPrestableFamily.isoMk_inv_hom _ _ _
  let em : P ≅ Q := PrestableMap.isoMk ec (by
    rw [hec]
    exact hom_eq_aux _ _ _ _ _ _ _ _ _ (pull_map_fst T.hom N) (pull_map_fst T.hom M)
      Q.w P.w h.iso_hom_fst_map h.iso_hom_snd)
  refine ⟨⟨ObjectProperty.isoMk _ em⟩, Prod.ext ?_ ?_⟩
  · simp only [toPair]
    change (basePullToStd M.of.obj.curve.toBase T).hom ≫ em.hom.curve.hom ≫ _ =
      (basePullToStd M.of.obj.curve.toBase T).hom ≫ a
    rw [PrestableMap.isoMk_hom_curve, hec]
    exact congrArg ((basePullToStd M.of.obj.curve.toBase T).hom ≫ ·) h.iso_hom_fst
  · simp only [toPair]
    change (basePullToStd N.of.obj.curve.toBase T).hom ≫ em.inv.curve.hom ≫ _ =
      (basePullToStd N.of.obj.curve.toBase T).hom ≫ b
    rw [PrestableMap.isoMk_inv_curve, hec']
    exact congrArg ((basePullToStd N.of.obj.curve.toBase T).hom ≫ ·) h.iso_inv_fst

lemma toPair_injective (T : Over U) : Function.Injective ((toPair M N).app (op T)) := by
  intro φ ψ h
  have hfst := congrArg Prod.fst h
  have h₁ : φ.iso.hom.hom.curve.hom ≫ pullback.fst _ _ =
      ψ.iso.hom.hom.curve.hom ≫ pullback.fst _ _ := by
    simp only [toPair] at hfst
    exact (cancel_epi (basePullToStd M.of.obj.curve.toBase T).hom).1 hfst
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  exact eq_of_fst_aux _ _ _ h₁ φ.iso.hom.hom.curve.hom_comp_toBase
    ψ.iso.hom.hom.curve.hom_comp_toBase

lemma isSheaf_presheafHom :
    Presieve.IsSheaf ((Scheme.fppfTopology.over S).over U)
      ((markedMapSlicePseudofunctor sY n).presheafHom (S := U) M N) := by
  have hQ := isSheaf_pairPresheaf M N
  have hsub : Presieve.IsSheaf ((Scheme.fppfTopology.over S).over U)
      (Subfunctor.range (toPair M N)).toFunctor := by
    rw [Subfunctor.isSheaf_iff _ hQ]
    rintro ⟨T⟩ ⟨a, b⟩ hs
    have hc := pcond_local _ hs
        ((basePullToStd M.of.obj.curve.toBase T).inv ≫ a)
        ((basePullToStd N.of.obj.curve.toBase T).inv ≫ b)
        (fun T' g hg => by
          obtain ⟨φ, hφ⟩ := hg
          have this := pcond_toPair M N T' φ
          have hφ1 := congrArg Prod.fst hφ
          have hφ2 := congrArg Prod.snd hφ
          simp only [toPair, pairPresheaf, FunctorToTypes.prod_map, Functor.comp_map,
            Functor.op_map, yoneda_obj_map] at hφ1 hφ2
          have hcurve : φ.iso.hom.hom.curve.hom ≫ pullback.fst _ _ =
              (basePullToStd M.of.obj.curve.toBase T').inv ≫
                (basePull M.of.obj.curve.toBase).map g ≫ a := by
            apply (cancel_epi (basePullToStd M.of.obj.curve.toBase T').hom).1
            simp only [Iso.hom_inv_id_assoc]
            exact hφ1
          have hcurve' : φ.iso.inv.hom.curve.hom ≫ pullback.fst _ _ =
              (basePullToStd N.of.obj.curve.toBase T').inv ≫
                (basePull N.of.obj.curve.toBase).map g ≫ b := by
            apply (cancel_epi (basePullToStd N.of.obj.curve.toBase T').hom).1
            simp only [Iso.hom_inv_id_assoc]
            exact hφ2
          have hM : (basePullToStd M.of.obj.curve.toBase T').inv ≫
              (basePull M.of.obj.curve.toBase).map g ≫ a =
              basePullStdMap M.of.obj.curve.toBase g ≫
                (basePullToStd M.of.obj.curve.toBase T).inv ≫ a := by
            rw [basePullStdMap, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
          have hN : (basePullToStd N.of.obj.curve.toBase T').inv ≫
              (basePull N.of.obj.curve.toBase).map g ≫ b =
              basePullStdMap N.of.obj.curve.toBase g ≫
                (basePullToStd N.of.obj.curve.toBase T).inv ≫ b := by
            rw [basePullStdMap, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
          have harg : basePullStdMap M.of.obj.curve.toBase g ≫
              (basePullToStd M.of.obj.curve.toBase T).inv ≫ a =
              φ.iso.hom.hom.curve.hom ≫ pullback.fst _ _ :=
            (hcurve.trans hM).symm
          have harg' : basePullStdMap N.of.obj.curve.toBase g ≫
              (basePullToStd N.of.obj.curve.toBase T).inv ≫ b =
              φ.iso.inv.hom.curve.hom ≫ pullback.fst _ _ :=
            (hcurve'.trans hN).symm
          set_option backward.isDefEq.respectTransparency false in
            rw [← harg, ← harg'] at this
          exact this)
    obtain ⟨φ, hφ⟩ := exists_of_pcond M N T
        ((basePullToStd M.of.obj.curve.toBase T).inv ≫ a)
        ((basePullToStd N.of.obj.curve.toBase T).inv ≫ b) hc
    refine ⟨φ, ?_⟩
    simp only [hφ, Iso.hom_inv_id_assoc]
    rfl
  have : Mono (toPair M N) := (NatTrans.mono_iff_mono_app _).2 fun T =>
    (mono_iff_injective _).2 (toPair_injective M N T.unop)
  exact Presieve.isSheaf_iso _ (asIso (Subfunctor.toRange (toPair M N))).symm hsub

end Main

end MarkedMapPrestack

/-- The pseudofunctor of genus-zero `n`-marked maps to `Y` on `Sch/S` is a prestack for the fppf
topology of `Sch/S`: isomorphisms of marked maps glue along fppf coverings. -/
@[blueprint "def.stack_layer.marked_map_slice_pseudofunctor.is_prestack"]
theorem markedMapSlicePseudofunctor_isPrestack {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ) :
    (markedMapSlicePseudofunctor sY n).IsPrestack (Scheme.fppfTopology.over S) := by
  constructor
  intro U M N
  rw [isSheaf_iff_isSheaf_of_type]
  exact MarkedMapPrestack.isSheaf_presheafHom M N

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_scheme_family_local_lifting
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-!
# Étale descent for the structure presheaf of `X_et`

Compatible global functions on a pulled-back étale covering sieve of `X_et` glue uniquely. The
proof compares two local lifts of a test point on the fibre product of their charts.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The pointwise isomorphism of a composite of morphisms of `X_et` is the composite of the
pointwise isomorphisms. -/
theorem EtaleSiteHom.comp_α_hom {X : SchPseudofunctor.{u}}
    {U V W : AlgebraicSpaceEtaleObject X} (f : U ⟶ V) (g : V ⟶ W)
    (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (EtaleSiteHom.α (f ≫ g) T x).hom =
      (EtaleSiteHom.α f T x).hom ≫
        (EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x)).hom := by
  change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (EtaleSiteHom.ofComponents (EtaleSiteHom.φ f ≫ EtaleSiteHom.φ g)
      (fun T x => EtaleSiteHom.α f T x ≪≫ EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x))
      _).iso ⟨T⟩)).hom.app (ULift.up (Discrete.mk x)) = _
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

/-- The pointwise isomorphisms of a morphism of `X_et` are compatible with equalities of points. -/
theorem EtaleSiteHom.α_hom_congr {X : SchPseudofunctor.{u}}
    {A B : AlgebraicSpaceEtaleObject X} (f : EtaleSiteHom A B) (T : Scheme.{u}ᵒᵖ)
    {a b : A.V.obj.obj T} (e : a = b) :
    (A.v.app ⟨T⟩).toFunctor.map
        (⟨e⟩ : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk b))) ≫ (f.α T b).hom =
      (f.α T a).hom ≫ (B.v.app ⟨T⟩).toFunctor.map
        (⟨congrArg (f.φ.hom.app T) e⟩ : (ULift.up (Discrete.mk (f.φ.hom.app T a))) ⟶
          (ULift.up (Discrete.mk (f.φ.hom.app T b)))) := by
  subst e
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- The inverse form of `EtaleSiteHom.α_hom_congr`, for charts with an arbitrary property `P`. -/
theorem EtaleSiteHom.α_inv_congr {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {A B : AlgebraicSpaceEtaleObject X P} (f : EtaleSiteHom A B) (T : Scheme.{u}ᵒᵖ)
    {a b : A.V.obj.obj T} (e : a = b) :
    (f.α T a).inv ≫ (A.v.app ⟨T⟩).toFunctor.map
        (⟨e⟩ : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk b))) =
      (B.v.app ⟨T⟩).toFunctor.map
        (⟨congrArg (f.φ.hom.app T) e⟩ : (ULift.up (Discrete.mk (f.φ.hom.app T a))) ⟶
          (ULift.up (Discrete.mk (f.φ.hom.app T b)))) ≫ (f.α T b).inv := by
  subst e
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- The naturality of the inverse of the pointwise isomorphisms of a morphism of `X_et`. -/
theorem EtaleSiteHom.α_inv_naturality {X : SchPseudofunctor.{u}}
    {U V : AlgebraicSpaceEtaleObject X} (f : EtaleSiteHom U V)
    {T T' : Scheme.{u}ᵒᵖ} (k : T ⟶ T') (x : U.V.obj.obj T) :
    (V.v.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (f.φ.hom.app T x))) ≫
        (X.map k.toLoc).toFunctor.map (f.α T x).inv =
      (V.v.app ⟨T'⟩).toFunctor.map
          (⟨(NatTrans.naturality_apply f.φ.hom k x).symm⟩ :
            (ULift.up (Discrete.mk (V.V.obj.map k (f.φ.hom.app T x)))) ⟶
              (ULift.up (Discrete.mk (f.φ.hom.app T' (U.V.obj.map k x))))) ≫
        (f.α T' (U.V.obj.map k x)).inv ≫
          (U.v.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) := by
  have hX : (X.map k.toLoc).toFunctor.map (f.α T x).hom ≫
      (X.map k.toLoc).toFunctor.map (f.α T x).inv = 𝟙 _ := by
    erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hd : (V.v.app ⟨T'⟩).toFunctor.map
        (⟨(NatTrans.naturality_apply f.φ.hom k x).symm⟩ :
          (ULift.up (Discrete.mk (V.V.obj.map k (f.φ.hom.app T x)))) ⟶
            (ULift.up (Discrete.mk (f.φ.hom.app T' (U.V.obj.map k x))))) ≫
      (V.v.app ⟨T'⟩).toFunctor.map
        (⟨NatTrans.naturality_apply f.φ.hom k x⟩ :
          (ULift.up (Discrete.mk (f.φ.hom.app T' (U.V.obj.map k x)))) ⟶
            (ULift.up (Discrete.mk (V.V.obj.map k (f.φ.hom.app T x))))) = 𝟙 _ := by
    erw [← CategoryTheory.Functor.map_comp]
    exact CategoryTheory.Functor.map_id _ _
  have N := f.α_naturality k x
  calc _ = (V.v.app ⟨T'⟩).toFunctor.map
          (⟨(NatTrans.naturality_apply f.φ.hom k x).symm⟩ :
            (ULift.up (Discrete.mk (V.V.obj.map k (f.φ.hom.app T x)))) ⟶
              (ULift.up (Discrete.mk (f.φ.hom.app T' (U.V.obj.map k x))))) ≫
        (f.α T' (U.V.obj.map k x)).inv ≫ (f.α T' (U.V.obj.map k x)).hom ≫
          (V.v.app ⟨T'⟩).toFunctor.map
            (⟨NatTrans.naturality_apply f.φ.hom k x⟩ :
              (ULift.up (Discrete.mk (f.φ.hom.app T' (U.V.obj.map k x)))) ⟶
                (ULift.up (Discrete.mk (V.V.obj.map k (f.φ.hom.app T x))))) ≫
          (V.v.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (f.φ.hom.app T x))) ≫
            (X.map k.toLoc).toFunctor.map (f.α T x).inv := by
        rw [Iso.inv_hom_id_assoc, reassoc_of% hd]
        rfl
    _ = _ := by
        refine congrArg (fun r => _ ≫ _ ≫ r) ?_
        have e := congrArg (· ≫ (X.map k.toLoc).toFunctor.map (f.α T x).inv) N
        dsimp only at e
        erw [Category.assoc, hX, Category.comp_id] at e
        refine Eq.trans ?_ e.symm
        erw [Category.assoc, Category.assoc]
        rfl

/-- Two points of objects of `X_et` with the same image in `W`, one of the two arrows to `W`
being étale, come from one point of a common object of `X_et` over both. -/
theorem exists_etaleSite_overlap {X : SchPseudofunctor.{u}}
    {Z Q W : AlgebraicSpaceEtaleObject X} (h : Z ⟶ W) (g : Q ⟶ W)
    (hg : IsEtaleSpaceHom (EtaleSiteHom.φ g)) {T : Scheme.{u}}
    (y : Z.V.obj.obj (op T)) (y' : Q.V.obj.obj (op T))
    (e : (EtaleSiteHom.φ h).hom.app _ y = (EtaleSiteHom.φ g).hom.app _ y') :
    ∃ (P : AlgebraicSpaceEtaleObject X) (a : P ⟶ Z) (b : P ⟶ Q) (p : P.V.obj.obj (op T)),
      a ≫ h = b ≫ g ∧ (EtaleSiteHom.φ a).hom.app _ p = y ∧
        (EtaleSiteHom.φ b).hom.app _ p = y' := by
  classical
  let φh := (EtaleSiteHom.φ h).hom
  let φg := (EtaleSiteHom.φ g).hom
  let Psp : AlgSpace.{u} := ⟨pullback φh φg,
    isAlgebraicSpace_pullback φh φg Z.V.property Q.V.property W.V.property⟩
  let p₁ : Psp ⟶ Z.V := ObjectProperty.homMk (pullback.fst φh φg)
  let p₂ : Psp ⟶ Q.V := ObjectProperty.homMk (pullback.snd φh φg)
  have hpb : IsPullback p₁.hom p₂.hom φh φg := IsPullback.of_hasPullback _ _
  have hp₁ : IsEtaleSpaceHom p₁ := isEtaleSpaceHom_of_isPullback_fst p₁ p₂ _ _ hpb hg
  let m₁ : (ofAlgSpace Psp).toSchPseudofunctor ⟶ (ofAlgSpace Z.V).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom p₁.hom
  let P : AlgebraicSpaceEtaleObject X :=
    ⟨Psp, m₁ ≫ (Z.v : (ofAlgSpace Z.V).toSchPseudofunctor ⟶ X),
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hp₁) Z.isEtale⟩
  let a : P ⟶ Z := (⟨p₁, Iso.refl _⟩ : EtaleSiteHom P Z)
  have hw : ∀ (T : Scheme.{u}ᵒᵖ) (x : Psp.obj.obj T),
      φh.app T (p₁.hom.app T x) = φg.app T (p₂.hom.app T x) := fun T x =>
    ConcreteCategory.congr_hom ((Types.isPullback_iff _ _ _ _).1 (hpb.app T)).1 x
  let dI : ∀ (T : Scheme.{u}ᵒᵖ) {c d : W.V.obj.obj T}, c = d →
      ((ULift.up (Discrete.mk c) : (ofAlgSpace W.V).toSchPseudofunctor.obj ⟨T⟩) ≅
        ULift.up (Discrete.mk d)) := fun T {c d} e =>
    ⟨⟨e⟩, ⟨e.symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let wIso : ∀ (T : Scheme.{u}ᵒᵖ) {c d : W.V.obj.obj T}, c = d →
      ((W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk c)) ≅
        (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk d))) := fun T {c d} e =>
    (W.v.app ⟨T⟩).toFunctor.mapIso (dI T e)
  let α' : ∀ (T : Scheme.{u}ᵒᵖ) (x : Psp.obj.obj T),
      (P.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (Q.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (p₂.hom.app T x))) := fun T x =>
    EtaleSiteHom.α h T (p₁.hom.app T x) ≪≫ wIso T (hw T x) ≪≫
      (EtaleSiteHom.α g T (p₂.hom.app T x)).symm
  have hnat : ∀ {T T' : Scheme.{u}ᵒᵖ} (k : T ⟶ T') (x : Psp.obj.obj T),
      (P.v.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.map k.toLoc).toFunctor.map (α' T x).hom =
        (α' T' (Psp.obj.map k x)).hom ≫
          (Q.v.app ⟨T'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply p₂.hom k x⟩ :
              (ULift.up (Discrete.mk (p₂.hom.app T' (Psp.obj.map k x)))) ⟶
                (ULift.up (Discrete.mk (Q.V.obj.map k (p₂.hom.app T x))))) ≫
          (Q.v.naturality k.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (p₂.hom.app T x))) := by
    intro T T' k x
    have chase : ∀ {C : Type _} [Category C] {a0 a1 a2 b0 b1 b2 b3 b3' b2' b1' b0' c0 c1 c2 : C}
        (zc : a0 ⟶ a1) (Zn : a1 ⟶ a2) (XA : a2 ⟶ b3) (Xd : b3 ⟶ b3') (XBi : b3' ⟶ c2)
        (A0 : a0 ⟶ b0) (A1 : a1 ⟶ b1) (wc : b0 ⟶ b1) (n1 : b1 ⟶ b2) (Wn : b2 ⟶ b3)
        (md : b2 ⟶ b2') (Wn' : b2' ⟶ b3') (n2 : b2' ⟶ b1') (Bi1 : b1' ⟶ c1) (Qn : c1 ⟶ c2)
        (d0 : b0 ⟶ b0') (Bi0 : b0' ⟶ c0) (qe : c0 ⟶ c1) (wc' : b0' ⟶ b1'),
        zc ≫ A1 = A0 ≫ wc → Zn ≫ XA = A1 ≫ n1 ≫ Wn → Wn ≫ Xd = md ≫ Wn' →
        Wn' ≫ XBi = n2 ≫ Bi1 ≫ Qn → Bi0 ≫ qe = wc' ≫ Bi1 →
        wc ≫ n1 ≫ md ≫ n2 = d0 ≫ wc' →
        (zc ≫ Zn) ≫ XA ≫ Xd ≫ XBi = (A0 ≫ d0 ≫ Bi0) ≫ qe ≫ Qn := by
      intro C _ a0 a1 a2 b0 b1 b2 b3 b3' b2' b1' b0' c0 c1 c2 zc Zn XA Xd XBi A0 A1 wc n1 Wn md
        Wn' n2 Bi1 Qn d0 Bi0 qe wc' h1 h2 h3 h4 h5 h6
      calc (zc ≫ Zn) ≫ XA ≫ Xd ≫ XBi = zc ≫ (Zn ≫ XA) ≫ Xd ≫ XBi := by
            simp only [Category.assoc]
        _ = (zc ≫ A1) ≫ n1 ≫ (Wn ≫ Xd) ≫ XBi := by rw [h2]; simp only [Category.assoc]
        _ = A0 ≫ wc ≫ n1 ≫ md ≫ Wn' ≫ XBi := by rw [h1, h3]; simp only [Category.assoc]
        _ = A0 ≫ (wc ≫ n1 ≫ md ≫ n2) ≫ Bi1 ≫ Qn := by rw [h4]; simp only [Category.assoc]
        _ = A0 ≫ d0 ≫ (wc' ≫ Bi1) ≫ Qn := by rw [h6]; simp only [Category.assoc]
        _ = (A0 ≫ d0 ≫ Bi0) ≫ qe ≫ Qn := by rw [← h5]; simp only [Category.assoc]
    have hP : (P.v.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        (Z.v.app ⟨T'⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply p₁.hom k x⟩ :
            (ULift.up (Discrete.mk (p₁.hom.app T' (Psp.obj.map k x)))) ⟶
              (ULift.up (Discrete.mk (Z.V.obj.map k (p₁.hom.app T x))))) ≫
          (Z.v.naturality k.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (p₁.hom.app T x))) := by
      change ((m₁ ≫ (Z.v : (ofAlgSpace Z.V).toSchPseudofunctor ⟶ X)).naturality
        k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) = _
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      rfl
    have hXc : (X.map k.toLoc).toFunctor.map (α' T x).hom =
        (X.map k.toLoc).toFunctor.map (EtaleSiteHom.α h T (p₁.hom.app T x)).hom ≫
          (X.map k.toLoc).toFunctor.map ((W.v.app ⟨T⟩).toFunctor.map (dI T (hw T x)).hom) ≫
            (X.map k.toLoc).toFunctor.map (EtaleSiteHom.α g T (p₂.hom.app T x)).inv := by
      change (X.map k.toLoc).toFunctor.map (_ ≫ _ ≫ _) = _
      erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      rfl
    rw [hP, hXc]
    refine chase _ _ _ _ _ (EtaleSiteHom.α h T' (p₁.hom.app T' (Psp.obj.map k x))).hom
      (EtaleSiteHom.α h T' (Z.V.obj.map k (p₁.hom.app T x))).hom
      ((W.v.app ⟨T'⟩).toFunctor.map (dI T' (congrArg (φh.app T')
        (NatTrans.naturality_apply p₁.hom k x))).hom)
      ((W.v.app ⟨T'⟩).toFunctor.map
        (dI T' (NatTrans.naturality_apply φh k (p₁.hom.app T x))).hom)
      ((W.v.naturality k.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (φh.app T (p₁.hom.app T x)))))
      ((W.v.app ⟨T'⟩).toFunctor.map
        (((ofAlgSpace W.V).toSchPseudofunctor.map k.toLoc).toFunctor.map (dI T (hw T x)).hom))
      ((W.v.naturality k.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (φg.app T (p₂.hom.app T x)))))
      ((W.v.app ⟨T'⟩).toFunctor.map
        (dI T' (NatTrans.naturality_apply φg k (p₂.hom.app T x)).symm).hom)
      (EtaleSiteHom.α g T' (Q.V.obj.map k (p₂.hom.app T x))).inv
      _ _ (EtaleSiteHom.α g T' (p₂.hom.app T' (Psp.obj.map k x))).inv _
      ((W.v.app ⟨T'⟩).toFunctor.map (dI T' (congrArg (φg.app T')
        (NatTrans.naturality_apply p₂.hom k x))).hom)
      (EtaleSiteHom.α_hom_congr h T' (NatTrans.naturality_apply p₁.hom k x))
      (EtaleSiteHom.α_naturality h k (p₁.hom.app T x))
      (((W.v.naturality k.toLoc).hom.toNatTrans.naturality (dI T (hw T x)).hom).symm)
      (EtaleSiteHom.α_inv_naturality g k (p₂.hom.app T x))
      (EtaleSiteHom.α_inv_congr g T' (NatTrans.naturality_apply p₂.hom k x)) ?_
    erw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    have sd : ∀ {A : Type u} {a b : ULift.{u + 1} (Discrete A)} (p q : a ⟶ b), p = q :=
      fun _ _ => Discrete.hom_eq
    exact congrArg (W.v.app ⟨T'⟩).toFunctor.map (sd _ _)
  let b : P ⟶ Q := EtaleSiteHom.ofComponents p₂ α' hnat
  have hab : a ≫ h = b ≫ g := by
    refine EtaleSiteHom.ext_α
      (show p₁ ≫ EtaleSiteHom.φ h = p₂ ≫ EtaleSiteHom.φ g from ObjectProperty.hom_ext _ hpb.w)
      (fun T x => ?_)
    have ha : (EtaleSiteHom.α a T x).hom = 𝟙 _ := by
      have h1 : (EtaleSiteHom.α a T x).hom =
          ((EtaleSiteHom.iso a).hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
        congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
          (Pseudofunctor.StrongTrans.isoApp_hom (EtaleSiteHom.iso a) ⟨T⟩)
      rw [h1]
      rfl
    have hb : (EtaleSiteHom.α b T x).hom = (α' T x).hom :=
      congrArg Iso.hom (etaleSiteHom_α_ofComponents p₂ α' hnat T x)
    have key : ∀ {O : X.obj ⟨T⟩} {c d : W.V.obj.obj T} (ε : c = d)
        (r : O ⟶ (W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk c))),
        r ≍ (r ≫ (W.v.app ⟨T⟩).toFunctor.map (dI T ε).hom) := by
      rintro O c _ rfl r
      have e0 : (dI T (rfl : c = c)).hom = 𝟙 _ := Subsingleton.elim _ _
      rw [e0]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [EtaleSiteHom.comp_α_hom, EtaleSiteHom.comp_α_hom, ha, hb]
    refine HEq.trans (heq_of_eq (Category.id_comp _)) (HEq.trans (key (hw T x) _) (heq_of_eq ?_))
    change _ = ((EtaleSiteHom.α h T (p₁.hom.app T x)).hom ≫
      (W.v.app ⟨T⟩).toFunctor.map (dI T (hw T x)).hom ≫
        (EtaleSiteHom.α g T (p₂.hom.app T x)).inv) ≫ (EtaleSiteHom.α g T (p₂.hom.app T x)).hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  obtain ⟨p, hp1, hp2⟩ : ∃ p : Psp.obj.obj (op T), p₁.hom.app _ p = y ∧ p₂.hom.app _ p = y' := by
    obtain ⟨p, h1, h2⟩ := (Types.isPullback_iff _ _ _ _).1 (hpb.app (op T)) |>.2.2 y y' e
    exact ⟨p, h1, h2⟩
  exact ⟨P, a, b, p, hab, hp1, hp2⟩

/-- Compatible structure functions on every base change of an étale covering sieve on the
algebraic-space-object site of a stack glue uniquely. This is the algebraic-space form of étale
descent for the structure sheaf. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent"]
theorem structurePresheaf_etaleCoverDescent (X : SchPseudofunctor.{u})
    {V W : AlgebraicSpaceEtaleObject X} (f : W ⟶ V) (R : Presieve V)
    (hR : R ∈ (etalePrecoverage X) V) :
    Presieve.IsSheafFor
      ((structurePresheaf X ⋙ forget₂ CommRingCat RingCat) ⋙ forget RingCat)
      ((Sieve.generate R).pullback f).arrows := by
  obtain ⟨Q, g, hQ, hg, hmem, hsurj⟩ := etaleSite_pullback_refineBySchemes X f R hR
  intro x hx
  -- two lifts of one test point carry the same value
  have key : ∀ {Z : AlgebraicSpaceEtaleObject X} (k : Z ⟶ W)
      (hk : ((Sieve.generate R).pullback f).arrows k) (j) {T : Scheme.{u}}
      (y : Z.V.obj.obj (op T)) (y' : (Q j).V.obj.obj (op T)),
      (EtaleSiteHom.φ k).hom.app _ y = (EtaleSiteHom.φ (g j)).hom.app _ y' →
      ((x k hk : globalFunctions Z.V.obj).1 (Functor.elementsMk Z.V.obj (op T) y) : Γ(T, ⊤)) =
        (x (g j) (hmem j) : globalFunctions (Q j).V.obj).1
          (Functor.elementsMk (Q j).V.obj (op T) y') := by
    intro Z k hk j T y y' e
    obtain ⟨P, a, b, p, hab, ha, hb⟩ := exists_etaleSite_overlap k (g j) (hg j) y y' e
    have hc := hx a b hk (hmem j) hab
    have hres := congrArg (fun r : globalFunctions P.V.obj =>
      (r.1 (Functor.elementsMk P.V.obj (op T) p) : Γ(T, ⊤))) hc
    subst ha hb
    exact (globalFunctionsMap_apply_val (EtaleSiteHom.φ a).hom (x k hk)
        (Functor.elementsMk P.V.obj (op T) p)).symm.trans
      (hres.trans (globalFunctionsMap_apply_val (EtaleSiteHom.φ b).hom (x (g j) (hmem j))
        (Functor.elementsMk P.V.obj (op T) p)))
  obtain ⟨t, ht, huniq⟩ := globalFunctions_existsUnique_of_localLift
    (fun i => (Q i).V.obj) (fun i => (EtaleSiteHom.φ (g i)).hom)
    (fun T b => etaleSchemeFamily_localLifting (fun i => (Q i).V)
      (fun i => EtaleSiteHom.φ (g i)) hQ hg hsurj T b)
    (fun i => x (g i) (hmem i))
    (fun i j T y₁ y₂ e => key (g i) (hmem i) j y₁ y₂ e)
  refine ⟨t, ?_, ?_⟩
  · intro Z k hk
    apply Subtype.ext
    funext j
    erw [globalFunctionsMap_apply_val]
    let T : Scheme.{u} := j.1.unop
    let y : Z.V.obj.obj (op T) := j.2
    let O : Scheme.{u}ᵒᵖ ⥤ Type u := Scheme.Γ ⋙ forget CommRingCat.{u}
    have hO : Presieve.IsSheaf Scheme.fppfTopology.{u} O :=
      (isSheaf_iff_isSheaf_of_type _ _).1
        (GrothendieckTopology.HasSheafCompose.isSheaf (J := Scheme.fppfTopology.{u})
          (F := forget CommRingCat.{u}) Scheme.Γ (GrothendieckTopology.isSheaf_Γ _))
    have hcov := etaleSchemeFamily_localLifting (fun i => (Q i).V)
      (fun i => EtaleSiteHom.φ (g i)) hQ hg hsurj T ((EtaleSiteHom.φ k).hom.app _ y)
    refine (hO _ hcov).isSeparatedFor.ext fun T' m hm => ?_
    obtain ⟨_, ⟨i, rfl⟩, ⟨y', hy'⟩⟩ := hm
    have e1 : O.map m.op (t.1 (Functor.elementsMk W.V.obj (op T)
        ((EtaleSiteHom.φ k).hom.app _ y))) =
        t.1 (Functor.elementsMk W.V.obj (op T') ((EtaleSiteHom.φ (g i)).hom.app _ y')) :=
      t.2 (show Functor.elementsMk W.V.obj (op T) ((EtaleSiteHom.φ k).hom.app _ y) ⟶
        Functor.elementsMk W.V.obj (op T') ((EtaleSiteHom.φ (g i)).hom.app _ y') from
        ⟨m.op, hy'.symm⟩)
    have e2 : t.1 (Functor.elementsMk W.V.obj (op T') ((EtaleSiteHom.φ (g i)).hom.app _ y')) =
        (x (g i) (hmem i) : globalFunctions (Q i).V.obj).1
          (Functor.elementsMk (Q i).V.obj (op T') y') :=
      (globalFunctionsMap_apply_val (EtaleSiteHom.φ (g i)).hom t
        (Functor.elementsMk (Q i).V.obj (op T') y')).symm.trans
        (congrArg (fun r : globalFunctions (Q i).V.obj =>
          r.1 (Functor.elementsMk (Q i).V.obj (op T') y')) (ht i))
    have e3 : O.map m.op ((x k hk : globalFunctions Z.V.obj).1
        (Functor.elementsMk Z.V.obj (op T) y)) =
        (x k hk : globalFunctions Z.V.obj).1
          (Functor.elementsMk Z.V.obj (op T') (Z.V.obj.map m.op y)) :=
      (x k hk : globalFunctions Z.V.obj).2
        (show Functor.elementsMk Z.V.obj (op T) y ⟶
          Functor.elementsMk Z.V.obj (op T') (Z.V.obj.map m.op y) from ⟨m.op, rfl⟩)
    have e4 := key k hk i (Z.V.obj.map m.op y) y'
      ((NatTrans.naturality_apply (EtaleSiteHom.φ k).hom m.op y).trans hy'.symm)
    exact e1.trans (e2.trans (e4.symm.trans e3.symm))
  · intro t' ht'
    exact huniq t' fun i => ht' (g i) (hmem i)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.PreTorsor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.slice_contracted_product_laws

/-!
# The contracted product makes `[B/A](U)` symmetric monoidal

For a site `(C, J)`, a morphism `d : A ⟶ B` of sheaves of abelian groups and an object `U`, the
groupoid `[B/A](U)` of objects `(P, f)` (an `A_U`-torsor `P` with an equivariant map `f : P → B_U`)
is symmetric monoidal: the tensor product of `(P, f)` and `(Q, g)` is the contracted product
`P ∧^A Q` (the sheafification of the presheaf quotient of `P × Q` by `(a • p, q) ∼ (p, a • q)`),
with the map `[p, q] ↦ f p + g q` to `B`; the unit is the trivial object `τ₀`.

The contracted product is built here as the sheafification of a TauCeti `Sheaf.PreTorsor`
(`Sheaf.PreTorsor.sheafify`); the morphisms out of it come from `Sheaf.PreTorsor.sheafifyLift`.

This restates, on TauCeti's torsors, the project's old `slice_monoidal_contracted_product` (whose
torsors were the project's own `SheafTorsor`, with sheaves in universe `max u v`, and whose tensor
was a coequalizer of sheaves).
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

namespace ContractedProduct

variable {C : Type u} [Category.{v} C] {K : GrothendieckTopology C}
  {A : Sheaf K AddCommGrpCat.{w}}

private theorem grp_mul_comm {X : Cᵒᵖ} (g h : ((abelianSheafToGrpSheaf K).obj A).obj.obj X) :
    g * h = h * g := by
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A X).surjective g
  obtain ⟨b, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A X).surjective h
  rw [← map_mul, ← map_mul, mul_comm]

variable (P Q : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A))

/-- The relation `(p, g • q) ∼ (g • p, q)` on pairs of sections. -/
private def rel (X : Cᵒᵖ) (t t' : P.sheaf.obj.obj X × Q.sheaf.obj.obj X) : Prop :=
  ∃ g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X, t'.1 = g • t.1 ∧ t.2 = g • t'.2

private theorem rel_map {X Y : Cᵒᵖ} (f : X ⟶ Y) (t t' : P.sheaf.obj.obj X × Q.sheaf.obj.obj X)
    (h : rel P Q X t t') :
    rel P Q Y (P.sheaf.obj.map f t.1, Q.sheaf.obj.map f t.2)
      (P.sheaf.obj.map f t'.1, Q.sheaf.obj.map f t'.2) := by
  obtain ⟨g, h1, h2⟩ := h
  exact ⟨((abelianSheafToGrpSheaf K).obj A).obj.map f g,
    by rw [h1, P.map_smul], by rw [h2, Q.map_smul]⟩

/-- The presheaf quotient of `P × Q` by the relation `(p, g • q) ∼ (g • p, q)`. -/
private def pre : Cᵒᵖ ⥤ Type w where
  obj X := Quot (rel P Q X)
  map {X Y} f := TypeCat.ofHom (Quot.map
    (fun t => (P.sheaf.obj.map f t.1, Q.sheaf.obj.map f t.2)) (rel_map P Q f))
  map_id X := by
    ext t
    induction t using Quot.ind with | mk t => ?_
    change Quot.mk _ (P.sheaf.obj.map (𝟙 X) t.1, Q.sheaf.obj.map (𝟙 X) t.2) = Quot.mk _ t
    simp
  map_comp f g := by
    ext t
    induction t using Quot.ind with | mk t => ?_
    change Quot.mk _ (P.sheaf.obj.map (f ≫ g) t.1, Q.sheaf.obj.map (f ≫ g) t.2) =
      Quot.mk _ (P.sheaf.obj.map g (P.sheaf.obj.map f t.1),
        Q.sheaf.obj.map g (Q.sheaf.obj.map f t.2))
    simp

private def smulQ {X : Cᵒᵖ} (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X) :
    Quot (rel P Q X) → Quot (rel P Q X) :=
  Quot.map (fun t => (g • t.1, t.2)) (by
    rintro t t' ⟨h, h1, h2⟩
    exact ⟨h, by rw [h1, smul_smul, smul_smul, grp_mul_comm], h2⟩)

/-- The difference `δ p p'`: the unique `g` with `g • p = p'`. -/
private def diff {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)} {X : Cᵒᵖ}
    (p p' : R.sheaf.obj.obj X) : ((abelianSheafToGrpSheaf K).obj A).obj.obj X :=
  Classical.choose (MulAction.exists_smul_eq (((abelianSheafToGrpSheaf K).obj A).obj.obj X) p p')

private theorem diff_smul {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)} {X : Cᵒᵖ}
    (p p' : R.sheaf.obj.obj X) : diff p p' • p = p' :=
  Classical.choose_spec (MulAction.exists_smul_eq _ p p')

private theorem diff_unique {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)} {X : Cᵒᵖ}
    (p p' : R.sheaf.obj.obj X) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
    (h : g • p = p') : g = diff p p' :=
  R.smul_left_injective p (h.trans (diff_smul p p').symm)

private theorem diff_smul_right {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)} {X : Cᵒᵖ}
    (p p' : R.sheaf.obj.obj X) (h : ((abelianSheafToGrpSheaf K).obj A).obj.obj X) :
    diff p (h • p') = h * diff p p' :=
  (diff_unique p _ _ (by rw [mul_smul, diff_smul])).symm

/-- The invariant `[p', q'] ↦ δ p p' * δ q q'` of the quotient, for a base point `(p, q)`. -/
private def invariant {X : Cᵒᵖ} (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) :
    Quot (rel P Q X) → ((abelianSheafToGrpSheaf K).obj A).obj.obj X :=
  Quot.lift (fun t => diff p t.1 * diff q t.2) (by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨g, h1, h2⟩
    dsimp only at h1 h2
    subst h1 h2
    change diff p p₁ * diff q (g • q₂) = diff p (g • p₁) * diff q q₂
    rw [diff_smul_right, diff_smul_right, ← mul_assoc, grp_mul_comm (diff p p₁) g])

/-- The contracted product `P ∧^A Q` as a pretorsor. -/
private def preTorsor : Sheaf.PreTorsor ((abelianSheafToGrpSheaf K).obj A) where
  presheaf := pre P Q
  mulAction X :=
    { smul := smulQ P Q
      one_smul := by
        intro t
        induction t using Quot.ind with | mk t => ?_
        exact congrArg (Quot.mk _) (Prod.ext (one_smul _ _) rfl)
      mul_smul := by
        intro g h t
        induction t using Quot.ind with | mk t => ?_
        exact congrArg (Quot.mk _) (Prod.ext (mul_smul _ _ _) rfl) }
  map_smul X Y f g t := by
    induction t using Quot.ind with | mk t => ?_
    exact congrArg (Quot.mk _) (Prod.ext (P.map_smul f g t.1) rfl)
  coversTop X := by
    refine K.superset_covering ?_ (K.intersection_covering (P.coversTop X) (Q.coversTop X))
    rintro Y f ⟨⟨⟨V, ⟨p⟩⟩, ⟨a⟩⟩, ⟨⟨V', ⟨q⟩⟩, ⟨b⟩⟩⟩
    exact ⟨⟨Y, ⟨Quot.mk _ (P.sheaf.obj.map a.op p, Q.sheaf.obj.map b.op q)⟩⟩, ⟨𝟙 Y⟩⟩
  bijective X := by
    constructor
    · rintro ⟨g, t⟩ ⟨g', t'⟩ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      dsimp only at h1 h2
      subst h2
      induction t using Quot.ind with | mk t => ?_
      have := congrArg (invariant P Q t.1 t.2) h1
      change diff t.1 (g • t.1) * diff t.2 t.2 = diff t.1 (g' • t.1) * diff t.2 t.2 at this
      rw [diff_smul_right, diff_smul_right, mul_right_cancel_iff, mul_right_cancel_iff] at this
      · exact Prod.ext this rfl
    · rintro ⟨s, t⟩
      induction s using Quot.ind with | mk s => ?_
      induction t using Quot.ind with | mk t => ?_
      refine ⟨⟨diff t.1 s.1 * diff t.2 s.2, Quot.mk _ t⟩, Prod.ext ?_ rfl⟩
      change Quot.mk _ ((diff t.1 s.1 * diff t.2 s.2) • t.1, t.2) = Quot.mk _ s
      apply Quot.sound
      refine ⟨(diff t.2 s.2)⁻¹, ?_, ?_⟩
      · change s.1 = (diff t.2 s.2)⁻¹ • (diff t.1 s.1 * diff t.2 s.2) • t.1
        rw [smul_smul, grp_mul_comm (diff t.1 s.1), ← mul_assoc, inv_mul_cancel, one_mul,
          diff_smul]
      · change t.2 = (diff t.2 s.2)⁻¹ • s.2
        rw [eq_inv_smul_iff, diff_smul]

variable [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]

/-- The contracted product `P ∧^A Q`: the sheafification of the pretorsor `preTorsor P Q`. -/
private def tensorTorsor : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A) :=
  (preTorsor P Q).sheafify

/-- The class `[p, q]` of a pair of sections in the contracted product. -/
private def μ {X : Cᵒᵖ} (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) :
    (tensorTorsor P Q).sheaf.obj.obj X :=
  (preTorsor P Q).toSheafify.app X (Quot.mk _ (p, q))

variable {P Q}

private theorem μ_natural {X Y : Cᵒᵖ} (f : X ⟶ Y) (p : P.sheaf.obj.obj X)
    (q : Q.sheaf.obj.obj X) :
    (tensorTorsor P Q).sheaf.obj.map f (μ P Q p q) =
      μ P Q (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q) :=
  (NatTrans.naturality_apply (preTorsor P Q).toSheafify f (Quot.mk _ (p, q))).symm

private theorem smul_μ {X : Cᵒᵖ} (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
    (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) :
    g • μ P Q p q = μ P Q (g • p) q :=
  ((preTorsor P Q).toSheafify_smul g (Quot.mk _ (p, q))).symm

private theorem μ_balanced {X : Cᵒᵖ} (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
    (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) :
    μ P Q (g • p) q = μ P Q p (g • q) :=
  (congrArg ((preTorsor P Q).toSheafify.app X)
    (Quot.sound (r := rel P Q X) (a := (p, g • q)) (b := (g • p, q)) ⟨g, rfl, rfl⟩)).symm

/-- Two sections of a sheaf of sets agree once they agree locally wherever a given section of
the contracted product is a class `[p, q]`. -/
private theorem ext_local {Z : Sheaf K (Type w)} {X : Cᵒᵖ}
    (r : (tensorTorsor P Q).sheaf.obj.obj X) {a b : Z.obj.obj X}
    (h : ∀ ⦃V : C⦄ (f : V ⟶ X.unop) (p : P.sheaf.obj.obj (op V)) (q : Q.sheaf.obj.obj (op V)),
      μ P Q p q = (tensorTorsor P Q).sheaf.obj.map f.op r →
        Z.obj.map f.op a = Z.obj.map f.op b) : a = b :=
  Presheaf.ext_of_isLocallySurjective K (preTorsor P Q).toSheafify r (fun V f t ht => by
    induction t using Quot.ind with | mk t => exact h f t.1 t.2 ht)

/-- A natural balanced family `ν` into a presheaf, as a morphism out of `pre P Q`. -/
private def preLift {T : Cᵒᵖ ⥤ Type w}
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → T.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X),
      T.map f (ν X p q) = ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q))
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X), ν X (g • p) q = ν X p (g • q)) :
    pre P Q ⟶ T where
  app X := TypeCat.ofHom (Quot.lift (fun t => ν X t.1 t.2) (by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨g, h1, h2⟩
    dsimp only at h1 h2
    subst h1 h2
    exact (hb X g p₁ q₂).symm))
  naturality X Y f := by
    ext t
    induction t using Quot.ind with | mk t => ?_
    exact (hn X Y f t.1 t.2).symm

/-- A natural, equivariant and balanced family `ν` into a torsor `R` induces a morphism of
torsors out of the contracted product, `[p, q] ↦ ν p q`. -/
private def liftTorsor {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)}
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → R.sheaf.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X),
      R.sheaf.obj.map f (ν X p q) = ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q))
    (he : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X), ν X (g • p) q = g • ν X p q)
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X), ν X (g • p) q = ν X p (g • q)) :
    tensorTorsor P Q ⟶ R :=
  (preTorsor P Q).sheafifyLift (preLift ν hn hb) (fun X g t => by
    induction t using Quot.ind with | mk t => exact he X g t.1 t.2)

private theorem liftTorsor_μ {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)}
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → R.sheaf.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X),
      R.sheaf.obj.map f (ν X p q) = ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q))
    (he : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X), ν X (g • p) q = g • ν X p q)
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X), ν X (g • p) q = ν X p (g • q))
    {X : Cᵒᵖ} (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) :
    (liftTorsor ν hn he hb).hom.hom.app X (μ P Q p q) = ν X p q :=
  (preTorsor P Q).sheafifyLift_hom_app_toSheafify _ _ _

/-- Morphisms of torsors out of the contracted product agree once they agree on classes. -/
private theorem torsor_hom_ext {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)}
    {f g : tensorTorsor P Q ⟶ R}
    (h : ∀ (X : Cᵒᵖ) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X),
      f.hom.hom.app X (μ P Q p q) = g.hom.hom.app X (μ P Q p q)) : f = g :=
  (preTorsor P Q).sheafify_hom_ext (by
    ext X t
    induction t using Quot.ind with | mk t => exact h X t.1 t.2)

/-- A natural balanced family `ν` into a sheaf of sets `T` induces a morphism of sheaves out of
the contracted product. -/
private def liftSheaf (T : Sheaf K (Type w))
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → T.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X),
      T.obj.map f (ν X p q) = ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q))
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X), ν X (g • p) q = ν X p (g • q)) :
    (tensorTorsor P Q).sheaf ⟶ T :=
  ObjectProperty.homMk
    (((K.W_of_isLocallyBijective (preTorsor P Q).toSheafify).homEquiv T.obj T.property).symm
      (preLift ν hn hb))

private theorem liftSheaf_comp_toSheafify (T : Sheaf K (Type w))
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → T.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X),
      T.obj.map f (ν X p q) = ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q))
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X), ν X (g • p) q = ν X p (g • q)) :
    (preTorsor P Q).toSheafify ≫ (liftSheaf T ν hn hb).hom = preLift ν hn hb :=
  ((K.W_of_isLocallyBijective (preTorsor P Q).toSheafify).homEquiv T.obj T.property).apply_symm_apply
    (preLift ν hn hb)

private theorem liftSheaf_μ (T : Sheaf K (Type w))
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → T.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X),
      T.obj.map f (ν X p q) = ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q))
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X), ν X (g • p) q = ν X p (g • q))
    {X : Cᵒᵖ} (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) :
    (liftSheaf T ν hn hb).hom.app X (μ P Q p q) = ν X p q := by
  have hcomp := liftSheaf_comp_toSheafify T ν hn hb
  have hcomp_app := CategoryTheory.NatTrans.comp_app
    (α := (preTorsor P Q).toSheafify) (β := (liftSheaf T ν hn hb).hom) X
  have h := congrArg (fun f : pre P Q ⟶ T.obj =>
    (ConcreteCategory.hom (f.app X)) (Quot.mk _ (p, q))) hcomp
  rw [hcomp_app] at h
  simp only [preLift] at h
  calc
    (ConcreteCategory.hom ((liftSheaf T ν hn hb).hom.app X))
        ((ConcreteCategory.hom ((preTorsor P Q).toSheafify.app X)) (Quot.mk _ (p, q))) =
      (ConcreteCategory.hom ((preTorsor P Q).toSheafify.app X ≫
        (liftSheaf T ν hn hb).hom.app X)) (Quot.mk _ (p, q)) :=
          (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
    _ = ν X p q := h

/-- Morphisms of sheaves out of the contracted product agree once they agree on classes. -/
private theorem sheaf_hom_ext {T : Sheaf K (Type w)} {f g : (tensorTorsor P Q).sheaf ⟶ T}
    (h : ∀ (X : Cᵒᵖ) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X),
      f.hom.app X (μ P Q p q) = g.hom.app X (μ P Q p q)) : f = g :=
  ObjectProperty.hom_ext _ (((K.W_of_isLocallyBijective (preTorsor P Q).toSheafify).homEquiv _
    T.property).injective (by
    ext X t
    induction t using Quot.ind with | mk t => exact h X t.1 t.2))

section Lift3

variable {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)}

/-- A natural family of three variables, balanced in the first two, as a morphism out of
`R × pre P Q`. -/
private def pre3 {T : Cᵒᵖ ⥤ Type w}
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → R.sheaf.obj.obj X → T.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X)
      (r : R.sheaf.obj.obj X), T.map f (ν X p q r) =
        ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q) (R.sheaf.obj.map f r))
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) (r : R.sheaf.obj.obj X),
      ν X (g • p) q r = ν X p (g • q) r) :
    R.sheaf.obj ⊗ pre P Q ⟶ T where
  app X := TypeCat.ofHom (fun rt => Quot.lift (fun t => ν X t.1 t.2 rt.1) (by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨g, h1, h2⟩
    dsimp only at h1 h2
    subst h1 h2
    exact (hb X g p₁ q₂ rt.1).symm) rt.2)
  naturality X Y f := by
    ext ⟨r, t⟩
    induction t using Quot.ind with | mk t => ?_
    exact (hn X Y f t.1 t.2 r).symm

/-- The extension of `pre3` to `R × (P ∧^A Q)`. -/
private def lift3 (T : Sheaf K (Type w))
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → R.sheaf.obj.obj X → T.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X)
      (r : R.sheaf.obj.obj X), T.obj.map f (ν X p q r) =
        ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q) (R.sheaf.obj.map f r))
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) (r : R.sheaf.obj.obj X),
      ν X (g • p) q r = ν X p (g • q) r) :
    R.sheaf.obj ⊗ (tensorTorsor P Q).sheaf.obj ⟶ T.obj :=
  ((K.W_of_isLocallyBijective (𝟙 R.sheaf.obj ⊗ₘ (preTorsor P Q).toSheafify)).homEquiv _
    T.property).symm (pre3 ν hn hb)

private theorem lift3_μ (T : Sheaf K (Type w))
    (ν : ∀ X : Cᵒᵖ, P.sheaf.obj.obj X → Q.sheaf.obj.obj X → R.sheaf.obj.obj X → T.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X)
      (r : R.sheaf.obj.obj X), T.obj.map f (ν X p q r) =
        ν Y (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q) (R.sheaf.obj.map f r))
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) (r : R.sheaf.obj.obj X),
      ν X (g • p) q r = ν X p (g • q) r)
    {X : Cᵒᵖ} (p : P.sheaf.obj.obj X) (q : Q.sheaf.obj.obj X) (r : R.sheaf.obj.obj X) :
    (lift3 T ν hn hb).app X (r, μ P Q p q) = ν X p q r :=
  congrArg (fun φ => φ.app X (r, Quot.mk _ (p, q)))
    (((K.W_of_isLocallyBijective (𝟙 R.sheaf.obj ⊗ₘ (preTorsor P Q).toSheafify)).homEquiv _
      T.property).apply_symm_apply (pre3 ν hn hb))

end Lift3

variable {B : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B}

omit [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] in
private theorem toB_smul (x : QuotientObject K A B d) (X : C)
    (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj (op X)) (p : x.torsor.sheaf.obj.obj (op X)) :
    x.toB X (g • p) =
      d.hom.app (op X) ((abelianSheafToGrpSheafObjEquiv A (op X)).symm g).toAdd + x.toB X p := by
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A (op X)).surjective g
  rw [MulEquiv.symm_apply_apply]
  simpa only [ofAdd_toAdd] using x.equivariant X a.toAdd p

omit [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] in
/-- The map to `B` of an object of `[B/A]`, as a morphism of sheaves of sets. -/
private def toBHom (x : QuotientObject K A B d) :
    x.torsor.sheaf ⟶ (sheafCompose K (forget AddCommGrpCat.{w})).obj B :=
  ObjectProperty.homMk
    { app := fun X => TypeCat.ofHom (x.toB X.unop)
      naturality := by
        intro X Y f
        ext p
        exact (x.toB_natural f.unop p).symm }

variable (x y : QuotientObject K A B d)

/-- The map `[p, q] ↦ f p + g q` from the contracted product to `B`. -/
private def toBSheaf :
    (tensorTorsor x.torsor y.torsor).sheaf ⟶ (sheafCompose K (forget AddCommGrpCat.{w})).obj B :=
  liftSheaf _ (fun X p q => (x.toB X.unop p + y.toB X.unop q : B.obj.obj X))
    (by
      intro X Y f p q
      exact ((B.obj.map f).hom.map_add _ _).trans
        (congrArg₂ (· + ·) (x.toB_natural f.unop p) (y.toB_natural f.unop q)))
    (by
      intro X g p q
      change x.toB X.unop (g • p) + y.toB X.unop q = x.toB X.unop p + y.toB X.unop (g • q)
      rw [toB_smul, toB_smul, add_assoc, add_left_comm])

private theorem toBSheaf_μ {X : C} (p : x.torsor.sheaf.obj.obj (op X))
    (q : y.torsor.sheaf.obj.obj (op X)) :
    (toBSheaf x y).hom.app (op X) (μ x.torsor y.torsor p q) =
      (x.toB X p + y.toB X q : B.obj.obj (op X)) := by
  rw [toBSheaf]
  exact liftSheaf_μ _ _ _ _ p q

/-- The contracted product `(P, f) ⊗ (Q, g) = (P ∧^A Q, [p, q] ↦ f p + g q)`. -/
private def tensorObj : QuotientObject K A B d where
  torsor := tensorTorsor x.torsor y.torsor
  toB X r := (toBSheaf x y).hom.app (op X) r
  toB_natural f r := (NatTrans.naturality_apply (toBSheaf x y).hom f.op r).symm
  equivariant X a r := by
    refine ext_local (Z := (sheafCompose K (forget AddCommGrpCat.{w})).obj B) r ?_
    intro V f p q hpq
    have n1 := NatTrans.naturality_apply (toBSheaf x y).hom f.op
      (abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • r)
    have n2 := NatTrans.naturality_apply (toBSheaf x y).hom f.op r
    have hd := ConcreteCategory.congr_hom (d.hom.naturality f.op) a
    change B.obj.map f.op ((toBSheaf x y).hom.app (op X)
        (abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • r)) =
      B.obj.map f.op (@HAdd.hAdd (B.obj.obj (op X)) (B.obj.obj (op X)) (B.obj.obj (op X)) _
        (d.hom.app (op X) a) ((toBSheaf x y).hom.app (op X) r))
    have lhs : B.obj.map f.op ((toBSheaf x y).hom.app (op X)
        (abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) • r)) =
        d.hom.app (op V) (A.obj.map f.op a) + (x.toB V p + y.toB V q) := by
      erw [← n1, (tensorTorsor x.torsor y.torsor).map_smul, ← hpq, smul_μ, toBSheaf_μ, toB_smul,
        abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv, add_assoc]
    have rhs : B.obj.map f.op (@HAdd.hAdd (B.obj.obj (op X)) (B.obj.obj (op X))
        (B.obj.obj (op X)) _ (d.hom.app (op X) a) ((toBSheaf x y).hom.app (op X) r)) =
        d.hom.app (op V) (A.obj.map f.op a) + (x.toB V p + y.toB V q) := by
      erw [map_add, ← n2, ← hpq, toBSheaf_μ]
      exact congrArg (· + _) hd.symm
    exact lhs.trans rhs.symm

omit [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] in
private theorem tensorObj_toB_μ
    [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
    {X : C} (p : x.torsor.sheaf.obj.obj (op X))
    (q : y.torsor.sheaf.obj.obj (op X)) :
    (tensorObj x y).toB X (μ x.torsor y.torsor p q) = x.toB X p + y.toB X q :=
  toBSheaf_μ x y p q

/-- A natural family `ν` into a torsor that is equivariant, balanced and compatible with the maps
to `B` induces a morphism of `[B/A]` out of the tensor object, `[p, q] ↦ ν p q`. -/
private def liftIso (z : QuotientObject K A B d)
    (ν : ∀ X : Cᵒᵖ, x.torsor.sheaf.obj.obj X → y.torsor.sheaf.obj.obj X → z.torsor.sheaf.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X),
      z.torsor.sheaf.obj.map f (ν X p q) =
        ν Y (x.torsor.sheaf.obj.map f p) (y.torsor.sheaf.obj.map f q))
    (he : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X), ν X (g • p) q = g • ν X p q)
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X), ν X (g • p) q = ν X p (g • q))
    (hc : ∀ (X : C) (p : x.torsor.sheaf.obj.obj (op X)) (q : y.torsor.sheaf.obj.obj (op X)),
      z.toB X (ν (op X) p q) = x.toB X p + y.toB X q) :
    tensorObj x y ⟶ z where
  toIso := @asIso _ _ _ _ (liftTorsor ν hn he hb) (IsGroupoid.all_isIso _)
  compatible X r := congrArg (fun φ : (tensorTorsor x.torsor y.torsor).sheaf ⟶ _ =>
      φ.hom.app (op X) r)
    (sheaf_hom_ext (f := (liftTorsor ν hn he hb).hom ≫ toBHom z) (g := toBSheaf x y)
      (fun X p q => by
        change z.toB X.unop ((liftTorsor ν hn he hb).hom.hom.app X (μ _ _ p q)) =
          (toBSheaf x y).hom.app (op X.unop) (μ _ _ p q)
        rw [liftTorsor_μ, toBSheaf_μ]
        exact hc X.unop p q))

private theorem liftIso_μ (z : QuotientObject K A B d)
    (ν : ∀ X : Cᵒᵖ, x.torsor.sheaf.obj.obj X → y.torsor.sheaf.obj.obj X → z.torsor.sheaf.obj.obj X)
    (hn : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X),
      z.torsor.sheaf.obj.map f (ν X p q) =
        ν Y (x.torsor.sheaf.obj.map f p) (y.torsor.sheaf.obj.map f q))
    (he : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X), ν X (g • p) q = g • ν X p q)
    (hb : ∀ (X : Cᵒᵖ) (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
      (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X), ν X (g • p) q = ν X p (g • q))
    (hc : ∀ (X : C) (p : x.torsor.sheaf.obj.obj (op X)) (q : y.torsor.sheaf.obj.obj (op X)),
      z.toB X (ν (op X) p q) = x.toB X p + y.toB X q)
    {X : Cᵒᵖ} (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X) :
    (liftIso x y z ν hn he hb hc).toIso.hom.hom.hom.app X (μ _ _ p q) = ν X p q :=
  liftTorsor_μ ν hn he hb p q

variable {x y}

/-- Morphisms of `[B/A]` out of a tensor object agree once they agree on classes. -/
private theorem quot_hom_ext {z : QuotientObject K A B d} {f g : tensorObj x y ⟶ z}
    (h : ∀ (X : Cᵒᵖ) (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X),
      f.toIso.hom.hom.hom.app X (μ _ _ p q) = g.toIso.hom.hom.hom.app X (μ _ _ p q)) : f = g :=
  QuotientIso.ext (Iso.ext (torsor_hom_ext h))

private theorem quot_hom_ext3 {z t : QuotientObject K A B d}
    {f g : tensorObj (tensorObj x y) z ⟶ t}
    (h : ∀ (X : Cᵒᵖ) (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X)
      (r : z.torsor.sheaf.obj.obj X),
      f.toIso.hom.hom.hom.app X (μ (tensorTorsor x.torsor y.torsor) _ (μ _ _ p q) r) =
        g.toIso.hom.hom.hom.app X (μ (tensorTorsor x.torsor y.torsor) _ (μ _ _ p q) r)) :
    f = g := by
  apply quot_hom_ext
  intro X r s
  refine ext_local (P := x.torsor) (Q := y.torsor) (Z := t.torsor.sheaf) r ?_
  intro V φ p q hpq
  erw [← NatTrans.naturality_apply f.toIso.hom.hom.hom,
    ← NatTrans.naturality_apply g.toIso.hom.hom.hom]
  erw [μ_natural, ← hpq]
  exact h _ p q _

private theorem quot_hom_extR3 {z t : QuotientObject K A B d}
    {f g : tensorObj x (tensorObj y z) ⟶ t}
    (h : ∀ (X : Cᵒᵖ) (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X)
      (r : z.torsor.sheaf.obj.obj X),
      f.toIso.hom.hom.hom.app X (μ _ (tensorTorsor y.torsor z.torsor) p (μ _ _ q r)) =
        g.toIso.hom.hom.hom.app X (μ _ (tensorTorsor y.torsor z.torsor) p (μ _ _ q r))) :
    f = g := by
  apply quot_hom_ext
  intro X p s
  refine ext_local (P := y.torsor) (Q := z.torsor) (Z := t.torsor.sheaf) s ?_
  intro V φ q r hqr
  erw [← NatTrans.naturality_apply f.toIso.hom.hom.hom,
    ← NatTrans.naturality_apply g.toIso.hom.hom.hom]
  erw [μ_natural, ← hqr]
  exact h _ _ q r

private theorem quot_hom_ext4 {w z t : QuotientObject K A B d}
    {f g : tensorObj (tensorObj (tensorObj w x) y) z ⟶ t}
    (h : ∀ (X : Cᵒᵖ) (p : w.torsor.sheaf.obj.obj X) (q : x.torsor.sheaf.obj.obj X)
      (r : y.torsor.sheaf.obj.obj X) (s : z.torsor.sheaf.obj.obj X),
      f.toIso.hom.hom.hom.app X (μ (tensorTorsor (tensorTorsor w.torsor x.torsor) y.torsor) _
          (μ (tensorTorsor w.torsor x.torsor) _ (μ _ _ p q) r) s) =
        g.toIso.hom.hom.hom.app X (μ (tensorTorsor (tensorTorsor w.torsor x.torsor) y.torsor) _
          (μ (tensorTorsor w.torsor x.torsor) _ (μ _ _ p q) r) s)) :
    f = g := by
  apply quot_hom_ext3 (x := tensorObj w x)
  intro X r q s
  refine ext_local (P := w.torsor) (Q := x.torsor) (Z := t.torsor.sheaf) r ?_
  intro V φ p p' hpp
  erw [← NatTrans.naturality_apply f.toIso.hom.hom.hom,
    ← NatTrans.naturality_apply g.toIso.hom.hom.hom]
  erw [μ_natural, μ_natural, ← hpp]
  exact h _ p p' _ _

/-- The tensor product of two morphisms: `[p, q] ↦ [f p, g q]`. -/
private def tensorMap {x x' y y' : QuotientObject K A B d} (f : x ⟶ x') (g : y ⟶ y') :
    tensorObj x y ⟶ tensorObj x' y' :=
  liftIso x y (tensorObj x' y')
    (fun X p q => μ _ _ (f.toIso.hom.hom.hom.app X p) (g.toIso.hom.hom.hom.app X q))
    (by
      intro X Y φ p q
      erw [μ_natural, ← NatTrans.naturality_apply f.toIso.hom.hom.hom,
        ← NatTrans.naturality_apply g.toIso.hom.hom.hom])
    (fun X g' p q => (congrArg (fun p' => μ _ _ p' (g.toIso.hom.hom.hom.app X q))
      (f.toIso.hom.map_smul X g' p)).trans (smul_μ g' _ _).symm)
    (by
      intro X g' p q
      rw [f.toIso.hom.map_smul, g.toIso.hom.map_smul, μ_balanced])
    (by
      intro X p q
      exact (tensorObj_toB_μ x' y' _ _).trans (congrArg₂ (· + ·) (f.compatible X p) (g.compatible X q)))

private theorem tensorMap_μ {x x' y y' : QuotientObject K A B d} (f : x ⟶ x') (g : y ⟶ y')
    {X : Cᵒᵖ} (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X) :
    (tensorMap f g).toIso.hom.hom.hom.app X (μ _ _ p q) =
      μ _ _ (f.toIso.hom.hom.hom.app X p) (g.toIso.hom.hom.hom.app X q) :=
  liftIso_μ _ _ _ _ _ _ _ _ p q

variable (x y) in
/-- The braiding `[p, q] ↦ [q, p]`. -/
private def braidHom : tensorObj x y ⟶ tensorObj y x :=
  liftIso x y (tensorObj y x) (fun X p q => μ _ _ q p)
    (fun X Y φ p q => μ_natural φ q p)
    (fun X g p q => (μ_balanced g q p).symm.trans (smul_μ g q p).symm)
    (fun X g p q => (μ_balanced g q p).symm)
    (by
      intro X p q
      exact (tensorObj_toB_μ y x _ _).trans (add_comm _ _))

omit [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] in
private theorem braidHom_μ [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
    {X : Cᵒᵖ} (p : x.torsor.sheaf.obj.obj X)
    (q : y.torsor.sheaf.obj.obj X) :
    (braidHom x y).toIso.hom.hom.hom.app X (μ _ _ p q) = μ _ _ q p :=
  liftIso_μ _ _ _ _ _ _ _ _ p q

variable (K A B d) in
/-- The unit `τ₀`: the trivial torsor with the map `d` to `B`. -/
private def unitObj : QuotientObject K A B d where
  torsor := Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf K).obj A)
  toB X p := d.hom.app (op X) ((abelianSheafToGrpSheafObjEquiv A (op X)).symm p).toAdd
  toB_natural {X Y} f p := by
    obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A (op Y)).surjective p
    change B.obj.map f.op (d.hom.app (op Y) ((abelianSheafToGrpSheafObjEquiv A (op Y)).symm
        (abelianSheafToGrpSheafObjEquiv A (op Y) a)).toAdd) =
      d.hom.app (op X) ((abelianSheafToGrpSheafObjEquiv A (op X)).symm
        (((abelianSheafToGrpSheaf K).obj A).obj.map f.op (abelianSheafToGrpSheafObjEquiv A (op Y) a))).toAdd
    rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    simp only [MulEquiv.symm_apply_apply, toAdd_ofAdd]
    exact (ConcreteCategory.congr_hom (d.hom.naturality f.op) a.toAdd).symm
  equivariant X a p := by
    obtain ⟨c, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A (op X)).surjective p
    change d.hom.app (op X) ((abelianSheafToGrpSheafObjEquiv A (op X)).symm
        (abelianSheafToGrpSheafObjEquiv A (op X) (Multiplicative.ofAdd a) *
          abelianSheafToGrpSheafObjEquiv A (op X) c)).toAdd =
      d.hom.app (op X) a + d.hom.app (op X) ((abelianSheafToGrpSheafObjEquiv A (op X)).symm
        (abelianSheafToGrpSheafObjEquiv A (op X) c)).toAdd
    rw [← map_mul]
    simp only [MulEquiv.symm_apply_apply, toAdd_mul, toAdd_ofAdd, map_add]

variable (x) in
/-- The left unitor `[g, p] ↦ g • p`. -/
private def lunitHom : tensorObj (unitObj K A B d) x ⟶ x :=
  liftIso (unitObj K A B d) x x
    (fun X g p => @HSMul.hSMul (((abelianSheafToGrpSheaf K).obj A).obj.obj X) _ _ _ g p)
    (fun _X _Y φ g p => x.torsor.map_smul φ g p)
    (fun _X h g p => mul_smul h g p)
    (fun X h (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X) p =>
      (congrArg (fun k : ((abelianSheafToGrpSheaf K).obj A).obj.obj X => k • p)
        (grp_mul_comm h g)).trans (mul_smul g h p))
    (fun X g p => toB_smul x X g p)

omit [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] in
private theorem lunitHom_μ
    [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
    {X : Cᵒᵖ} (g : ((abelianSheafToGrpSheaf K).obj A).obj.obj X)
    (p : x.torsor.sheaf.obj.obj X) :
    (lunitHom x).toIso.hom.hom.hom.app X (μ (unitObj K A B d).torsor _ g p) = g • p := by
  unfold lunitHom
  exact liftIso_μ _ _ _ _ _ _ _ _ (show (unitObj K A B d).torsor.sheaf.obj.obj X from g) p

variable (x y) in
/-- The rebracketing map `(r, [p, q]) ↦ [p, [q, r]]` from `z × (x ⊗ y)` to `x ⊗ (y ⊗ z)`. -/
private def assocPre (z : QuotientObject K A B d) :
    z.torsor.sheaf.obj ⊗ (tensorTorsor x.torsor y.torsor).sheaf.obj ⟶
      (tensorTorsor x.torsor (tensorTorsor y.torsor z.torsor)).sheaf.obj :=
  lift3 (P := x.torsor) (Q := y.torsor) (R := z.torsor) _
    (fun X p q r => μ _ _ p (μ _ _ q r))
    (fun X Y f p q r => by rw [μ_natural, μ_natural])
    (fun X g p q r => by rw [μ_balanced, smul_μ])

private theorem assocPre_μ (z : QuotientObject K A B d) {X : Cᵒᵖ}
    (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X) (r : z.torsor.sheaf.obj.obj X) :
    (assocPre x y z).app X (r, μ _ _ p q) = μ _ _ p (μ _ _ q r) := by
  unfold assocPre
  exact lift3_μ _ _ _ _ p q r

private theorem assocPre_natural (x y z : QuotientObject K A B d) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (r : z.torsor.sheaf.obj.obj X) (s : (tensorTorsor x.torsor y.torsor).sheaf.obj.obj X) :
    (tensorTorsor x.torsor (tensorTorsor y.torsor z.torsor)).sheaf.obj.map f
        ((assocPre x y z).app X (r, s)) =
      (assocPre x y z).app Y (z.torsor.sheaf.obj.map f r,
        (tensorTorsor x.torsor y.torsor).sheaf.obj.map f s) :=
  (NatTrans.naturality_apply (assocPre x y z) f
    (show (z.torsor.sheaf.obj ⊗ (tensorTorsor x.torsor y.torsor).sheaf.obj).obj X from (r, s))).symm

variable (x y) in
/-- The associator `[[p, q], r] ↦ [p, [q, r]]`. -/
private def assocHom (z : QuotientObject K A B d) :
    tensorObj (tensorObj x y) z ⟶ tensorObj x (tensorObj y z) :=
  liftIso (tensorObj x y) z (tensorObj x (tensorObj y z))
    (fun X s r => (assocPre x y z).app X (r, s))
    (fun X Y f s r => assocPre_natural x y z f r s)
    (by
      intro X g s r
      refine ext_local (P := x.torsor) (Q := y.torsor)
        (Z := (tensorTorsor x.torsor (tensorTorsor y.torsor z.torsor)).sheaf) s ?_
      intro V φ p q hpq
      erw [assocPre_natural, (tensorTorsor x.torsor y.torsor).map_smul, ← hpq, smul_μ,
        assocPre_μ, (tensorTorsor x.torsor (tensorTorsor y.torsor z.torsor)).map_smul,
        assocPre_natural, ← hpq, assocPre_μ, smul_μ])
    (by
      intro X g s r
      refine ext_local (P := x.torsor) (Q := y.torsor)
        (Z := (tensorTorsor x.torsor (tensorTorsor y.torsor z.torsor)).sheaf) s ?_
      intro V φ p q hpq
      erw [assocPre_natural, (tensorTorsor x.torsor y.torsor).map_smul, ← hpq, smul_μ,
        assocPre_μ, assocPre_natural, ← hpq, assocPre_μ, z.torsor.map_smul, μ_balanced, smul_μ,
        μ_balanced])
    (by
      intro X s r
      refine ext_local (P := x.torsor) (Q := y.torsor)
        (Z := (sheafCompose K (forget AddCommGrpCat.{w})).obj B) s ?_
      intro V φ p q hpq
      change B.obj.map φ.op ((tensorObj x (tensorObj y z)).toB X ((assocPre x y z).app (op X) (r, s))) =
        B.obj.map φ.op (@HAdd.hAdd (B.obj.obj (op X)) (B.obj.obj (op X)) (B.obj.obj (op X)) _
          ((tensorObj x y).toB X s) (z.toB X r))
      erw [(tensorObj x (tensorObj y z)).toB_natural, assocPre_natural, ← hpq, assocPre_μ,
        tensorObj_toB_μ, tensorObj_toB_μ, map_add, (tensorObj x y).toB_natural, z.toB_natural, ← hpq,
        tensorObj_toB_μ, add_assoc])

private theorem assocHom_μ (z : QuotientObject K A B d) {X : Cᵒᵖ}
    (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X) (r : z.torsor.sheaf.obj.obj X) :
    (assocHom x y z).toIso.hom.hom.hom.app X (μ (tensorTorsor x.torsor y.torsor) _ (μ _ _ p q) r) =
      μ _ (tensorTorsor y.torsor z.torsor) p (μ _ _ q r) := by
  unfold assocHom
  exact (liftIso_μ _ _ _ _ _ _ _ _ _ r).trans (assocPre_μ z p q r)



variable (K A B d) in
/-- The data of the monoidal structure: contracted product, unit `τ₀`, associator, unitors. -/
@[instance_reducible]
private def monoidalStruct : MonoidalCategoryStruct (QuotientObject K A B d) where
  tensorObj := tensorObj
  whiskerLeft x _ _ f := tensorMap (𝟙 x) f
  whiskerRight f y := tensorMap f (𝟙 y)
  tensorHom := tensorMap
  tensorUnit := unitObj K A B d
  associator x y z := asIso (assocHom x y z)
  leftUnitor x := asIso (lunitHom x)
  rightUnitor x := asIso (braidHom x (unitObj K A B d)) ≪≫ asIso (lunitHom x)

variable (K A B d) in
/-- The contracted product makes `[B/A]` a monoidal category. -/
@[instance_reducible]
private def monoidal : MonoidalCategory (QuotientObject K A B d) :=
  letI := monoidalStruct K A B d
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := by
      intro x y
      change tensorMap (𝟙 x) (𝟙 y) = 𝟙 (tensorObj x y)
      apply quot_hom_ext
      intro X p q
      exact tensorMap_μ (𝟙 x) (𝟙 y) p q)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensorHom_comp_tensorHom := by
      intro x x' x'' y y' y'' f g f' g'
      change tensorMap f g ≫ tensorMap f' g' = tensorMap (f ≫ f') (g ≫ g')
      apply quot_hom_ext
      intro X p q
      exact (congrArg (fun t => (tensorMap f' g').toIso.hom.hom.hom.app X t)
        (tensorMap_μ f g p q)).trans
          ((tensorMap_μ f' g' _ _).trans (tensorMap_μ (f ≫ f') (g ≫ g') p q).symm))
    (associator_naturality := by
      intro x y z x' y' z' f g h
      change tensorMap (tensorMap f g) h ≫ assocHom x' y' z' =
        assocHom x y z ≫ tensorMap f (tensorMap g h)
      apply quot_hom_ext3
      intro X p q r
      exact ((congrArg (fun t => (assocHom x' y' z').toIso.hom.hom.hom.app X t)
          ((tensorMap_μ (tensorMap f g) h (μ _ _ p q) r).trans
            (congrArg (fun t => μ _ _ t (h.toIso.hom.hom.hom.app X r))
              (tensorMap_μ f g p q)))).trans
          (assocHom_μ z' _ _ _)).trans
        (((congrArg (fun t => (tensorMap f (tensorMap g h)).toIso.hom.hom.hom.app X t)
          (assocHom_μ z p q r)).trans
          ((tensorMap_μ f (tensorMap g h) p (μ _ _ q r)).trans
            (congrArg (μ _ _ (f.toIso.hom.hom.hom.app X p)) (tensorMap_μ g h q r)))).symm))
    (leftUnitor_naturality := by
      intro x y f
      change tensorMap (𝟙 (unitObj K A B d)) f ≫ lunitHom y = lunitHom x ≫ f
      apply quot_hom_ext
      intro X g q
      exact ((congrArg (fun t => (lunitHom y).toIso.hom.hom.hom.app X t)
          (tensorMap_μ (𝟙 _) f g q)).trans (lunitHom_μ g _)).trans
        ((congrArg (fun t => f.toIso.hom.hom.hom.app X t) (lunitHom_μ g q)).trans
          (f.toIso.hom.map_smul X g q)).symm)
    (rightUnitor_naturality := by
      intro x y f
      change tensorMap f (𝟙 (unitObj K A B d)) ≫ (braidHom y _ ≫ lunitHom y) =
        (braidHom x _ ≫ lunitHom x) ≫ f
      apply quot_hom_ext
      intro X p g
      exact ((congrArg (fun t => (lunitHom y).toIso.hom.hom.hom.app X
          ((braidHom y _).toIso.hom.hom.hom.app X t)) (tensorMap_μ f (𝟙 _) p g)).trans
          ((congrArg (fun t => (lunitHom y).toIso.hom.hom.hom.app X t) (braidHom_μ _ g)).trans
            (lunitHom_μ g _))).trans
        ((congrArg (fun t => f.toIso.hom.hom.hom.app X ((lunitHom x).toIso.hom.hom.hom.app X t))
          (braidHom_μ p g)).trans
          ((congrArg (fun t => f.toIso.hom.hom.hom.app X t) (lunitHom_μ g p)).trans
            (f.toIso.hom.map_smul X g p))).symm)
    (pentagon := by
      intro w x y z
      change tensorMap (assocHom w x y) (𝟙 z) ≫ assocHom w (tensorObj x y) z ≫
          tensorMap (𝟙 w) (assocHom x y z) =
        assocHom (tensorObj w x) y z ≫ assocHom w x (tensorObj y z)
      apply quot_hom_ext4
      intro X p q r s
      have e1 := tensorMap_μ (assocHom w x y) (𝟙 z) (μ _ _ (μ _ _ p q) r) s
      have e2 := assocHom_μ (x := w) (y := x) y p q r
      have e3 := assocHom_μ (x := w) (y := tensorObj x y) z p (μ _ _ q r) s
      have e4 := tensorMap_μ (𝟙 w) (assocHom x y z) p (μ _ _ (μ _ _ q r) s)
      have e5 := assocHom_μ (x := x) (y := y) z q r s
      have e6 := assocHom_μ (x := tensorObj w x) (y := y) z (μ _ _ p q) r s
      have e7 := assocHom_μ (x := w) (y := x) (tensorObj y z) p q (μ _ _ r s)
      exact ((congrArg (fun t => (tensorMap (𝟙 w) (assocHom x y z)).toIso.hom.hom.hom.app X t)
          ((congrArg (fun t => (assocHom w (tensorObj x y) z).toIso.hom.hom.hom.app X t)
            (e1.trans (congrArg (fun t => μ _ _ t s) e2))).trans e3)).trans
          (e4.trans (congrArg (μ _ _ p) e5))).trans
        ((congrArg (fun t => (assocHom w x (tensorObj y z)).toIso.hom.hom.hom.app X t) e6).trans
          e7).symm)
    (triangle := by
      intro x y
      change assocHom x (unitObj K A B d) y ≫ tensorMap (𝟙 x) (lunitHom y) =
        tensorMap (braidHom x _ ≫ lunitHom x) (𝟙 y)
      apply quot_hom_ext3
      intro X p g r
      exact ((congrArg (fun t => (tensorMap (𝟙 x) (lunitHom y)).toIso.hom.hom.hom.app X t)
          (assocHom_μ y p g r)).trans
          ((tensorMap_μ _ _ p _).trans (congrArg (μ _ _ p) (lunitHom_μ g r)))).trans
        (((tensorMap_μ (braidHom x _ ≫ lunitHom x) (𝟙 y) (μ _ _ p g) r).trans (congrArg (fun t => μ _ _ t r)
          ((congrArg (fun t => (lunitHom x).toIso.hom.hom.hom.app X t) (braidHom_μ p g)).trans
            (lunitHom_μ g p)))).trans (μ_balanced g p r)).symm)

/-- The inverse associator from `x tensor (y tensor z)` to `(x tensor y) tensor z`
sends `μ(p, μ(q, r))` to `μ(μ(p, q), r)`. -/
private theorem assocInv_μ (x y z : QuotientObject K A B d) {X : Cᵒᵖ}
    (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X) (r : z.torsor.sheaf.obj.obj X) :
    (inv (assocHom x y z)).toIso.hom.hom.hom.app X (μ _ (tensorTorsor y.torsor z.torsor) p (μ _ _ q r)) =
      μ (tensorTorsor x.torsor y.torsor) _ (μ _ _ p q) r :=
  (congrArg (fun t => (inv (assocHom x y z)).toIso.hom.hom.hom.app X t)
    (assocHom_μ z p q r)).symm.trans
    (congrArg (fun k => k.toIso.hom.hom.hom.app X (μ (tensorTorsor x.torsor y.torsor) _ (μ _ _ p q) r))
      (IsIso.hom_inv_id (assocHom x y z)))

variable (K A B d) in
/-- The swap `[p, q] ↦ [q, p]` makes the contracted product symmetric. -/
@[instance_reducible]
private def symmetric : letI := monoidal K A B d; SymmetricCategory (QuotientObject K A B d) :=
  letI := monoidal K A B d
  { braiding := fun x y => @asIso _ _ _ _ (braidHom x y) (IsIso.of_groupoid (braidHom x y))
    braiding_naturality_right := by
      intro x y z f
      change tensorMap (𝟙 x) f ≫ braidHom x z = braidHom x y ≫ tensorMap f (𝟙 x)
      apply quot_hom_ext
      intro X p q
      exact ((congrArg (fun t => (braidHom x z).toIso.hom.hom.hom.app X t)
          (tensorMap_μ (𝟙 x) f p q)).trans (braidHom_μ _ _)).trans
        ((congrArg (fun t => (tensorMap f (𝟙 x)).toIso.hom.hom.hom.app X t)
          (braidHom_μ p q)).trans (tensorMap_μ f (𝟙 x) q p)).symm
    braiding_naturality_left := by
      intro x y f z
      change tensorMap f (𝟙 z) ≫ braidHom y z = braidHom x z ≫ tensorMap (𝟙 z) f
      apply quot_hom_ext
      intro X p q
      exact ((congrArg (fun t => (braidHom y z).toIso.hom.hom.hom.app X t)
          (tensorMap_μ f (𝟙 z) p q)).trans (braidHom_μ _ _)).trans
        ((congrArg (fun t => (tensorMap (𝟙 z) f).toIso.hom.hom.hom.app X t)
          (braidHom_μ p q)).trans (tensorMap_μ (𝟙 z) f q p)).symm
    hexagon_forward := by
      intro x y z
      change assocHom x y z ≫ braidHom x (tensorObj y z) ≫ assocHom y z x =
        tensorMap (braidHom x y) (𝟙 z) ≫ assocHom y x z ≫ tensorMap (𝟙 y) (braidHom x z)
      apply quot_hom_ext3
      intro X p q r
      exact ((congrArg (fun t => (assocHom y z x).toIso.hom.hom.hom.app X
          ((braidHom x (tensorObj y z)).toIso.hom.hom.hom.app X t)) (assocHom_μ z p q r)).trans
          ((congrArg (fun t => (assocHom y z x).toIso.hom.hom.hom.app X t) (braidHom_μ _ _)).trans
            (assocHom_μ x q r p))).trans
        ((congrArg (fun t => (tensorMap (𝟙 y) (braidHom x z)).toIso.hom.hom.hom.app X
          ((assocHom y x z).toIso.hom.hom.hom.app X t))
          ((tensorMap_μ (braidHom x y) (𝟙 z) (μ _ _ p q) r).trans
            (congrArg (fun t => μ _ _ t r) (braidHom_μ p q)))).trans
          ((congrArg (fun t => (tensorMap (𝟙 y) (braidHom x z)).toIso.hom.hom.hom.app X t)
            (assocHom_μ z q p r)).trans
            ((tensorMap_μ (𝟙 y) (braidHom x z) q (μ _ _ p r)).trans
              (congrArg (μ _ _ q) (braidHom_μ p r))))).symm
    hexagon_reverse := by
      intro x y z
      change inv (assocHom x y z) ≫ braidHom (tensorObj x y) z ≫ inv (assocHom z x y) =
        tensorMap (𝟙 x) (braidHom y z) ≫ inv (assocHom x z y) ≫ tensorMap (braidHom x z) (𝟙 y)
      apply quot_hom_extR3
      intro X p q r
      exact ((congrArg (fun t => (inv (assocHom z x y)).toIso.hom.hom.hom.app X
          ((braidHom (tensorObj x y) z).toIso.hom.hom.hom.app X t)) (assocInv_μ x y z p q r)).trans
          ((congrArg (fun t => (inv (assocHom z x y)).toIso.hom.hom.hom.app X t)
            (braidHom_μ _ _)).trans (assocInv_μ z x y r p q))).trans
        ((congrArg (fun t => (tensorMap (braidHom x z) (𝟙 y)).toIso.hom.hom.hom.app X
          ((inv (assocHom x z y)).toIso.hom.hom.hom.app X t))
          ((tensorMap_μ (𝟙 x) (braidHom y z) p (μ _ _ q r)).trans
            (congrArg (μ _ _ p) (braidHom_μ q r)))).trans
          ((congrArg (fun t => (tensorMap (braidHom x z) (𝟙 y)).toIso.hom.hom.hom.app X t)
            (assocInv_μ x z y p r q)).trans
            ((tensorMap_μ (braidHom x z) (𝟙 y) (μ _ _ p r) q).trans
              (congrArg (fun t => μ _ _ t q) (braidHom_μ p r))))).symm
    symmetry := by
      intro x y
      change braidHom x y ≫ braidHom y x = 𝟙 (tensorObj x y)
      apply quot_hom_ext
      intro X p q
      exact (congrArg (fun t => (braidHom y x).toIso.hom.hom.hom.app X t)
        (braidHom_μ p q)).trans (braidHom_μ q p) }

end ContractedProduct

end HodgeAtoms.Stack

end

end

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite MonoidalCategory

/-- The contracted-product monoidal structure on `[B/A]` for a site `K`, under a
public name, so that other files use this concrete construction directly. -/
@[instance_reducible]
noncomputable def contractedProductMonoidal {C : Type u} [Category.{v} C]
    (K : GrothendieckTopology C) (A B : Sheaf K AddCommGrpCat.{w}) (d : A ⟶ B)
    [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] :
    MonoidalCategory (QuotientObject K A B d) :=
  ContractedProduct.monoidal K A B d

/-- The contracted-product symmetric structure on `[B/A]` for a site `K`, for
`contractedProductMonoidal`. -/
@[instance_reducible]
noncomputable def contractedProductSymmetric {C : Type u} [Category.{v} C]
    (K : GrothendieckTopology C) (A B : Sheaf K AddCommGrpCat.{w}) (d : A ⟶ B)
    [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] :
    letI := contractedProductMonoidal K A B d;
      SymmetricCategory (QuotientObject K A B d) :=
  ContractedProduct.symmetric K A B d

/-- The contracted-product section map `μ(p, q) = [p, q]` for objects of `[B/A]`
on a site `K`, typed against `contractedProductMonoidal`. -/
noncomputable def contractedProductSection {C : Type u} [Category.{v} C]
    {K : GrothendieckTopology C} {A B : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B}
    [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
    (x y : QuotientObject K A B d) (X : Cᵒᵖ)
    (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X) :
    letI := contractedProductMonoidal K A B d;
      (x ⊗ y).torsor.sheaf.obj.obj X :=
  ContractedProduct.μ x.torsor y.torsor p q

end HodgeAtoms.Stack

end

@[expose] public section

noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite MonoidalCategory

open ContractedProduct in
/-- The contracted-product laws for the concrete slice data
`contractedProductMonoidal`, `contractedProductSymmetric` and
`contractedProductSection` on `[B/A](U)`: naturality and balance of the section
map, descent of the sum of the maps to `B`, the unitor formulas at the zero
section of the unit, compatibility with the associator, the braiding and the
tensor of morphisms, and the universal property for natural balanced families. -/
theorem contractedProductSliceLaws {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)] :
    letI := contractedProductMonoidal (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d)
    letI := contractedProductSymmetric (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d)
    ((∀ (x y : sliceQuotientObjects J A B d U) {W W' : Over U} (h : W' ⟶ W)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).torsor.sheaf.obj.map h.op (contractedProductSection x y (op W) p q) =
        contractedProductSection x y (op W') (x.torsor.sheaf.obj.map h.op p)
          (y.torsor.sheaf.obj.map h.op q)) ∧
    (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (a : (A.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      contractedProductSection x y (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
          contractedProductSection x y (op W) p q ∧
      contractedProductSection x y (op W) p
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q) =
        abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) •
          contractedProductSection x y (op W) p q) ∧
    (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (x ⊗ y).toB W (contractedProductSection x y (op W) p q) =
        (x.toB W p : ((B.over U).obj.obj (op W) : Type w)) + y.toB W q) ∧
    (∃ e : QuotientObject.Trivialization J A B d U
        (𝟙_ (sliceQuotientObjects J A B d U)) 0,
      ∀ (x : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)),
        (λ_ x).hom.toIso.hom.hom.hom.app (op W)
            (contractedProductSection _ x (op W) (e.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
                (Multiplicative.ofAdd 0))) p) = p ∧
          (ρ_ x).hom.toIso.hom.hom.hom.app (op W)
            (contractedProductSection x _ (op W) p (e.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
                (Multiplicative.ofAdd 0)))) = p) ∧
    (∀ (x y z : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
        (r : z.torsor.sheaf.obj.obj (op W)),
      (α_ x y z).hom.toIso.hom.hom.hom.app (op W)
          (contractedProductSection (x ⊗ y) z (op W)
            (contractedProductSection x y (op W) p q) r) =
        contractedProductSection x (y ⊗ z) (op W) p (contractedProductSection y z (op W) q r)) ∧
    (∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      (β_ x y).hom.toIso.hom.hom.hom.app (op W)
        (contractedProductSection x y (op W) p q) =
        contractedProductSection y x (op W) q p)) ∧
   (∀ (x y : sliceQuotientObjects J A B d U)
       (T : Sheaf (J.over U) (Type w))
       (ν : ∀ W : Over U,
         x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
           T.obj.obj (op W)),
    (∀ {W W' : Over U} (hW : W' ⟶ W)
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      T.obj.map hW.op (ν W p q) =
        ν W' (x.torsor.sheaf.obj.map hW.op p) (y.torsor.sheaf.obj.map hW.op q)) →
    (∀ (W : Over U) (a : (A.over U).obj.obj (op W))
        (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      ν W (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • p)
          q =
        ν W p
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) • q)) →
    ∃! φ : (x ⊗ y).torsor.sheaf ⟶ T,
      ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        φ.hom.app (op W) (contractedProductSection x y (op W) p q) = ν W p q) ∧
   (∀ {x x' y y' : sliceQuotientObjects J A B d U} (φ : x ⟶ x') (ψ : y ⟶ y')
       (W : Over U) (p : x.torsor.sheaf.obj.obj (op W))
       (q : y.torsor.sheaf.obj.obj (op W)),
     (φ ⊗ₘ ψ).toIso.hom.hom.hom.app (op W) (contractedProductSection x y (op W) p q) =
       contractedProductSection x' y' (op W) (φ.toIso.hom.hom.hom.app (op W) p)
         (ψ.toIso.hom.hom.hom.app (op W) q)) := by
  let dU := (J.overPullback AddCommGrpCat U).map d
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y W W' h p q
    exact μ_natural h.op p q
  · intro x y W a p q
    exact ⟨(smul_μ _ p q).symm, (μ_balanced _ p q).symm.trans (smul_μ _ p q).symm⟩
  · intro x y W p q
    exact tensorObj_toB_μ x y p q
  · refine ⟨⟨Iso.refl _, fun W c => ?_⟩, fun x W p => ⟨?_, ?_⟩⟩
    · change dU.hom.app (op W) ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c))).toAdd = _
      rw [MulEquiv.symm_apply_apply, toAdd_ofAdd, map_zero, add_zero]
    · refine (lunitHom_μ _ p).trans ?_
      change abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0) • p = p
      rw [ofAdd_zero, map_one, one_smul]
    · refine ((congrArg (fun t => (lunitHom x).toIso.hom.hom.hom.app (op W) t)
        (braidHom_μ p _)).trans (lunitHom_μ _ p)).trans ?_
      change abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0) • p = p
      rw [ofAdd_zero, map_one, one_smul]
  · intro x y z W p q r
    exact assocHom_μ z p q r
  · intro x y W p q
    exact braidHom_μ p q
  · intro x y T ν hn hb
    have hn' : ∀ (X Y : (Over U)ᵒᵖ) (f : X ⟶ Y) (p : x.torsor.sheaf.obj.obj X)
        (q : y.torsor.sheaf.obj.obj X), T.obj.map f (ν X.unop p q) =
          ν Y.unop (x.torsor.sheaf.obj.map f p) (y.torsor.sheaf.obj.map f q) :=
      fun X Y f p q => hn f.unop p q
    have hb' : ∀ (X : (Over U)ᵒᵖ)
        (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj X)
        (p : x.torsor.sheaf.obj.obj X) (q : y.torsor.sheaf.obj.obj X),
        ν X.unop (g • p) q = ν X.unop p (g • q) := by
      intro X g p q
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) X).surjective g
      simpa only [ofAdd_toAdd] using hb X.unop a.toAdd p q
    refine ⟨liftSheaf T (fun X p q => ν X.unop p q) hn' hb',
      fun W p q => liftSheaf_μ T _ hn' hb' p q, fun φ hφ => ?_⟩
    exact sheaf_hom_ext (fun X p q => (hφ X.unop p q).trans (liftSheaf_μ T _ hn' hb' p q).symm)
  · intro x x' y y' f g W p q
    exact tensorMap_μ f g p q

open ContractedProduct in
/-- On the slice site over `U`, assume sheafification for sets in the universe of `A` and `B`,
with locally bijective maps as the maps it inverts. The groupoid `[B/A](U)` then carries a
symmetric monoidal structure. Its tensor uses the sheafification of the presheaf quotient
by `(a • p, q) ∼ (p, a • q)`, and `μ` sends a pair to its image under the quotient and
sheafification maps. The action can be taken on either factor, and the sum of the maps to
`B` descends along `μ`. The formula for each unitor uses the zero section of the trivial
unit torsor. Rebracketing, swapping, and applying a morphism to each entry give the
associator, braiding, and tensor of morphisms on representatives. The presheaf quotient
and the sheafification adjunction give the universal property for natural balanced
families into sheaves of sets in the same universe. -/
@[blueprint "def.stack_layer.users.normal_cone.slice_monoidal_contracted_product"]
theorem sliceMonoidalContractedProduct {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)] :
    ∃ (M : MonoidalCategory (sliceQuotientObjects J A B d U)),
      ∃ (S : letI := M; SymmetricCategory (sliceQuotientObjects J A B d U)),
        ∃ (μ : letI := M; ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U),
          x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
            (x ⊗ y).torsor.sheaf.obj.obj (op W)),
          SliceContractedProductLaws J A B d U M S μ :=
  ⟨contractedProductMonoidal (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d),
    contractedProductSymmetric (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d),
    fun x y W p q => contractedProductSection x y (op W) p q,
    contractedProductSliceLaws J A B d U⟩

end HodgeAtoms.Stack

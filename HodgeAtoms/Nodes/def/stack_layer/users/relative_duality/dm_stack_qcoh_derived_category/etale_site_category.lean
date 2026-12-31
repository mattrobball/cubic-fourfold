module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-!
# The category of algebraic-space charts of a stack (the small étale site)

Split out of `dm_stack_qcoh_derived_category.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism `φ : V' ⟶ V` of algebraic spaces is étale: the induced morphism of stacks
`h_φ : h_{V'} ⟶ h_V` is representable by algebraic spaces whose projections are étale on an
étale presentation. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom", no_expose]
def IsEtaleSpaceHom {V' V : AlgSpace.{u}} (φ : V' ⟶ V) : Prop :=
  IsRepresentableWith (HoldsViaSome @Etale)
    (show StackInGroupoids.Hom (ofAlgSpace V') (ofAlgSpace V) from
      CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom)

/-- An algebraic-space chart `(V, v)` of `X` is a representable map `h_V ⟶ X` whose
projections satisfy the scheme morphism property `P` on an étale presentation.
The default is the small étale site. Smooth charts give the lisse-étale site.
The predicate type is explicit so typeclass synthesis can match both chart properties. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.algebraic_space_etale_object"]
structure AlgebraicSpaceEtaleObject (X : SchPseudofunctor.{u})
    (P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop := @Etale) where
  /-- The algebraic space. -/
  V : AlgSpace.{u}
  /-- The morphism from the stack of `V` to `X`. -/
  v : (ofAlgSpace V).toSchPseudofunctor.StrongTrans X
  /-- The morphism `v` is representable with chart property `P`. -/
  isEtale : IsRepresentableWith (HoldsViaSome P) v

/-- A morphism `(V', v') → (V, v)` of algebraic-space charts of `X`: a morphism `φ : V' → V` of
algebraic spaces and an invertible modification `iso : v' ≅ v ∘ φ` between strong
transformations. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom"]
structure EtaleSiteHom {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U V : AlgebraicSpaceEtaleObject X P) where
  /-- The underlying morphism of algebraic spaces. -/
  φ : U.V ⟶ V.V
  /-- The invertible modification `v' ≅ v ∘ φ`. -/
  iso : @Iso ((ofAlgSpace U.V).toSchPseudofunctor ⟶ X) _ U.v
    (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom ≫
      (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X))

/-- The pointwise isomorphism `v'_T(x) ≅ v_T(φ_T(x))` extracted from the invertible modification
of a morphism of algebraic-space charts. -/
def EtaleSiteHom.α {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V : AlgebraicSpaceEtaleObject X P} (f : EtaleSiteHom U V)
    (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
      (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (f.φ.hom.app T x))) :=
  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso ⟨T⟩)).app (ULift.up (Discrete.mk x))

/-- The pointwise naturality identity for `EtaleSiteHom.α`, derived from the modification
naturality of `EtaleSiteHom.iso`. -/
theorem EtaleSiteHom.α_naturality {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V : AlgebraicSpaceEtaleObject X P} (f : EtaleSiteHom U V)
    {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : U.V.obj.obj T) :
    (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (X.map u.toLoc).toFunctor.map (f.α T x).hom =
      (f.α T' (U.V.obj.map u x)).hom ≫
        (V.v.app ⟨T'⟩).toFunctor.map
          (⟨by exact NatTrans.naturality_apply f.φ.hom u x⟩ :
            (ULift.up (Discrete.mk (f.φ.hom.app T' (U.V.obj.map u x)))) ⟶
              (ULift.up (Discrete.mk (V.V.obj.map u (f.φ.hom.app T x))))) ≫
        (V.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (f.φ.hom.app T x))) := by
  have hα : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
      (f.α T x).hom = (f.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := fun T x =>
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom f.iso ⟨T⟩)
  have h := congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
    (f.iso.hom.as.naturality u.toLoc).symm
  change (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
      (X.map u.toLoc).toFunctor.map
        ((f.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) =
    (f.iso.hom.as.app ⟨T'⟩).toNatTrans.app (ULift.up (Discrete.mk (U.V.obj.map u x))) ≫
      ((CategoryTheory.Pseudofunctor.ofPresheafMap f.φ.hom ≫
        (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X) : (ofAlgSpace U.V).toSchPseudofunctor ⟶ X).naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk x)) at h
  rw [← hα T x, ← hα T' (U.V.obj.map u x)] at h
  refine h.trans ?_
  congr 1
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

/-- Construct a morphism of algebraic-space charts from a morphism of algebraic spaces,
pointwise isomorphisms `α_{T, x}`, and their naturality condition. -/
def EtaleSiteHom.ofComponents {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V : AlgebraicSpaceEtaleObject X P}
    (φ : U.V ⟶ V.V)
    (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
      (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
    (α_naturality : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : U.V.obj.obj T),
      (U.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.map u.toLoc).toFunctor.map (α T x).hom =
        (α T' (U.V.obj.map u x)).hom ≫
          (V.v.app ⟨T'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply φ.hom u x⟩ :
              (ULift.up (Discrete.mk (φ.hom.app T' (U.V.obj.map u x)))) ⟶
                (ULift.up (Discrete.mk (V.V.obj.map u (φ.hom.app T x))))) ≫
          (V.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.hom.app T x)))) :
    EtaleSiteHom U V where
  φ := φ
  iso := Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (fun x => α T.as x.down.as)
      (fun {x y} h => by
        cases x with | up x =>
        cases y with | up y =>
        cases x with | mk x =>
        cases y with | mk y =>
        have hxy : x = y := Discrete.eq_of_hom h
        subst hxy
        have h1 : h = 𝟙 _ := rfl
        rw [h1]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id])))
    (fun {T T'} u => by
      apply Cat.Hom₂.ext
      ext x
      cases x with | up x =>
      cases x with | mk x =>
      change (α T'.as (U.V.obj.map u.as x)).hom ≫
          ((CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom ≫
            (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶ X) : (ofAlgSpace U.V).toSchPseudofunctor ⟶ X).naturality u).hom.toNatTrans.app
            (ULift.up (Discrete.mk x)) =
        (U.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.map u).toFunctor.map (α T.as x).hom
      refine Eq.trans ?_ (α_naturality u.as x).symm
      congr 1
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
      rfl)

/-- Extensionality for `EtaleSiteHom`: two morphisms are equal if their algebraic-space maps
are equal and their pointwise isomorphisms `α` are heterogeneously equal. -/
theorem EtaleSiteHom.ext_α {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {U V : AlgebraicSpaceEtaleObject X P} {f g : EtaleSiteHom U V}
    (hφ : f.φ = g.φ)
    (hα : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T), (f.α T x).hom ≍ (g.α T x).hom) :
    f = g := by
  cases f with | mk φ₁ iso₁ =>
  cases g with | mk φ₂ iso₂ =>
  dsimp at hφ
  subst hφ
  congr 1
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  ext x
  cases x with | up x =>
  cases x with | mk x =>
  have h1 : (EtaleSiteHom.α ⟨φ₁, iso₁⟩ T.as x).hom =
      (iso₁.hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk x)) :=
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom iso₁ T)
  have h2 : (EtaleSiteHom.α ⟨φ₁, iso₂⟩ T.as x).hom =
      (iso₂.hom.as.app T).toNatTrans.app (ULift.up (Discrete.mk x)) :=
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom iso₂ T)
  exact h1.symm.trans ((eq_of_heq (hα T.as x)).trans h2)

/-- The category of charts of `X` with property `P`: identities are `(id, id)`, and `(ψ, β) ∘ (φ, α) = (ψ ∘ φ, βφ ∘ α)`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category"]
instance etaleSiteCategory (X : SchPseudofunctor.{u}) {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop} :
    Category.{u + 1} (AlgebraicSpaceEtaleObject X P) := by
  have α_ofComponents {U V : AlgebraicSpaceEtaleObject X P} (φ : U.V ⟶ V.V)
      (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
        (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
      (naturality : _) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
      (EtaleSiteHom.ofComponents φ α naturality).α T x = α T x := by
    apply Iso.ext
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α naturality).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) = (α T x).hom
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  exact {
    Hom := EtaleSiteHom
    id U := EtaleSiteHom.ofComponents (𝟙 U.V) (fun _ _ => Iso.refl _) (fun {_ T'} u x => by
      have e : ∀ (a : U.V.obj.obj T') (p : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
          (U.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
        fun _ _ => CategoryTheory.Functor.map_id _ _
      rw [e]
      simp only [Iso.refl_hom]
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp,
        Category.id_comp]
      rfl)
    comp {U V W} f g := EtaleSiteHom.ofComponents (f.φ ≫ g.φ)
      (fun T x => f.α T x ≪≫ g.α T (f.φ.hom.app T x)) (fun {T T'} u x => by
        have e : ∀ (a : V.V.obj.obj T') (p : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
            (V.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
          fun _ _ => CategoryTheory.Functor.map_id _ _
        have e' : ∀ (a : W.V.obj.obj T') (p : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
            (W.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
          fun _ _ => CategoryTheory.Functor.map_id _ _
        have key : ∀ (a b : V.V.obj.obj T') (h : a = b),
            (V.v.app ⟨T'⟩).toFunctor.map
                (⟨h⟩ : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk b))) ≫ (g.α T' b).hom =
              (g.α T' a).hom ≫ (W.v.app ⟨T'⟩).toFunctor.map
                (⟨by subst h; rfl⟩ : (ULift.up (Discrete.mk (g.φ.hom.app T' a))) ⟶
                  (ULift.up (Discrete.mk (g.φ.hom.app T' b)))) := by
          rintro a b rfl
          rw [e, e']
          simp
        simp only [Iso.trans_hom, Functor.map_comp]
        erw [reassoc_of% (f.α_naturality u x), Category.assoc, Category.assoc,
          g.α_naturality u (f.φ.hom.app T x)]
        erw [Category.assoc]
        congr 1
        erw [reassoc_of% (key _ _ _), ← Functor.map_comp_assoc]
        rfl)
    id_comp f := EtaleSiteHom.ext_α (Category.id_comp _) (fun T x => by
      simpa only [α_ofComponents, Iso.trans_hom, Iso.refl_hom] using!
        heq_of_eq (Category.id_comp (f.α T x).hom))
    comp_id f := EtaleSiteHom.ext_α (Category.comp_id _) (fun T x => by
      simpa only [α_ofComponents, Iso.trans_hom, Iso.refl_hom] using!
        heq_of_eq (Category.comp_id (f.α T x).hom))
    assoc f g h := EtaleSiteHom.ext_α (Category.assoc _ _ _) (fun T x => by
      simpa only [α_ofComponents, Iso.trans_hom] using!
        heq_of_eq (Category.assoc (f.α T x).hom (g.α T (f.φ.hom.app T x)).hom
          (h.α T (g.φ.hom.app T (f.φ.hom.app T x))).hom)) }

end HodgeAtoms.Stack

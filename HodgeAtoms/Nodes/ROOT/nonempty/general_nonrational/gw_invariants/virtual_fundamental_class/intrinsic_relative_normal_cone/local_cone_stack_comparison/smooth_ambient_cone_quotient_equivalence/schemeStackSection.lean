module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.catIsoMkComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1})
  (z : ∀ {T : Scheme.{0}}, (T ⟶ X) → G.obj ⟨op T⟩)
  (u : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ X),
    z (f ≫ a) ≅ (G.map f.op.toLoc).toFunctor.obj (z a))

private def zeroSectionApp (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    (schemeStack X).toSchPseudofunctor.obj V ⥤ G.obj V where
  obj g := z (schemeStackObj g)
  map {g₁ g₂} φ := eqToHom (by rw [schemeStackHom_eq φ])
  map_id _ := eqToHom_refl _ _
  map_comp _ _ := (eqToHom_trans _ _).symm

private def zeroSectionNat {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ V') :
    ((schemeStack X).toSchPseudofunctor.map f).toFunctor ⋙ zeroSectionApp G z V' ≅
      zeroSectionApp G z V ⋙ (G.map f).toFunctor :=
  NatIso.ofComponents (fun g => u f.as.unop (schemeStackObj g))
    (fun {g₁ g₂} φ => by
      have hg : g₁ = g₂ := by
        have h := schemeStackHom_eq φ
        rcases g₁ with ⟨⟨g₁⟩⟩; rcases g₂ with ⟨⟨g₂⟩⟩
        change g₁ = g₂ at h; subst h; rfl
      subst hg
      have hφ : φ = 𝟙 _ := schemeStack_hom_subsingleton V _ _ _ _
      subst hφ
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])

private lemma zeroSectionNat_id_app
    (hid : ∀ {T : Scheme.{0}} (g : T ⟶ X),
      (u (𝟙 T) g).hom ≫ (G.mapId ⟨op T⟩).hom.toNatTrans.app (z g) =
        eqToHom (congrArg (fun v => z v) (Category.id_comp g))) (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (g : (schemeStack X).toSchPseudofunctor.obj V) :
    (zeroSectionNat G z u (𝟙 V)).hom.app g ≫
        (G.mapId V).hom.toNatTrans.app ((zeroSectionApp G z V).obj g) =
      (zeroSectionApp G z V).map (((schemeStack X).toSchPseudofunctor.mapId V).hom.toNatTrans.app g) := by
  rcases V with ⟨⟨T⟩⟩
  exact hid (schemeStackObj g)

private lemma zeroSectionNat_comp_app
    (hc : ∀ {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁) (a : T₀ ⟶ X),
      (u (g ≫ f) a).hom ≫ (G.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app (z a) =
        eqToHom (congrArg (fun v => z v) (Category.assoc g f a)) ≫
          (u g (f ≫ a)).hom ≫ (G.map g.op.toLoc).toFunctor.map (u f a).hom)
    {V₀ V₁ V₂ : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂) (x : (schemeStack X).toSchPseudofunctor.obj V₀) :
    (zeroSectionNat G z u (f ≫ g)).hom.app x ≫
        (G.mapComp f g).hom.toNatTrans.app ((zeroSectionApp G z V₀).obj x) =
      (zeroSectionApp G z V₂).map (((schemeStack X).toSchPseudofunctor.mapComp f g).hom.toNatTrans.app x) ≫
        (zeroSectionNat G z u g).hom.app (((schemeStack X).toSchPseudofunctor.map f).toFunctor.obj x) ≫
        (G.map g).toFunctor.map ((zeroSectionNat G z u f).hom.app x) := by
  rcases V₀ with ⟨⟨T₀⟩⟩; rcases V₁ with ⟨⟨T₁⟩⟩; rcases V₂ with ⟨⟨T₂⟩⟩
  obtain ⟨f₀, rfl⟩ : ∃ f₀ : T₁ ⟶ T₀, f = f₀.op.toLoc := ⟨f.as.unop, rfl⟩
  obtain ⟨g₁, rfl⟩ : ∃ g₁ : T₂ ⟶ T₁, g = g₁.op.toLoc := ⟨g.as.unop, rfl⟩
  rcases x with ⟨⟨x⟩⟩
  exact hc f₀ g₁ x

/-- The strong transformation from the stack of a scheme to `G` given by objects over every
point, restriction isomorphisms between them, and their identity and composition laws. -/
def sectionOfRestrictionIsos
    (hid : ∀ {T : Scheme.{0}} (g : T ⟶ X),
      (u (𝟙 T) g).hom ≫ (G.mapId ⟨op T⟩).hom.toNatTrans.app (z g) =
        eqToHom (congrArg (fun v => z v) (Category.id_comp g)))
    (hc : ∀ {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁) (a : T₀ ⟶ X),
      (u (g ≫ f) a).hom ≫ (G.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app (z a) =
        eqToHom (congrArg (fun v => z v) (Category.assoc g f a)) ≫
          (u g (f ≫ a)).hom ≫ (G.map g.op.toLoc).toFunctor.map (u f a).hom)
    : (schemeStack X).toSchPseudofunctor ⟶ G := by
  exact {
    app V := Functor.toCatHom (zeroSectionApp G z V)
    naturality f := Cat.Hom.isoMk (zeroSectionNat G z u f)
    naturality_naturality {V V' f g} η := by
      obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
      obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
      apply Cat.Hom₂.ext; ext x
      simp only [Cat.Hom₂.comp_app, PrelaxFunctor.map₂_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    naturality_id V := cat_strongTrans_nat_id_ext _ _ _ (fun x => by
      simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
      exact zeroSectionNat_id_app G z u hid V x)
    naturality_comp f g := catIsoMk_comp (schemeStack X).toSchPseudofunctor
      G (zeroSectionApp G z) (fun h => zeroSectionNat G z u h) f g
      (zeroSectionNat_comp_app G z u hc f g) }

/-- The value of `sectionOfRestrictionIsos` on the object of a point. -/
lemma sectionOfRestrictionIsos_obj (hid) (hc) {T : Scheme.{0}} (g : T ⟶ X) :
    ((sectionOfRestrictionIsos G z u hid hc).app ⟨op T⟩).toFunctor.obj
        (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨g⟩⟩) = z g := by
  rfl

/-- The naturality isomorphism of `sectionOfRestrictionIsos`, at any object equal to the point
`g` and for any factorisation of the restriction isomorphism through an equality of objects. -/
lemma sectionOfRestrictionIsos_naturality_app (hid) (hc) {T T' : Scheme.{0}} (f : T' ⟶ T)
    (g : T ⟶ X) (y : (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩) (hy : y = ⟨⟨g⟩⟩)
    {E : G.obj ⟨op T'⟩} (m : z (f ≫ g) ⟶ E) (p : E = (G.map f.op.toLoc).toFunctor.obj (z g))
    (hu : (u f g).hom = m ≫ eqToHom p)
    (h₁ : z (f ≫ g) = ((sectionOfRestrictionIsos G z u hid hc).app ⟨op T'⟩).toFunctor.obj
      (((schemeStack X).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y))
    (q : (G.map f.op.toLoc).toFunctor.obj (z g) = (G.map f.op.toLoc).toFunctor.obj
      (((sectionOfRestrictionIsos G z u hid hc).app ⟨op T⟩).toFunctor.obj y)) :
    eqToHom h₁ ≫
        ((sectionOfRestrictionIsos G z u hid hc).naturality f.op.toLoc).hom.toNatTrans.app y =
      m ≫ eqToHom p ≫ eqToHom q := by
  subst y
  change 𝟙 _ ≫ (u f g).hom = m ≫ eqToHom p ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact hu

/-- Moving an equality across a composite. -/
private lemma gen_pre_aux {C : Type*} [Category C] {a b c d d' : C} (h₀ : a = b) (A : a = c)
    (v : b ⟶ d) (k : d ⟶ d') (w : c ⟶ d') (h : v ≫ k = eqToHom (h₀.symm.trans A) ≫ w) :
    eqToHom A ≫ w = (eqToHom h₀ ≫ v) ≫ k := by
  subst h₀; subst A; simpa using h.symm

/-- Precomposing a section given by restriction isomorphisms with a map of schemes. -/
def sectionOfRestrictionIsosPrecomp {Y : Scheme.{0}}
    (z : ∀ {T : Scheme.{0}}, (T ⟶ X) → G.obj ⟨op T⟩)
    (u : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ X),
      z (f ≫ a) ≅ (G.map f.op.toLoc).toFunctor.obj (z a))
    (hid) (hc) (i : Y ⟶ X)
    (z' : ∀ {T : Scheme.{0}}, (T ⟶ Y) → G.obj ⟨op T⟩)
    (u' : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ Y),
      z' (f ≫ a) ≅ (G.map f.op.toLoc).toFunctor.obj (z' a))
    (hid') (hc')
    (e : ∀ {T : Scheme.{0}} (a : T ⟶ Y), z (a ≫ i) = z' a)
    (he : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ Y)
      (h : z (f ≫ a ≫ i) = z' (f ≫ a)),
      (u f (a ≫ i)).hom ≫ (G.map f.op.toLoc).toFunctor.map (eqToHom (e a)) =
        eqToHom h ≫ (u' f a).hom) :
    schemeStackMap i ≫ sectionOfRestrictionIsos G z u hid hc ≅
      sectionOfRestrictionIsos G z' u' hid' hc' :=
  Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents (fun g => eqToIso (e (schemeStackObj g)))
      (fun {g₁ g₂} φ => by
        have hg := schemeStackHom_eq φ
        rcases g₁ with ⟨⟨g₁⟩⟩; rcases g₂ with ⟨⟨g₂⟩⟩
        change g₁ = g₂ at hg; subst hg
        obtain rfl : φ = 𝟙 _ := schemeStack_hom_subsingleton V _ _ _ _
        exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _)).trans ((congrArg (_ ≫ ·)
            (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)).symm)))
    (fun {V V'} f => by
      apply Cat.Hom₂.ext; ext g
      rcases V with ⟨⟨T⟩⟩; rcases V' with ⟨⟨T'⟩⟩; rcases g with ⟨⟨a⟩⟩
      obtain ⟨f, rfl⟩ : ∃ f₀ : T' ⟶ T, f = f₀.op.toLoc := ⟨f.as.unop, rfl⟩
      have h0 : z ((f ≫ a) ≫ i) = z (f ≫ a ≫ i) := congrArg (fun v => z v) (Category.assoc f a i)
      have h1 : ((schemeStackMap i ≫ sectionOfRestrictionIsos G z u hid hc).naturality
          f.op.toLoc).hom.toNatTrans.app
            (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) =
          eqToHom h0 ≫ (u f (a ≫ i)).hom := by
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]; rfl
      have key : eqToHom (e (f ≫ a)) ≫ (u' f a).hom =
          (eqToHom h0 ≫ (u f (a ≫ i)).hom) ≫
            (G.map f.op.toLoc).toFunctor.map (eqToHom (e a)) :=
        gen_pre_aux h0 (e (f ≫ a)) _ _ _ (he f a (h0.symm.trans (e (f ≫ a))))
      exact key.trans (congrArg
        (fun k : z ((f ≫ a) ≫ i) ⟶ (G.map f.op.toLoc).toFunctor.obj (z (a ≫ i)) =>
          k ≫ (G.map f.op.toLoc).toFunctor.map (eqToHom (e a))) h1.symm))

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

end

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.schemeStackSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.fibOverMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionTrivialScale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionClauses

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The test over `X` given by a point of the cone. -/
private abbrev atlasTest {T : Scheme.{0}} (c : T ⟶ S.H.left) : Over X := Over.mk (c ≫ S.H.hom)

/-- A point of the cone as a map of tests to the cone. -/
private abbrev atlasSection {T : Scheme.{0}} (c : T ⟶ S.H.left) : S.atlasTest c ⟶ S.H :=
  Over.homMk c rfl


section Generic

variable {C₁ C D₁ D : Type*} [Category C₁] [Category C] [Category D₁] [Category D]

private lemma gen_id (F : C ⥤ D) {a b c : C} (α : a ⟶ b) (μ : b ⟶ c) (k : a = c)
    (hQ : α ≫ μ = eqToHom k) {p : D} (e : F.obj b = p) {ζ : p ⟶ F.obj c}
    (hζ : ζ = eqToHom e.symm ≫ F.map μ) (E : F.obj a = F.obj c) :
    (F.map α ≫ eqToHom e) ≫ ζ = eqToHom E := by
  subst e; subst hζ; subst k
  simp [← CategoryTheory.Functor.map_comp, hQ]

private lemma gen_pull (K : C₁ ⥤ C) {x y : C₁} {a a' a'' b : C} (A : a' ⟶ b)
    (M : b ⟶ K.obj y) (B : a'' ⟶ K.obj x) (Γ : x ⟶ y) (h₁ : a = a') (h₂ : a = a'')
    (h₃ : x = x) (h₄ : a' = a'') (h : A ≫ M = eqToHom h₄ ≫ B ≫ K.map Γ) :
    (eqToHom h₁ ≫ A) ≫ M = (eqToHom h₂ ≫ B) ≫ K.map (eqToHom h₃ ≫ Γ) := by
  subst h₄; subst h₁; simpa using h

private lemma gen_comp (F₁ : C₁ ⥤ D₁) (F : C ⥤ D) (K : C₁ ⥤ C) (G : D₁ ⥤ D) {x y : C₁}
    (γ : x ⟶ y) (i : G.obj (F₁.obj x) = F.obj (K.obj x)) (j : F.obj (K.obj y) = G.obj (F₁.obj y))
    (hG : G.map (F₁.map γ) = eqToHom i ≫ F.map (K.map γ) ≫ eqToHom j) {a b : C} (α : a ⟶ b)
    (μ : b ⟶ K.obj y) (β : a ⟶ K.obj x) (hQ : α ≫ μ = β ≫ K.map γ) {p : D} (e : F.obj b = p)
    {q : D₁} (e₁ : F₁.obj y = q) (e₂ : F.obj (K.obj x) = G.obj (F₁.obj x)) {ζ : p ⟶ G.obj q}
    (hcod : F.obj (K.obj y) = G.obj q)
    (hζ : ζ = eqToHom e.symm ≫ F.map μ ≫ eqToHom hcod) (E : F.obj a = F.obj a) :
    (F.map α ≫ eqToHom e) ≫ ζ =
      eqToHom E ≫ (F.map β ≫ eqToHom e₂) ≫ G.map (F₁.map γ ≫ eqToHom e₁) := by
  subst e; subst e₁; subst hζ
  rw [CategoryTheory.Functor.map_comp, hG]
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id,
    Category.assoc, eqToHom_trans_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, hQ, CategoryTheory.Functor.map_comp_assoc]

private lemma gen_comp_iso (F₁ : C₁ ⥤ D₁) (F : C ⥤ D) (K : C₁ ⥤ C) (G : D₁ ⥤ D) {x y : C₁}
    (γ : x ≅ y) (i : G.obj (F₁.obj x) = F.obj (K.obj x)) (j : F.obj (K.obj y) = G.obj (F₁.obj y))
    (hG : G.map (F₁.map γ.hom) = eqToHom i ≫ F.map (K.map γ.hom) ≫ eqToHom j) {a b : C}
    (α : a ≅ b) (μ : b ⟶ K.obj y) (β : a ≅ K.obj x) (hQ : α.hom ≫ μ = β.hom ≫ K.map γ.hom)
    {p : D} (e : F.obj b = p) {q : D₁} (e₁ : F₁.obj y = q)
    (e₂ : F.obj (K.obj x) = G.obj (F₁.obj x)) {ζ : p ⟶ G.obj q}
    (hcod : F.obj (K.obj y) = G.obj q) (hζ : ζ = eqToHom e.symm ≫ F.map μ ≫ eqToHom hcod) :
    (F.mapIso α ≪≫ eqToIso e).hom ≫ ζ =
      (F.mapIso β ≪≫ eqToIso e₂).hom ≫ G.map (F₁.mapIso γ ≪≫ eqToIso e₁).hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  have key := gen_comp F₁ F K G γ.hom i j hG α.hom μ β.hom hQ e e₁ e₂ hcod hζ rfl
  rw [eqToHom_refl, Category.id_comp] at key
  exact key

end Generic

/-- Moving an equality of objects across a composite. -/
private lemma eq_eqToHom_comp {C : Type*} [Category C] {a b c : C} (h : a = b) {f : b ⟶ c}
    {g : a ⟶ c} (H : eqToHom h ≫ f = g) : f = eqToHom h.symm ≫ g := by
  subst h; simpa using H

private lemma atlas_genComp {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (g₀ : T₀ ⟶ X) (g₁ : T₁ ⟶ X) (g₂ : T₂ ⟶ X) (h₁ : f ≫ g₀ = g₁) (h₂ : g ≫ g₁ = g₂)
    (m₁ : Over.mk g₁ ⟶ Over.mk g₀) (hm₁ : m₁.left = f)
    (m₂ : Over.mk g₂ ⟶ Over.mk g₁) (hm₂ : m₂.left = g)
    (x : S.Q.obj ⟨op (Over.mk g₀)⟩)
    (p : S.Z.X.toSchPseudofunctor.obj ⟨op T₀⟩) (hp : p = (S.fibFunctor (Over.mk g₀)).obj x)
    (hdom : (S.fibFunctor (Over.mk g₂)).obj
        ((S.Q.map (m₁.op.toLoc ≫ m₂.op.toLoc)).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj p)
    (hcod : (S.fibFunctor (Over.mk g₂)).obj
        ((S.Q.map m₂.op.toLoc).toFunctor.obj ((S.Q.map m₁.op.toLoc).toFunctor.obj x)) =
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj p)) :
    eqToHom hdom ≫
        (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app p =
      (S.fibFunctor (Over.mk g₂)).map
          ((S.Q.mapComp m₁.op.toLoc m₂.op.toLoc).hom.toNatTrans.app x) ≫ eqToHom hcod := by
  subst h₁; subst h₂; subst hp
  obtain rfl : m₁ = Over.homMk f rfl := by ext1; exact hm₁
  obtain rfl : m₂ = Over.homMk g rfl := by ext1; exact hm₂
  exact S.mapComp_fibFunctor f g g₀ x hdom hcod

set_option backward.isDefEq.respectTransparency false in
private lemma atlasPull_id {T : Over X} (d d' : T ⟶ S.H) (h : d' = 𝟙 T ≫ d) (h' : d' = d) :
    (eqToHom (congrArg (S.trivialQuotObj T) h) ≫ (S.trivialQuotObjPullIso (𝟙 T) d).inv) ≫
        (S.Q.mapId ⟨op T⟩).hom.toNatTrans.app (S.trivialQuotObj T d) =
      eqToHom (congrArg (S.trivialQuotObj T) h') := by
  subst d'
  have hinv : (S.trivialQuotObjPullIso (𝟙 T) d).inv ≫
      (S.Q.mapId ⟨op T⟩).hom.toNatTrans.app (S.trivialQuotObj T d) =
        eqToHom (congrArg (S.trivialQuotObj T) (Category.id_comp d)) := by
    rw [Iso.inv_comp_eq, S.trivialQuotObjPullIso_id, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  rw [Category.assoc, hinv, eqToHom_trans]

set_option backward.isDefEq.respectTransparency false in
private lemma atlasPull_comp {T₀ T₁ T₂ : Over X} (m₁ : T₁ ⟶ T₀) (m₂ : T₂ ⟶ T₁)
    (d : T₀ ⟶ S.H) (d₁ : T₁ ⟶ S.H) (d₂ : T₂ ⟶ S.H) (h₁ : m₁ ≫ d = d₁) (h₂ : m₂ ≫ d₁ = d₂)
    (h : (m₂ ≫ m₁) ≫ d = d₂) :
    (eqToHom (congrArg (S.trivialQuotObj T₂) h.symm) ≫
          (S.trivialQuotObjPullIso (m₂ ≫ m₁) d).inv) ≫
        (S.Q.mapComp m₁.op.toLoc m₂.op.toLoc).hom.toNatTrans.app (S.trivialQuotObj T₀ d) =
      (eqToHom (congrArg (S.trivialQuotObj T₂) h₂.symm) ≫ (S.trivialQuotObjPullIso m₂ d₁).inv) ≫
        (S.Q.map m₂.op.toLoc).toFunctor.map
          (eqToHom (congrArg (S.trivialQuotObj T₁) h₁.symm) ≫
            (S.trivialQuotObjPullIso m₁ d).inv) := by
  subst d₁
  subst d₂
  have hinv : (S.trivialQuotObjPullIso (m₂ ≫ m₁) d).inv ≫
        (S.Q.mapComp m₁.op.toLoc m₂.op.toLoc).hom.toNatTrans.app (S.trivialQuotObj T₀ d) =
      eqToHom (congrArg (S.trivialQuotObj T₂) (Category.assoc m₂ m₁ d)) ≫
        (S.trivialQuotObjPullIso m₂ (m₁ ≫ d)).inv ≫
        (S.Q.map m₂.op.toLoc).toFunctor.map (S.trivialQuotObjPullIso m₁ d).inv := by
    rw [Iso.inv_comp_eq, S.trivialQuotObjPullIso_comp]
    simp [← CategoryTheory.Functor.map_comp]
  exact gen_pull (S.Q.map m₂.op.toLoc).toFunctor _ _ _ _ _ _ _ _ hinv

/-- The inclusion of the fibre over the test `(T, a)` into the extension over `T`. All implicit
test schemes read `T`, so that two statements about it match syntactically. -/
private def fibAt {T : Scheme.{0}} (a : T ⟶ X) :
    S.Q.obj ⟨op (Over.mk a)⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ :=
  S.fibFunctor (Over.mk a)

private lemma fibAt_mapId {T : Scheme.{0}} (a : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk a)⟩)
    (h : (S.fibAt a).obj ((S.Q.map (𝟙 ⟨op (Over.mk a)⟩)).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj ((S.fibAt a).obj x)) :
    eqToHom h ≫ (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app ((S.fibAt a).obj x) =
      (S.fibAt a).map ((S.Q.mapId ⟨op (Over.mk a)⟩).hom.toNatTrans.app x) :=
  S.mapId_fibFunctor a x h

private lemma fibAt_mapComp {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    {a : T₀ ⟶ X} {b : T₁ ⟶ X} {c : T₂ ⟶ X} (m₁ : Over.mk b ⟶ Over.mk a) (hm₁ : m₁.left = f)
    (m₂ : Over.mk c ⟶ Over.mk b) (hm₂ : m₂.left = g) (x : S.Q.obj ⟨op (Over.mk a)⟩)
    (hdom : (S.fibAt c).obj ((S.Q.map (m₂ ≫ m₁).op.toLoc).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.obj ((S.fibAt a).obj x))
    (hcod : (S.fibAt c).obj
        ((S.Q.map m₂.op.toLoc).toFunctor.obj ((S.Q.map m₁.op.toLoc).toFunctor.obj x)) =
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibAt a).obj x))) :
    eqToHom hdom ≫
        (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((S.fibAt a).obj x) =
      (S.fibAt c).map ((S.Q.mapComp m₁.op.toLoc m₂.op.toLoc).hom.toNatTrans.app x) ≫
        eqToHom hcod := by
  have h₁ : f ≫ a = b := hm₁ ▸ Over.w m₁
  have h₂ : g ≫ b = c := hm₂ ▸ Over.w m₂
  unfold fibAt at hdom hcod ⊢
  exact S.atlas_genComp f g a b c h₁ h₂ m₁ hm₁ m₂ hm₂ x _ rfl hdom hcod

private lemma fibAt_pull_obj {T T' : Scheme.{0}} (f : T' ⟶ T) {a : T ⟶ X} {a' : T' ⟶ X}
    (m : Over.mk a' ⟶ Over.mk a) (hm : m.left = f) (x : S.Q.obj ⟨op (Over.mk a)⟩) :
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibAt a).obj x) =
      (S.fibAt a').obj ((S.Q.map m.op.toLoc).toFunctor.obj x) := by
  subst hm
  unfold fibAt
  exact S.pull_obj_fibOver m x

private lemma fibAt_pull_map {T T' : Scheme.{0}} (f : T' ⟶ T) {a : T ⟶ X} {a' : T' ⟶ X}
    (m : Over.mk a' ⟶ Over.mk a) (hm : m.left = f) {x y : S.Q.obj ⟨op (Over.mk a)⟩}
    (u : x ⟶ y) :
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((S.fibAt a).map u) =
      eqToHom (S.fibAt_pull_obj f m hm x) ≫
        (S.fibAt a').map ((S.Q.map m.op.toLoc).toFunctor.map u) ≫
        eqToHom (S.fibAt_pull_obj f m hm y).symm := by
  subst hm
  unfold fibAt
  exact S.pull_map_fibOver m u

private lemma fibFunctor_eq_fibAt (T : Over X) : S.fibFunctor T = S.fibAt T.hom := rfl

attribute [local irreducible] fibAt

/-- Restriction isomorphism on included fibre objects, from a restriction isomorphism in the
quotient stack. -/
private def fibRestriction {T T' : Scheme.{0}} (f : T' ⟶ T) {a : T ⟶ X} {a' : T' ⟶ X}
    (m : Over.mk a' ⟶ Over.mk a) (hm : m.left = f) (x : S.Q.obj ⟨op (Over.mk a)⟩)
    (x' : S.Q.obj ⟨op (Over.mk a')⟩) (ρ : x' ≅ (S.Q.map m.op.toLoc).toFunctor.obj x) :
    (S.fibAt a').obj x' ≅
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibAt a).obj x) :=
  (S.fibAt a').mapIso ρ ≪≫ eqToIso (S.fibAt_pull_obj f m hm x).symm

private lemma fibRestriction_id {T : Scheme.{0}} {a : T ⟶ X} (x : S.Q.obj ⟨op (Over.mk a)⟩)
    (ρ : x ≅ (S.Q.map (𝟙 (Over.mk a)).op.toLoc).toFunctor.obj x)
    (hρ : ρ.hom ≫ (S.Q.mapId ⟨op (Over.mk a)⟩).hom.toNatTrans.app x = 𝟙 x) :
    (S.fibRestriction (𝟙 T) (𝟙 (Over.mk a)) rfl x x ρ).hom ≫
        (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app ((S.fibAt a).obj x) =
      eqToHom rfl := by
  have h1 : (S.fibAt a).obj ((S.Q.map (𝟙 (Over.mk a)).op.toLoc).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj ((S.fibAt a).obj x) :=
    (S.fibAt_pull_obj (𝟙 T) (𝟙 (Over.mk a)) rfl x).symm
  have hζ : (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app ((S.fibAt a).obj x) =
      eqToHom h1.symm ≫ (S.fibAt a).map ((S.Q.mapId ⟨op (Over.mk a)⟩).hom.toNatTrans.app x) :=
    eq_eqToHom_comp h1 (S.fibAt_mapId a x h1)
  exact gen_id (S.fibAt a) _ _ rfl hρ h1 hζ rfl

private lemma fibRestriction_comp {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    {a : T₀ ⟶ X} {b : T₁ ⟶ X} {c : T₂ ⟶ X} (m₁ : Over.mk b ⟶ Over.mk a) (hm₁ : m₁.left = f)
    (m₂ : Over.mk c ⟶ Over.mk b) (hm₂ : m₂.left = g) (hm : (m₂ ≫ m₁).left = g ≫ f)
    (x : S.Q.obj ⟨op (Over.mk a)⟩) (y : S.Q.obj ⟨op (Over.mk b)⟩) (z : S.Q.obj ⟨op (Over.mk c)⟩)
    (ρ : z ≅ (S.Q.map (m₂ ≫ m₁).op.toLoc).toFunctor.obj x)
    (ρ₁ : y ≅ (S.Q.map m₁.op.toLoc).toFunctor.obj x)
    (ρ₂ : z ≅ (S.Q.map m₂.op.toLoc).toFunctor.obj y)
    (hQ : ρ.hom ≫ (S.Q.mapComp m₁.op.toLoc m₂.op.toLoc).hom.toNatTrans.app x =
      ρ₂.hom ≫ (S.Q.map m₂.op.toLoc).toFunctor.map ρ₁.hom) :
    (S.fibRestriction (g ≫ f) (m₂ ≫ m₁) hm x z ρ).hom ≫
        (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((S.fibAt a).obj x) =
      (S.fibRestriction g m₂ hm₂ y z ρ₂).hom ≫
        (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          (S.fibRestriction f m₁ hm₁ x y ρ₁).hom := by
  have e : (S.fibAt c).obj ((S.Q.map (m₂ ≫ m₁).op.toLoc).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (g ≫ f).op.toLoc).toFunctor.obj ((S.fibAt a).obj x) :=
    (S.fibAt_pull_obj (g ≫ f) (m₂ ≫ m₁) hm x).symm
  have e₁ : (S.fibAt b).obj ((S.Q.map m₁.op.toLoc).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibAt a).obj x) :=
    (S.fibAt_pull_obj f m₁ hm₁ x).symm
  have e₂ : (S.fibAt c).obj ((S.Q.map m₂.op.toLoc).toFunctor.obj y) =
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ((S.fibAt b).obj y) :=
    (S.fibAt_pull_obj g m₂ hm₂ y).symm
  have hcod : (S.fibAt c).obj
        ((S.Q.map m₂.op.toLoc).toFunctor.obj ((S.Q.map m₁.op.toLoc).toFunctor.obj x)) =
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibAt a).obj x)) :=
    (S.fibAt_pull_obj g m₂ hm₂ _).symm.trans
      (congrArg (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj e₁)
  have hζ := eq_eqToHom_comp e (S.fibAt_mapComp f g m₁ hm₁ m₂ hm₂ x e hcod)
  unfold fibRestriction
  exact gen_comp_iso (S.fibAt b) (S.fibAt c)
    (S.Q.map m₂.op.toLoc).toFunctor (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor
    ρ₁ (S.fibAt_pull_obj g m₂ hm₂ y) (S.fibAt_pull_obj g m₂ hm₂ _).symm
    (S.fibAt_pull_map g m₂ hm₂ ρ₁.hom) ρ _ ρ₂ hQ _ _ _ hcod hζ

/-- The object of the quotient stack given by the trivial torsor at a point of the cone. -/
private def atlasPoint {T : Scheme.{0}} (c : T ⟶ S.H.left) :
    S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ :=
  (S.fibAt (c ≫ S.H.hom)).obj (S.trivialQuotObj (S.atlasTest c) (S.atlasSection c))

/-- Restriction of trivial objects along a map of points, in the quotient stack. -/
private def atlasRho {T T' : Scheme.{0}} {c : T ⟶ S.H.left} {c' : T' ⟶ S.H.left}
    (m : S.atlasTest c' ⟶ S.atlasTest c) (h : m ≫ S.atlasSection c = S.atlasSection c') :
    S.trivialQuotObj (S.atlasTest c') (S.atlasSection c') ≅
      (S.Q.map m.op.toLoc).toFunctor.obj
        (S.trivialQuotObj (S.atlasTest c) (S.atlasSection c)) :=
  eqToIso (congrArg (S.trivialQuotObj (S.atlasTest c')) h.symm) ≪≫
    (S.trivialQuotObjPullIso m (S.atlasSection c)).symm

/-- Restriction of the trivial objects along a map of points, for any presentation of the map
of tests. -/
private def atlasRestrictionOf {T T' : Scheme.{0}} (f : T' ⟶ T) {c : T ⟶ S.H.left}
    {c' : T' ⟶ S.H.left} (m : S.atlasTest c' ⟶ S.atlasTest c) (hm : m.left = f)
    (h : m ≫ S.atlasSection c = S.atlasSection c') :
    S.atlasPoint c' ≅ (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.atlasPoint c) :=
  S.fibRestriction f m hm _ _ (S.atlasRho m h)

/-- Restriction of the trivial objects of the quotient stack. -/
private def atlasRestriction {T T' : Scheme.{0}} (f : T' ⟶ T) (c : T ⟶ S.H.left) :
    S.atlasPoint (f ≫ c) ≅
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.atlasPoint c) :=
  S.atlasRestrictionOf f (c := c) (c' := f ≫ c)
    (Over.homMk f (Category.assoc f c S.H.hom).symm) rfl (by ext1; rfl)

private lemma atlasRestriction_id {T : Scheme.{0}} (c : T ⟶ S.H.left) :
    (S.atlasRestriction (𝟙 T) c).hom ≫
        (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (S.atlasPoint c) =
      eqToHom (congrArg (fun v => S.atlasPoint v) (Category.id_comp c)) := by
  have key : ∀ (c' : T ⟶ S.H.left) (hc : c' = c) (m : S.atlasTest c' ⟶ S.atlasTest c)
      (hm : m.left = 𝟙 T) (h : m ≫ S.atlasSection c = S.atlasSection c'),
      (S.atlasRestrictionOf (𝟙 T) m hm h).hom ≫
          (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (S.atlasPoint c) =
        eqToHom (congrArg (fun v => S.atlasPoint v) hc) := by
    intro c' hc m hm h
    subst c'
    obtain rfl : m = 𝟙 _ := by ext1; exact hm
    unfold atlasRestrictionOf atlasPoint
    exact S.fibRestriction_id _ (S.atlasRho (𝟙 _) h)
      (S.atlasPull_id (S.atlasSection c) (S.atlasSection c) h.symm rfl)
  exact key (𝟙 T ≫ c) (Category.id_comp c) _ rfl _

private lemma atlasRestriction_comp_core {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (a : T₀ ⟶ S.H.left) (c₁ : T₁ ⟶ S.H.left) (c₂ : T₂ ⟶ S.H.left)
    (m₁ : S.atlasTest c₁ ⟶ S.atlasTest a) (hm₁ : m₁.left = f)
    (h₁ : m₁ ≫ S.atlasSection a = S.atlasSection c₁)
    (m₂ : S.atlasTest c₂ ⟶ S.atlasTest c₁) (hm₂ : m₂.left = g)
    (h₂ : m₂ ≫ S.atlasSection c₁ = S.atlasSection c₂)
    (hm : (m₂ ≫ m₁).left = g ≫ f)
    (h : (m₂ ≫ m₁) ≫ S.atlasSection a = S.atlasSection c₂) :
    (S.atlasRestrictionOf (g ≫ f) (m₂ ≫ m₁) hm h).hom ≫
        (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          (S.atlasPoint a) =
      (S.atlasRestrictionOf g m₂ hm₂ h₂).hom ≫
        (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          (S.atlasRestrictionOf f m₁ hm₁ h₁).hom :=
  by
  unfold atlasRestrictionOf atlasPoint
  exact S.fibRestriction_comp f g m₁ hm₁ m₂ hm₂ hm _ _ _ (S.atlasRho (m₂ ≫ m₁) h)
    (S.atlasRho m₁ h₁) (S.atlasRho m₂ h₂)
    (S.atlasPull_comp m₁ m₂ (S.atlasSection a) (S.atlasSection c₁) (S.atlasSection c₂) h₁ h₂ h)

private lemma atlasRestriction_comp_aux {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (a : T₀ ⟶ S.H.left) (c₁₂ c₂ : T₂ ⟶ S.H.left) (h₁₂ : c₁₂ = c₂) (c₁ : T₁ ⟶ S.H.left)
    (m₁ : S.atlasTest c₁ ⟶ S.atlasTest a) (hm₁ : m₁.left = f)
    (h₁ : m₁ ≫ S.atlasSection a = S.atlasSection c₁)
    (m₂ : S.atlasTest c₂ ⟶ S.atlasTest c₁) (hm₂ : m₂.left = g)
    (h₂ : m₂ ≫ S.atlasSection c₁ = S.atlasSection c₂)
    (m : S.atlasTest c₁₂ ⟶ S.atlasTest a) (hm : m.left = g ≫ f)
    (h : m ≫ S.atlasSection a = S.atlasSection c₁₂) :
    (S.atlasRestrictionOf (g ≫ f) m hm h).hom ≫
        (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          (S.atlasPoint a) =
      eqToHom (congrArg (fun v => S.atlasPoint v) h₁₂) ≫
        (S.atlasRestrictionOf g m₂ hm₂ h₂).hom ≫
        (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          (S.atlasRestrictionOf f m₁ hm₁ h₁).hom := by
  subst c₁₂
  obtain rfl : m = m₂ ≫ m₁ := by
    ext1
    change m.left = m₂.left ≫ m₁.left
    rw [hm, hm₁, hm₂]
  rw [eqToHom_refl, Category.id_comp]
  exact S.atlasRestriction_comp_core f g a c₁ c₂ m₁ hm₁ h₁ m₂ hm₂ h₂ hm h

private lemma atlasRestriction_comp {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (a : T₀ ⟶ S.H.left) :
    (S.atlasRestriction (g ≫ f) a).hom ≫
        (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          (S.atlasPoint a) =
      eqToHom (congrArg (fun v => S.atlasPoint v) (Category.assoc g f a)) ≫
        (S.atlasRestriction g (f ≫ a)).hom ≫
        (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (S.atlasRestriction f a).hom := by
  unfold atlasRestriction
  exact S.atlasRestriction_comp_aux f g a ((g ≫ f) ≫ a) (g ≫ f ≫ a) (Category.assoc g f a)
    (f ≫ a) _ rfl _ _ rfl _ _ rfl _

/-- The atlas map `schemeStack S.H.left ⟶ S.Z.X`, sending a point of the cone to the trivial
quotient object at that point. -/
def atlasTrans :
    (schemeStack S.H.left).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor :=
  sectionOfRestrictionIsos S.Z.X.toSchPseudofunctor S.atlasPoint S.atlasRestriction
    S.atlasRestriction_id S.atlasRestriction_comp

private lemma atlasTrans_obj_point {T : Scheme.{0}} (c : T ⟶ S.H.left) :
    (S.atlasTrans.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c⟩⟩) =
      S.atlasPoint c := by
  unfold atlasTrans
  exact sectionOfRestrictionIsos_obj S.Z.X.toSchPseudofunctor S.atlasPoint S.atlasRestriction _ _ c

/-- The value of the atlas map on a point of the cone. -/
lemma atlasTrans_obj {T : Scheme.{0}} (c : T ⟶ S.H.left) :
    (S.atlasTrans.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨c⟩⟩) =
      (S.fibFunctor (Over.mk (c ≫ S.H.hom))).obj
        (S.trivialQuotObj (Over.mk (c ≫ S.H.hom)) (Over.homMk c rfl)) := by
  rw [S.atlasTrans_obj_point c]; with_unfolding_all rfl

/-- The atlas map commutes with the projections to `X`. -/
def atlasOverX : S.atlasTrans ≫ S.Z.toBase ≅ schemeStackMap S.H.hom :=
  schemeStackStrongTransIso (fun V x => by
    rcases V with ⟨⟨T⟩⟩
    rcases x with ⟨⟨c⟩⟩
    change schemeStackObj ((S.Z.toBase.app ⟨op T⟩).toFunctor.obj
      ((S.atlasTrans.app ⟨op T⟩).toFunctor.obj ⟨⟨c⟩⟩)) = _
    rw [S.atlasTrans_obj c]
    exact congrArg (fun p => schemeStackObj p)
      (S.toBase_fibFunctor_obj (c ≫ S.H.hom) _))


/-! PROBE A: naturality of the atlas map -/

lemma atlasTrans_objOver (T : Over X) (d : T ⟶ S.H) :
    (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨d.left⟩⟩) =
      (S.fibFunctor T).obj (S.trivialQuotObj T d) := by
  have key : ∀ {U : Scheme.{0}} (g : U ⟶ X) (c : U ⟶ S.H.left) (hg : c ≫ S.H.hom = g)
      (d : Over.mk g ⟶ S.H) (hd : d.left = c),
      (S.atlasTrans.app ⟨op U⟩).toFunctor.obj
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op U⟩ from ⟨⟨c⟩⟩) =
      (S.fibFunctor (Over.mk g)).obj (S.trivialQuotObj (Over.mk g) d) := by
    intro U g c hg d hd
    subst hg
    obtain rfl : d = Over.homMk c rfl := by ext1; exact hd
    exact S.atlasTrans_obj c
  exact key T.hom d.left (Over.w d) d rfl

private lemma fibRestriction_eq {T T' : Scheme.{0}} (f : T' ⟶ T) {a : T ⟶ X} {a' : T' ⟶ X}
    (m : Over.mk a' ⟶ Over.mk a) (hm : m.left = f) (x : S.Q.obj ⟨op (Over.mk a)⟩)
    (x' : S.Q.obj ⟨op (Over.mk a')⟩) (ρ : x' ≅ (S.Q.map m.op.toLoc).toFunctor.obj x) :
    (S.fibRestriction f m hm x x' ρ).hom =
      (S.fibAt a').map ρ.hom ≫ eqToHom (S.fibAt_pull_obj f m hm x).symm := by
  rfl

private lemma atlasTrans_naturality_pt {T T' : Scheme.{0}} (f : T' ⟶ T) (c : T ⟶ S.H.left)
    (h₁ : S.atlasPoint (f ≫ c) = (S.atlasTrans.app ⟨op T'⟩).toFunctor.obj
      (((schemeStack S.H.left).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨c⟩⟩))
    (q : (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.atlasPoint c) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((S.atlasTrans.app ⟨op T⟩).toFunctor.obj ⟨⟨c⟩⟩)) :
    eqToHom h₁ ≫ (S.atlasTrans.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨c⟩⟩ =
      (S.atlasRestriction f c).hom ≫ eqToHom q := by
  unfold atlasTrans at h₁ q ⊢
  have h := sectionOfRestrictionIsos_naturality_app S.Z.X.toSchPseudofunctor S.atlasPoint
    S.atlasRestriction S.atlasRestriction_id S.atlasRestriction_comp f c ⟨⟨c⟩⟩ rfl
    (S.atlasRestriction f c).hom rfl (by rw [eqToHom_refl, Category.comp_id]) h₁ q
  rw [eqToHom_refl, Category.id_comp] at h
  exact h

private lemma restr_gen {C' D' : Type*} [Category C'] [Category D'] (F F₀ : C' ⥤ D') (hF : F = F₀)
    {x y w : C'} (h : y = x) (α : x ⟶ w) {r : D'} (k₀ : F₀.obj w = r) (e' : F.obj x = F₀.obj y)
    (k : F.obj w = r) :
    eqToHom e' ≫ F₀.map (eqToHom h ≫ α) ≫ eqToHom k₀ = F.map α ≫ eqToHom k := by
  subst hF; subst h; simp

private lemma atlasRestriction_general {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (g' : T' ⟶ X)
    (c : T ⟶ S.H.left) (hg : c ≫ S.H.hom = g) (hg' : (f ≫ c) ≫ S.H.hom = g')
    (m : Over.mk g' ⟶ Over.mk g) (hm : m.left = f) (d : Over.mk g ⟶ S.H) (hd : d.left = c)
    (F : S.Q.obj ⟨op (Over.mk g')⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T'⟩) (hF : F = S.fibAt g')
    (e' : F.obj (S.trivialQuotObj (Over.mk g') (m ≫ d)) = S.atlasPoint (f ≫ c))
    (k : F.obj ((S.Q.map m.op.toLoc).toFunctor.obj (S.trivialQuotObj (Over.mk g) d)) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.atlasPoint c)) :
    eqToHom e' ≫ (S.atlasRestriction f c).hom =
      F.map (S.trivialQuotObjPullIso m d).inv ≫ eqToHom k := by
  subst hg; subst hg'
  obtain rfl : d = S.atlasSection c := by ext1; exact hd
  obtain rfl : m = Over.homMk f (Category.assoc f c S.H.hom).symm := by ext1; exact hm
  have hs : (Over.homMk f (Category.assoc f c S.H.hom).symm : S.atlasTest (f ≫ c) ⟶ S.atlasTest c) ≫
      S.atlasSection c = S.atlasSection (f ≫ c) := by ext1; rfl
  unfold atlasRestriction atlasRestrictionOf
  exact (congrArg (eqToHom e' ≫ ·) (S.fibRestriction_eq f _ rfl _ _ (S.atlasRho _ hs))).trans
    (restr_gen F _ hF (congrArg (S.trivialQuotObj _) hs.symm) _ _ e' k)

private lemma nat_gen {D' : Type*} [Category D'] {a b c r s u : D'} (e' : a = b) (p₁ : b = c)
    (h₁ : a = c) {N : c ⟶ s} {R : b ⟶ r} (q : r = s) (h2 : eqToHom p₁ ≫ N = R ≫ eqToHom q)
    {φ : a ⟶ u} (k : u = r) (h1 : eqToHom e' ≫ R = φ ≫ eqToHom k) (k' : u = s) :
    eqToHom h₁ ≫ N = φ ≫ eqToHom k' := by
  subst e' p₁ q k
  simp_all

/-- THE API LEMMA: naturality of the atlas map in the spelling `T : Over X`. -/
lemma atlasTrans_naturalityOver {T T' : Over X} (m : T' ⟶ T) (d : T ⟶ S.H)
    (c : T.left ⟶ S.H.left) (hc : d.left = c)
    (h₁ : (S.fibFunctor T').obj (S.trivialQuotObj T' (m ≫ d)) =
      (S.atlasTrans.app ⟨op T'.left⟩).toFunctor.obj
        (((schemeStack S.H.left).toSchPseudofunctor.map m.left.op.toLoc).toFunctor.obj ⟨⟨c⟩⟩))
    (h₂ : (S.fibFunctor T').obj ((S.Q.map m.op.toLoc).toFunctor.obj (S.trivialQuotObj T d)) =
      (S.Z.X.toSchPseudofunctor.map m.left.op.toLoc).toFunctor.obj
        ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c⟩⟩)) :
    eqToHom h₁ ≫ (S.atlasTrans.naturality m.left.op.toLoc).hom.toNatTrans.app ⟨⟨c⟩⟩ =
      (S.fibFunctor T').map (S.trivialQuotObjPullIso m d).inv ≫ eqToHom h₂ := by
  subst hc
  have q := congrArg (S.Z.X.toSchPseudofunctor.map m.left.op.toLoc).toFunctor.obj
      (S.atlasTrans_obj_point d.left).symm
  have e' := h₁.trans (S.atlasTrans_obj_point (m.left ≫ d.left))
  exact nat_gen e' (S.atlasTrans_obj_point (m.left ≫ d.left)).symm h₁ q
    (S.atlasTrans_naturality_pt m.left d.left _ q) (h₂.trans q.symm)
    (S.atlasRestriction_general m.left T.hom T'.hom d.left (Over.w d) (Over.w (m ≫ d)) m rfl d rfl
      (S.fibFunctor T') (S.fibFunctor_eq_fibAt T') e' (h₂.trans q.symm)) h₂

/-! PROBE B: isomorphisms out of the stack of a scheme, on points -/

def transIsoOfPoints {Y : Scheme.{0}} {G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (F F' : (schemeStack Y).toSchPseudofunctor ⟶ G)
    (e : ∀ {T : Scheme.{0}} (a : T ⟶ Y),
      (F.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) ≅
        (F'.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩))
    (he : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ Y),
      (e (f ≫ a)).hom ≫ (F'.naturality f.op.toLoc).hom.toNatTrans.app
          (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) =
        (F.naturality f.op.toLoc).hom.toNatTrans.app
          (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) ≫
          (G.map f.op.toLoc).toFunctor.map (e a).hom) : F ≅ F' :=
  Pseudofunctor.StrongTrans.isoMk
    (fun V => Cat.Hom.isoMk (NatIso.ofComponents (fun g => e (schemeStackObj g))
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
      exact he f a)

lemma transIsoOfPoints_hom_app {Y : Scheme.{0}} {G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (F F' : (schemeStack Y).toSchPseudofunctor ⟶ G) (e) (he) {T : Scheme.{0}} (a : T ⟶ Y) :
    ((transIsoOfPoints F F' e he).hom.as.app ⟨op T⟩).toNatTrans.app
      (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) = (e a).hom := by
  rfl

/-- The same with a map of schemes in front, so that no caller compares a composite. -/
def precompIsoOfPoints {Y Y' : Scheme.{0}} {G : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (i : Y ⟶ Y') (F : (schemeStack Y').toSchPseudofunctor ⟶ G)
    (F' : (schemeStack Y).toSchPseudofunctor ⟶ G)
    (e : ∀ {T : Scheme.{0}} (a : T ⟶ Y),
      (F.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack Y').toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a ≫ i⟩⟩) =
        (F'.app ⟨op T⟩).toFunctor.obj
          (show (schemeStack Y).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩))
    (he : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ Y)
      (h₀ : (F.app ⟨op T'⟩).toFunctor.obj ⟨⟨(f ≫ a) ≫ i⟩⟩ =
        (F.app ⟨op T'⟩).toFunctor.obj ⟨⟨f ≫ a ≫ i⟩⟩),
      eqToHom (e (f ≫ a)) ≫ (F'.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩ =
        (eqToHom h₀ ≫ (F.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨a ≫ i⟩⟩) ≫
          (G.map f.op.toLoc).toFunctor.map (eqToHom (e a))) :
    schemeStackMap i ≫ F ≅ F' :=
  transIsoOfPoints _ _ (fun a => eqToIso (e a)) (fun {T T'} f a => by
    have hs : (⟨⟨(f ≫ a) ≫ i⟩⟩ : (schemeStack Y').toSchPseudofunctor.obj ⟨op T'⟩) =
      ⟨⟨f ≫ a ≫ i⟩⟩ := by rw [Category.assoc]
    refine (he f a (congrArg (F.app ⟨op T'⟩).toFunctor.obj hs)).trans (congrArg (· ≫ _) ?_)
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    refine congrArg (· ≫ _) ?_
    have hm : ∀ {x y : (schemeStack Y').toSchPseudofunctor.obj ⟨op T'⟩} (φ : x ⟶ y) (h : x = y),
        eqToHom (congrArg (F.app ⟨op T'⟩).toFunctor.obj h) = (F.app ⟨op T'⟩).toFunctor.map φ := by
      intro x y φ h; subst h
      obtain rfl : φ = 𝟙 _ := schemeStack_hom_subsingleton _ _ _ _ _
      exact (CategoryTheory.Functor.map_id _ _).symm
    exact hm _ hs)

/-! PROBE C -/

private lemma drop_map_id {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {x : C} {u : x ⟶ x}
    (hu : u = 𝟙 x) {a b : D} (φ : a ⟶ F.obj x) (N : F.obj x ⟶ b) :
    φ ≫ N = φ ≫ F.map u ≫ N := by
  subst hu; simp

lemma zeroSectionTrans_naturality_app {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
    (h₁ : (S.fibFunctor (Over.mk (f ≫ g))).obj (S.zeroQuotObj (Over.mk (f ≫ g))) =
      (S.zeroSectionTrans.app ⟨op T'⟩).toFunctor.obj
        (((schemeStack X).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨g⟩⟩))
    (h₂ : (S.fibFunctor (Over.mk (f ≫ g))).obj ((S.Q.map (Over.homMk f rfl :
        Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g))) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj ⟨⟨g⟩⟩)) :
    eqToHom h₁ ≫ (S.zeroSectionTrans.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩ =
      (S.fibFunctor (Over.mk (f ≫ g))).map
          (S.zeroQuotObjPullIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)).inv ≫
        eqToHom h₂ := by
  have hy : (S.Z.toBase.app ⟨op T⟩).toFunctor.obj
      ((S.fibFunctor (Over.mk g)).obj (S.zeroQuotObj (Over.mk g))) = ⟨⟨g⟩⟩ :=
    S.toBase_fibFunctor_obj g _
  have key := S.toBase_comp_zeroSection_naturality_mk f g (S.zeroQuotObj (Over.mk g))
    (h₁.trans (congrArg (fun y => (S.zeroSectionTrans.app ⟨op T'⟩).toFunctor.obj
      (((schemeStack X).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)) hy.symm))
    (congrArg (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
      ((S.zeroSectionTrans_obj g).symm.trans
        (congrArg (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj hy.symm)))
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app] at key
  have hsub : (S.Z.toBase.naturality f.op.toLoc).hom.toNatTrans.app
      ((S.fibFunctor (Over.mk g)).obj (S.zeroQuotObj (Over.mk g))) = 𝟙 _ :=
    schemeStack_hom_subsingleton ⟨op T'⟩ _ _ _ _
  have gen : ∀ (y : (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩) (hy : y = ⟨⟨g⟩⟩)
      (a : (S.fibFunctor (Over.mk (f ≫ g))).obj (S.zeroQuotObj (Over.mk (f ≫ g))) =
        (S.zeroSectionTrans.app ⟨op T'⟩).toFunctor.obj
          (((schemeStack X).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y))
      (b : (S.fibFunctor (Over.mk (f ≫ g))).obj ((S.Q.map (Over.homMk f rfl :
          Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g))) =
        (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj y)),
      eqToHom a ≫ (S.zeroSectionTrans.naturality f.op.toLoc).hom.toNatTrans.app y =
        (S.fibFunctor (Over.mk (f ≫ g))).map (S.zeroQuotObjPullIso (Over.homMk f rfl :
          Over.mk (f ≫ g) ⟶ Over.mk g)).inv ≫ eqToHom b →
      eqToHom h₁ ≫ (S.zeroSectionTrans.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩ =
        (S.fibFunctor (Over.mk (f ≫ g))).map (S.zeroQuotObjPullIso (Over.homMk f rfl :
          Over.mk (f ≫ g) ⟶ Over.mk g)).inv ≫ eqToHom h₂ := by
    rintro _ rfl a b h; exact h
  exact gen _ hy _ _ ((drop_map_id (S.zeroSectionTrans.app ⟨op T'⟩).toFunctor hsub _ _).trans
    (key.trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))

/-! PROBE D -/

private lemma zero_gen {C' D D' : Type*} [Category C'] [Category D] [Category D']
    (F' : C' ⥤ D') (G : D ⥤ D') {t' z' k : C'} (hz' : t' = z') (ρ : t' ⟶ k) {ρ₀ : z' ⟶ k}
    (H : ρ₀ = eqToHom hz'.symm ≫ ρ) {p q : D} {p' p'' q' : D'}
    (h₀ : p'' = p') (a' : F'.obj t' = p') (b' : F'.obj z' = q')
    (cT : F'.obj k = G.obj p) (cz : F'.obj k = G.obj q) {N : p' ⟶ G.obj p} {N₀ : q' ⟶ G.obj q}
    (hN : eqToHom a' ≫ N = F'.map ρ ≫ eqToHom cT)
    (hN₀ : eqToHom b' ≫ N₀ = F'.map ρ₀ ≫ eqToHom cz)
    (e : p = q) (e' : p'' = q') : eqToHom e' ≫ N₀ = (eqToHom h₀ ≫ N) ≫ G.map (eqToHom e) := by
  subst hz' a' b' h₀ e
  simp_all

/-- The zero point of the cone over a test. -/
abbrev zeroPt (T : Over X) : T ⟶ S.H := (Over.mkIdTerminal (X := X)).from T ≫ S.zero

lemma zeroPt_left {T : Scheme.{0}} (a : T ⟶ X) : (S.zeroPt (Over.mk a)).left = a ≫ S.zero.left := by
  have h : ((Over.mkIdTerminal (X := X)).from (Over.mk a)).left = a :=
    (Category.comp_id _).symm.trans (Over.w ((Over.mkIdTerminal (X := X)).from (Over.mk a)))
  exact congrArg (· ≫ S.zero.left) h

lemma atlasTrans_objOver' (T : Over X) (d : T ⟶ S.H) (c : T.left ⟶ S.H.left) (hc : d.left = c) :
    (S.fibFunctor T).obj (S.trivialQuotObj T d) = (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨c⟩⟩) := by
  subst hc; exact (S.atlasTrans_objOver T d).symm

lemma atlasTrans_map {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {x y : (schemeStack S.H.left).toSchPseudofunctor.obj V} (φ : x ⟶ y) (h : x = y) :
    (S.atlasTrans.app V).toFunctor.map φ =
      eqToHom (congrArg (S.atlasTrans.app V).toFunctor.obj h) := by
  subst h
  obtain rfl : φ = 𝟙 _ := schemeStack_hom_subsingleton V _ _ _ _
  exact CategoryTheory.Functor.map_id _ _

lemma atlasZero_obj {T : Scheme.{0}} (a : T ⟶ X) :
    (S.atlasTrans.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a ≫ S.zero.left⟩⟩) =
      (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨a⟩⟩) :=
  (S.atlasTrans_objOver' (Over.mk a) (S.zeroPt _) (a ≫ S.zero.left) (S.zeroPt_left a)).symm.trans
    (S.zeroSectionTrans_obj a).symm

/-- Restriction of the zero point. -/
private lemma zeroPt_pull {T T' : Over X} (m : T' ⟶ T) : m ≫ S.zeroPt T = S.zeroPt T' := by
  rw [← Category.assoc]; congr 1; exact (Over.mkIdTerminal (X := X)).hom_ext _ _

private lemma zeroPull_inv {T T' : Over X} (m : T' ⟶ T) :
    (S.zeroQuotObjPullIso m).inv =
      eqToHom (congrArg (S.trivialQuotObj T') (S.zeroPt_pull m)).symm ≫
        (S.trivialQuotObjPullIso m (S.zeroPt T)).inv := rfl

private lemma zero_h1 {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ X) (m : Over.mk (f ≫ a) ⟶ Over.mk a)
    (hm : m.left = f) :
    (S.fibFunctor (Over.mk (f ≫ a))).obj (S.trivialQuotObj _ (m ≫ S.zeroPt (Over.mk a))) =
      (S.atlasTrans.app ⟨op T'⟩).toFunctor.obj ⟨⟨f ≫ a ≫ S.zero.left⟩⟩ :=
  S.atlasTrans_objOver' (Over.mk (f ≫ a)) (m ≫ S.zeroPt (Over.mk a)) (f ≫ a ≫ S.zero.left) (by
    obtain rfl : m = Over.homMk f rfl := by ext1; exact hm
    exact congrArg (f ≫ ·) (S.zeroPt_left a))

private lemma zero_h2 {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ X) (m : Over.mk (f ≫ a) ⟶ Over.mk a)
    (hm : m.left = f) :
    (S.fibFunctor (Over.mk (f ≫ a))).obj ((S.Q.map m.op.toLoc).toFunctor.obj
        (S.trivialQuotObj _ (S.zeroPt (Over.mk a)))) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((S.atlasTrans.app ⟨op T⟩).toFunctor.obj ⟨⟨a ≫ S.zero.left⟩⟩) := by
  obtain rfl : m = Over.homMk f rfl := by ext1; exact hm
  exact (S.pull_obj_fibOver _ _).symm.trans
    (congrArg (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
      (S.atlasTrans_objOver' (Over.mk a) (S.zeroPt (Over.mk a)) _ (S.zeroPt_left a)))

private lemma zero_hN {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ X) (m : Over.mk (f ≫ a) ⟶ Over.mk a)
    (hm : m.left = f) :
    eqToHom (S.zero_h1 f a m hm) ≫
        (S.atlasTrans.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨a ≫ S.zero.left⟩⟩ =
      (S.fibFunctor (Over.mk (f ≫ a))).map (S.trivialQuotObjPullIso m (S.zeroPt (Over.mk a))).inv ≫
        eqToHom (S.zero_h2 f a m hm) := by
  obtain rfl : m = Over.homMk f rfl := by ext1; exact hm
  exact S.atlasTrans_naturalityOver (Over.homMk f rfl : Over.mk (f ≫ a) ⟶ Over.mk a) (S.zeroPt (Over.mk a)) (a ≫ S.zero.left) (S.zeroPt_left a) _ _

private lemma zero_h3 {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ X) :
    (S.fibFunctor (Over.mk (f ≫ a))).obj ((S.Q.map (Over.homMk f rfl :
        Over.mk (f ≫ a) ⟶ Over.mk a).op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk a))) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩) :=
  (S.pull_obj_fibFunctor f a (S.zeroQuotObj (Over.mk a))).symm.trans
    (congrArg (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.zeroSectionTrans_obj a).symm)

private lemma atlasZero_nat {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ X)
    (h₀ : (S.atlasTrans.app ⟨op T'⟩).toFunctor.obj ⟨⟨(f ≫ a) ≫ S.zero.left⟩⟩ =
      (S.atlasTrans.app ⟨op T'⟩).toFunctor.obj ⟨⟨f ≫ a ≫ S.zero.left⟩⟩)
    (e : (S.atlasTrans.app ⟨op T⟩).toFunctor.obj ⟨⟨a ≫ S.zero.left⟩⟩ =
      (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj ⟨⟨a⟩⟩)
    (e' : (S.atlasTrans.app ⟨op T'⟩).toFunctor.obj ⟨⟨(f ≫ a) ≫ S.zero.left⟩⟩ =
      (S.zeroSectionTrans.app ⟨op T'⟩).toFunctor.obj
        (((schemeStack X).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨a⟩⟩)) :
    eqToHom e' ≫ (S.zeroSectionTrans.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨a⟩⟩ =
      (eqToHom h₀ ≫ (S.atlasTrans.naturality f.op.toLoc).hom.toNatTrans.app
          ⟨⟨a ≫ S.zero.left⟩⟩) ≫
        (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (eqToHom e) :=
  zero_gen (S.fibFunctor (Over.mk (f ≫ a)))
    (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor
    (t' := S.trivialQuotObj (Over.mk (f ≫ a)) ((Over.homMk f rfl : Over.mk (f ≫ a) ⟶ Over.mk a) ≫
      S.zeroPt (Over.mk a)))
    (z' := S.trivialQuotObj (Over.mk (f ≫ a)) (S.zeroPt (Over.mk (f ≫ a))))
    (congrArg (S.trivialQuotObj _) (S.zeroPt_pull _))
    (S.trivialQuotObjPullIso (Over.homMk f rfl : Over.mk (f ≫ a) ⟶ Over.mk a)
      (S.zeroPt (Over.mk a))).inv
    (S.zeroPull_inv (Over.homMk f rfl : Over.mk (f ≫ a) ⟶ Over.mk a))
    h₀ (S.zero_h1 f a _ rfl) (S.zeroSectionTrans_obj (f ≫ a)).symm
    (S.zero_h2 f a _ rfl) (S.zero_h3 f a) (S.zero_hN f a _ rfl)
    (S.zeroSectionTrans_naturality_app f a _ _) e e'

/-- The atlas map restricted to the zero section. -/
def atlasZeroMod : schemeStackMap S.zero.left ≫ S.atlasTrans ≅ S.zeroSectionTrans :=
  @precompIsoOfPoints X S.H.left S.Z.X.toSchPseudofunctor S.zero.left S.atlasTrans
    S.zeroSectionTrans (@atlasZero_obj X S)
    (fun {_ _} f a h₀ => S.atlasZero_nat f a h₀ (S.atlasZero_obj a) (S.atlasZero_obj (f ≫ a)))

/-! PROBE E: the intertwining isomorphism and the unit clause -/

local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m

/-- The scaled point `r • d` of the cone. -/
abbrev scalePt (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H) : T ⟶ S.H :=
  Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
    (AffineSpace.homOfVector_over _ _)) d

/-- `quotientCompare` with the action written `quotientAction.m`. -/
def compareM (T : Over X) (r : Γ(T.left, ⊤)) :
    S.fibFunctor T ⋙ S.quotientAction.m T.left r ≅ S.scaleQ T r ⋙ S.fibFunctor T :=
  S.quotientCompare T r

lemma compareM_unit (T : Over X) (x : S.Q.obj ⟨op T⟩) :
    (S.quotientAction.unitIso T.left).hom.app ((S.fibFunctor T).obj x) ≫
        (S.compareM T 1).hom.app x =
      (S.fibFunctor T).map ((S.scaleQUnitIso T).hom.app x) :=
  S.quotientAction_unitIso_app T x

/-- The scaled point, as the action of `coneScaling` on the stack of the cone. -/
lemma scaledPoint (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H) :
    (S.coneScaling.1.m T.left r).obj
        (show (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩ from ⟨⟨d.left⟩⟩) =
      ⟨⟨(S.scalePt T r d).left⟩⟩ :=
  S.coneScaling.2.2 T r d

/-- The atlas map at a scaled point. -/
lemma atlasTrans_scaledObj (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H) :
    (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((S.coneScaling.1.m T.left r).obj ⟨⟨d.left⟩⟩) =
      (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)) :=
  (congrArg (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj (S.scaledPoint T r d)).trans
    (S.atlasTrans_objOver T (S.scalePt T r d))

/-- The intertwining isomorphism, for an arbitrary endofunctor in place of the action. -/
def actIsoOf (T : Over X) (r : Γ(T.left, ⊤)) (d : T ⟶ S.H)
    (N : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩)
    (κ : S.fibFunctor T ⋙ N ≅ S.scaleQ T r ⋙ S.fibFunctor T)
    {a a' : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩}
    (hy : a' = (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T r d)))
    (ha : (S.fibFunctor T).obj (S.trivialQuotObj T d) = a) : a' ≅ N.obj a :=
  eqToIso hy ≪≫ (S.fibFunctor T).mapIso (S.trivialQuotObjScaleIso T r d).symm ≪≫
    (κ.app (S.trivialQuotObj T d)).symm ≪≫ N.mapIso (eqToIso ha)

/-- Objectwise isomorphisms out of a fibre of the stack of a scheme are natural. -/
def pointwiseNatIso {Y : Scheme.{0}} {V : LocallyDiscrete Scheme.{0}ᵒᵖ} {D : Type*} [Category D]
    (A B : (schemeStack Y).toSchPseudofunctor.obj V ⥤ D) (e : ∀ c, A.obj c ≅ B.obj c) : A ≅ B :=
  NatIso.ofComponents e (fun {c₁ c₂} φ => by
    have hc := schemeStackHom_eq φ
    rcases c₁ with ⟨⟨c₁⟩⟩; rcases c₂ with ⟨⟨c₂⟩⟩
    change c₁ = c₂ at hc; subst hc
    obtain rfl : φ = 𝟙 _ := schemeStack_hom_subsingleton V _ _ _ _
    exact (congrArg (· ≫ (e _).hom) (A.map_id _)).trans ((Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg ((e _).hom ≫ ·) (B.map_id _).symm))))

private lemma unit_gen {C D : Type*} [Category C] [Category D] (F : C ⥤ D) (M : D ⥤ D) (P : C ⥤ C)
    (υ : 𝟭 D ⟶ M) (κ : F ⋙ M ≅ P ⋙ F) {x y : C} {υ₀ : x ⟶ P.obj x}
    (hυ : υ.app (F.obj x) ≫ κ.hom.app x = F.map υ₀) (σ : P.obj x ≅ y) (h : x = y)
    (hσ : υ₀ ≫ σ.hom = eqToHom h) {a a' : D} (ha : F.obj x = a) (ha' : a = a') (hy : a' = F.obj y) :
    eqToHom ha' ≫ (eqToIso hy ≪≫ F.mapIso σ.symm ≪≫ (κ.app x).symm ≪≫
      M.mapIso (eqToIso ha)).hom = υ.app a := by
  subst ha; subst ha'
  have h1 : eqToHom h ≫ σ.inv = υ₀ := by rw [← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : eqToHom hy = F.map (eqToHom h) := by rw [eqToHom_map]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, h2,
    eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← CategoryTheory.Functor.map_comp_assoc, h1, ← hυ, Category.assoc]
  have h3 := κ.hom_inv_id_app x
  exact (congrArg (fun k => υ.app (F.obj x) ≫ κ.hom.app x ≫ k) (Category.comp_id _)).trans
    ((congrArg (υ.app (F.obj x) ≫ ·) h3).trans (Category.comp_id _))

private lemma scaleOne_obj (T : Over X) (d : T ⟶ S.H) :
    (⟨⟨d.left⟩⟩ : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T.left⟩) =
      (S.coneScaling.1.m T.left 1).obj ⟨⟨d.left⟩⟩ := by
  rw [S.coneScaling.2.2 T 1 d, S.scale_one T d]

private lemma unit_clause_gen {C₀ D : Type*} [Category C₀] [Category D] (A : C₀ ⥤ D) (m₁ : C₀ ⥤ C₀)
    (N : D ⥤ D) (υ₁ : 𝟭 C₀ ⟶ m₁) (υ : 𝟭 D ⟶ N) (θ : m₁ ⋙ A ≅ A ⋙ N) (z : C₀)
    (hz : z = m₁.obj z) (hA : A.map (υ₁.app z) = eqToHom (congrArg A.obj hz))
    (h : eqToHom (congrArg A.obj hz) ≫ θ.hom.app z = υ.app (A.obj z)) :
    A.map (υ₁.app z) ≫ θ.hom.app z = υ.app (A.obj z) := by
  rw [hA]; exact h

private lemma atlasActIso_unit_core (T : Over X) (d : T ⟶ S.H)
    (N : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩)
    (υ : 𝟭 _ ⟶ N) (κ : S.fibFunctor T ⋙ N ≅ S.scaleQ T 1 ⋙ S.fibFunctor T)
    (hυ : ∀ x, υ.app ((S.fibFunctor T).obj x) ≫ κ.hom.app x =
      (S.fibFunctor T).map ((S.scaleQUnitIso T).hom.app x))
    {a a' : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩}
    (ha : (S.fibFunctor T).obj (S.trivialQuotObj T d) = a) (ha' : a = a')
    (hy : a' = (S.fibFunctor T).obj (S.trivialQuotObj T (S.scalePt T 1 d))) :
    eqToHom ha' ≫ (S.actIsoOf T 1 d N κ hy ha).hom = υ.app a :=
  unit_gen (S.fibFunctor T) N (S.scaleQ T 1) υ κ (hυ _) (S.trivialQuotObjScaleIso T 1 d)
    (congrArg (S.trivialQuotObj T) (S.scale_one T d).symm) (S.trivialQuotObjScaleIso_unit T d)
    ha ha' hy

/-- Variant A: arbitrary N, but the real atlas objects. -/
lemma unitA (T : Over X) (d : T ⟶ S.H)
    (N : S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩ ⥤ S.Z.X.toSchPseudofunctor.obj ⟨op T.left⟩)
    (υ : 𝟭 _ ⟶ N) (κ : S.fibFunctor T ⋙ N ≅ S.scaleQ T 1 ⋙ S.fibFunctor T)
    (hυ : ∀ x, υ.app ((S.fibFunctor T).obj x) ≫ κ.hom.app x =
      (S.fibFunctor T).map ((S.scaleQUnitIso T).hom.app x))
    (h : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨d.left⟩⟩ =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((S.coneScaling.1.m T.left 1).obj ⟨⟨d.left⟩⟩)) :
    eqToHom h ≫ (S.actIsoOf T 1 d N κ (S.atlasTrans_scaledObj T 1 d)
      (S.atlasTrans_objOver T d).symm).hom = υ.app
        ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨d.left⟩⟩) :=
  S.atlasActIso_unit_core T d N υ κ hυ (S.atlasTrans_objOver T d).symm h
    (S.atlasTrans_scaledObj T 1 d)

/-- Variant B: `unitA` at the real action, stated with `actIsoOf`. -/
lemma unitB (T : Over X) (d : T ⟶ S.H)
    (h : (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨d.left⟩⟩ =
      (S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ((S.coneScaling.1.m T.left 1).obj ⟨⟨d.left⟩⟩)) :
    eqToHom h ≫ (S.actIsoOf T 1 d (S.quotientAction.m T.left 1) (S.compareM T 1)
      (S.atlasTrans_scaledObj T 1 d) (S.atlasTrans_objOver T d).symm).hom =
      (S.quotientAction.unitIso T.left).hom.app
        ((S.atlasTrans.app ⟨op T.left⟩).toFunctor.obj ⟨⟨d.left⟩⟩) :=
  S.unitA T d (S.quotientAction.m T.left 1) (S.quotientAction.unitIso T.left).hom
    (S.compareM T 1) (S.compareM_unit T) h

/-- The intertwining isomorphism at a point `c` over its own test. -/
def atlasActAt (T : Scheme.{0}) (r : Γ(T, ⊤)) (c : (schemeStack S.H.left).toSchPseudofunctor.obj ⟨op T⟩) :
    (S.coneScaling.1.m T r ⋙ (S.atlasTrans.app ⟨op T⟩).toFunctor).obj c ≅
      ((S.atlasTrans.app ⟨op T⟩).toFunctor ⋙ S.quotientAction.m T r).obj c :=
  let Tm := Over.mk (schemeStackObj c ≫ S.H.hom)
  let d : Tm ⟶ S.H := Over.homMk (schemeStackObj c) rfl
  S.actIsoOf Tm r d (S.quotientAction.m Tm.left r) (S.compareM Tm r)
    (S.atlasTrans_scaledObj Tm r d) (S.atlasTrans_objOver Tm d).symm

/-- The intertwining natural isomorphism. -/
def atlasActMod (T : Scheme.{0}) (r : Γ(T, ⊤)) :
    S.coneScaling.1.m T r ⋙ (S.atlasTrans.app ⟨op T⟩).toFunctor ≅
      (S.atlasTrans.app ⟨op T⟩).toFunctor ⋙ S.quotientAction.m T r :=
  pointwiseNatIso _ _ (S.atlasActAt T r)

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

end

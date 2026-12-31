module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.isom_family
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.sch_points
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-!
# The arrows between named points given by a scheme of isomorphisms
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

/-- A map of schemes followed by a map to a stack sends a point to the value of the map to the
stack at its image. -/
theorem coGrothendieck_obj_vcomp_sch {G : SchPseudofunctor.{u}} {N M V : Scheme.{u}} (g : N ⟶ M)
    (s : (schemeStack N).toSchPseudofunctor ⟶ (schemeStack M).toSchPseudofunctor)
    (hs : s = ofPresheafHom (yoneda.map g)) (b : (schemeStack M).toSchPseudofunctor ⟶ G)
    (x : V ⟶ N) :
    (CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp s b)).obj ⟨V, mapObj x⟩ =
      (CoGrothendieck.map b).obj ⟨V, mapObj (x ≫ g)⟩ :=
  congrArg (fun z => (⟨V, (b.app ⟨op V⟩).toFunctor.obj z⟩ : G.CoGrothendieck))
    (app_mapObj_of_eq_sch g s hs x)

/-- On total categories, a map of schemes followed by a map to a stack sends the arrow given by `f`
between two points to the arrow given by `f` between their images. -/
theorem map_sch_vcomp_stackArrow {G : SchPseudofunctor.{u}} {N M V W : Scheme.{u}} (g : N ⟶ M)
    (s : (schemeStack N).toSchPseudofunctor ⟶ (schemeStack M).toSchPseudofunctor)
    (hs : s = ofPresheafHom (yoneda.map g)) (b : (schemeStack M).toSchPseudofunctor ⟶ G)
    (f : V ⟶ W) (x : V ⟶ N) (y : W ⟶ N) (h : f ≫ y = x) :
    (CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp s b)).map (stackArrow f x y h) =
      eqToHom (coGrothendieck_obj_vcomp_sch g s hs b x) ≫
        (CoGrothendieck.map b).map (stackArrow f (x ≫ g) (y ≫ g)
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) h))) ≫
        eqToHom (coGrothendieck_obj_vcomp_sch g s hs b y).symm := by
  have e := Functor.congr_hom
    (show CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp s b) =
      CoGrothendieck.map s ⋙ CoGrothendieck.map b from CoGrothendieck.map_comp_eq s b)
    (stackArrow f x y h)
  have k := (comp_eqToHom_iff _ _ _).mp (map_sch_stackArrow g s hs f x y h)
  rw [e, Functor.comp_map, k]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private theorem square_of_square {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ X₁' X₂' Y₁' Y₂' : C}
    (u : X₁ ⟶ Y₁) (v : X₂ ⟶ Y₂) (α : X₁' ⟶ X₂') (β : Y₁' ⟶ Y₂') (e₁ : X₁ = X₁')
    (e₂ : Y₁ = Y₁') (e₃ : X₂' = X₂) (e₄ : Y₂' = Y₂)
    (k : u ≫ eqToHom e₂ ≫ β ≫ eqToHom e₄ = (eqToHom e₁ ≫ α ≫ eqToHom e₃) ≫ v)
    (a₁ : X₁' = X₁) (b₁ : Y₁ = Y₁') (a₂ : X₂' = X₂) (b₂ : Y₂ = Y₂') :
    (eqToHom a₁ ≫ u ≫ eqToHom b₁) ≫ β = α ≫ eqToHom a₂ ≫ v ≫ eqToHom b₂ := by
  subst e₁ e₂ e₃ e₄
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at k ⊢
  exact k

private theorem heq_of_eqToIso_conj {C : Type*} [Category* C] {X Y X' Y' Z W : C} (h₁ : X = X')
    (h₂ : Y = Y') (i : X ≅ Y) (i' : X' ≅ Y') (a : Z = X) (b : Y = W) (a' : Z = X') (b' : Y' = W)
    (h : eqToIso a ≪≫ i ≪≫ eqToIso b = eqToIso a' ≪≫ i' ≪≫ eqToIso b') : HEq i i' := by
  subst a b h₁ h₂
  refine heq_of_eq (Iso.ext ?_)
  simpa using congrArg Iso.hom h

/-- A scheme which represents the isomorphisms between two maps to a stack, over a scheme with two
maps to the sources, carries isomorphisms between the values at any names of the two points of the
source. They commute with restriction, determine the point, and give every isomorphism. -/
theorem exists_isomArrows {G : SchPseudofunctor.{u}} {A B P V : Scheme.{u}}
    (g : P ⟶ A) (g' : P ⟶ B)
    (s : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor)
    (hs : s = ofPresheafHom (yoneda.map g))
    (t : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)
    (ht : t = ofPresheafHom (yoneda.map g'))
    (a : (schemeStack A).toSchPseudofunctor ⟶ G) (b : (schemeStack B).toSchPseudofunctor ⟶ G)
    (q : V ⟶ P)
    (E : yoneda.obj V ≅ isomPointwise (Pseudofunctor.StrongTrans.vcomp s a)
      (Pseudofunctor.StrongTrans.vcomp t b))
    (he : E.hom ≫ isomPointwiseToBase _ _ = yoneda.map q) :
    ∃ ρ : ∀ {Q : Scheme.{u}} (y : Q ⟶ V) (p : Q ⟶ A) (p' : Q ⟶ B), y ≫ q ≫ g = p →
        y ≫ q ≫ g' = p' →
        ((a.app ⟨op Q⟩).toFunctor.obj (mapObj p) ≅ (b.app ⟨op Q⟩).toFunctor.obj (mapObj p')),
      (∀ {Q Q' : Scheme.{u}} (f : Q' ⟶ Q) (y : Q ⟶ V) (y₁ : Q' ⟶ V) (_ : f ≫ y = y₁)
          (p : Q ⟶ A) (p' : Q ⟶ B) (hp : y ≫ q ≫ g = p) (hp' : y ≫ q ≫ g' = p')
          (p₁ : Q' ⟶ A) (p₁' : Q' ⟶ B) (hp₁ : y₁ ≫ q ≫ g = p₁) (hp₁' : y₁ ≫ q ≫ g' = p₁')
          (h₁ : f ≫ p = p₁) (h₂ : f ≫ p' = p₁'),
        (CoGrothendieck.ι G Q').map (ρ y₁ p₁ p₁' hp₁ hp₁').hom ≫
            (CoGrothendieck.map b).map (stackArrow f p₁' p' h₂) =
          (CoGrothendieck.map a).map (stackArrow f p₁ p h₁) ≫
            (CoGrothendieck.ι G Q).map (ρ y p p' hp hp').hom) ∧
      (∀ {Q : Scheme.{u}} (y y' : Q ⟶ V) (p : Q ⟶ A) (p' : Q ⟶ B) (hp : y ≫ q ≫ g = p)
          (hp' : y ≫ q ≫ g' = p') (k : y' ≫ q ≫ g = p) (k' : y' ≫ q ≫ g' = p'), y ≫ q = y' ≫ q →
        ρ y p p' hp hp' = ρ y' p p' k k' → y = y') ∧
      ∀ {Q : Scheme.{u}} (z : Q ⟶ P) (p : Q ⟶ A) (p' : Q ⟶ B) (_ : z ≫ g = p) (_ : z ≫ g' = p')
          (j : (a.app ⟨op Q⟩).toFunctor.obj (mapObj p) ≅ (b.app ⟨op Q⟩).toFunctor.obj (mapObj p')),
        ∃ (y : Q ⟶ V) (hp : y ≫ q ≫ g = p) (hp' : y ≫ q ≫ g' = p'), y ≫ q = z ∧
          ρ y p p' hp hp' = j := by
  obtain ⟨ρ, hn, hi, hsur⟩ := exists_isomFamily _ _ q E he
  have ha : ∀ {Q : Scheme.{u}} (z : Q ⟶ P) (p : Q ⟶ A), z ≫ g = p →
      ((Pseudofunctor.StrongTrans.vcomp s a).app ⟨op Q⟩).toFunctor.obj (mapObj z) =
        (a.app ⟨op Q⟩).toFunctor.obj (mapObj p) := by
    intro Q z p h
    subst h
    exact congrArg (a.app ⟨op Q⟩).toFunctor.obj (app_mapObj_of_eq_sch g s hs z)
  have hb : ∀ {Q : Scheme.{u}} (z : Q ⟶ P) (p : Q ⟶ B), z ≫ g' = p →
      ((Pseudofunctor.StrongTrans.vcomp t b).app ⟨op Q⟩).toFunctor.obj (mapObj z) =
        (b.app ⟨op Q⟩).toFunctor.obj (mapObj p) := by
    intro Q z p h
    subst h
    exact congrArg (b.app ⟨op Q⟩).toFunctor.obj (app_mapObj_of_eq_sch g' t ht z)
  refine ⟨fun {Q} y p p' hp hp' =>
    eqToIso (ha (y ≫ q) p ((Category.assoc _ _ _).trans hp)).symm ≪≫ ρ y ≪≫
      eqToIso (hb (y ≫ q) p' ((Category.assoc _ _ _).trans hp')), ?_, ?_, ?_⟩
  · intro Q Q' f y y₁ hy p p' hp hp' p₁ p₁' hp₁ hp₁' h₁ h₂
    subst hy
    obtain rfl : (y ≫ q) ≫ g = p := (Category.assoc _ _ _).trans hp
    obtain rfl : (y ≫ q) ≫ g' = p' := (Category.assoc _ _ _).trans hp'
    obtain rfl : ((f ≫ y) ≫ q) ≫ g = p₁ := (Category.assoc _ _ _).trans hp₁
    obtain rfl : ((f ≫ y) ≫ q) ≫ g' = p₁' := (Category.assoc _ _ _).trans hp₁'
    have k := hn f y
    rw [map_sch_vcomp_stackArrow g' t ht b, map_sch_vcomp_stackArrow g s hs a] at k
    simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp, eqToHom_map]
    exact square_of_square _ _ _ _ _ _ _ _ k _ _ _ _
  · intro Q y y' p p' hp hp' k k' hq h
    refine hi y y' hq (heq_of_eqToIso_conj ?_ ?_ _ _ _ _ _ _ h)
    · rw [hq]
    · rw [hq]
  · intro Q z p p' hz hz' j
    obtain ⟨y, hy, hρ⟩ := hsur z
      (eqToIso (ha z p hz) ≪≫ j ≪≫ eqToIso (hb z p' hz').symm)
    subst hy
    refine ⟨y, (Category.assoc _ _ _).symm.trans hz, (Category.assoc _ _ _).symm.trans hz', rfl, ?_⟩
    dsimp only
    rw [eq_of_heq hρ]
    apply Iso.ext
    simp

/-- An isomorphism between the values of two maps to a stack at two points of a scheme gives a
two-cell between the composites of the points with the maps. -/
theorem nonempty_sch_cell {G : SchPseudofunctor.{u}} {A B I : Scheme.{u}}
    (a : (schemeStack A).toSchPseudofunctor ⟶ G) (b : (schemeStack B).toSchPseudofunctor ⟶ G)
    (f : I ⟶ A) (g : I ⟶ B)
    (s : (schemeStack I).toSchPseudofunctor ⟶ (schemeStack A).toSchPseudofunctor)
    (hs : s = ofPresheafHom (yoneda.map f))
    (t : (schemeStack I).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)
    (ht : t = ofPresheafHom (yoneda.map g))
    (φ : (a.app ⟨op I⟩).toFunctor.obj (mapObj f) ≅ (b.app ⟨op I⟩).toFunctor.obj (mapObj g)) :
    Nonempty (@Iso ((schemeStack I).toSchPseudofunctor ⟶ G)
      (Pseudofunctor.StrongTrans.homCategory) (Pseudofunctor.StrongTrans.vcomp s a)
      (Pseudofunctor.StrongTrans.vcomp t b)) := by
  have hz : (Pseudofunctor.ofPresheaf.objEquiv (op I)).symm (𝟙 I) = mapObj (𝟙 I) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op I)).injective
    simp [Pseudofunctor.ofPresheaf.objEquiv, mapObj_eq]
  have key : ∀ {N : Scheme.{u}} (c : (schemeStack N).toSchPseudofunctor ⟶ G) (h : I ⟶ N)
      (w : (schemeStack I).toSchPseudofunctor ⟶ (schemeStack N).toSchPseudofunctor)
      (_ : w = ofPresheafHom (yoneda.map h)),
      (Pseudofunctor.yonedaEquiv G I).functor.obj (Pseudofunctor.StrongTrans.vcomp w c) =
        (c.app ⟨op I⟩).toFunctor.obj (mapObj h) := by
    intro N c h w hw
    rw [Pseudofunctor.yonedaEquiv_functor, Pseudofunctor.yonedaEvaluation_obj]
    change (c.app ⟨op I⟩).toFunctor.obj ((w.app ⟨op I⟩).toFunctor.obj _) = _
    congr 1
    rw [hz, app_mapObj_of_eq_sch h w hw, Category.id_comp]
  exact ⟨(Pseudofunctor.yonedaEquiv G I).functor.preimageIso
    (eqToIso (key a f s hs) ≪≫ φ ≪≫ eqToIso (key b g t ht).symm)⟩

end HodgeAtoms

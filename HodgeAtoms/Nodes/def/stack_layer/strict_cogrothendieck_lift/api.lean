module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import all HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v v₁ u' u₁

variable {C : Type u'} [Category.{v} C] {K K' : Cᵒᵖ ⥤ Cat.{w, w'}} {D : Type u₁}
  [Category.{v₁} D] {D₂ : Type*} [Category D₂] {β : D₂ ⥤ C}

/-- Cancel transports between two composites that agree up to one transport in the middle. -/
private theorem comp_eqToHom_aux {E : Type*} [Category* E] {a b b' c c₁ c₂ d d₁ f f₁ f₂ : E}
    (x : a ⟶ b) (e₀ : b = b') (y : b' ⟶ c) (z : a ⟶ d) (w : d ⟶ f) (e : f = c)
    (k : x ≫ eqToHom e₀ ≫ y = z ≫ w ≫ eqToHom e) (h₁ : c = c₁) (h₂ : c₁ = c₂) (h₃ : d = d₁)
    (h₄ : d₁ = d) (h₅ : f = f₁) (h₆ : f₁ = f₂) (h₇ : f₂ = c₂) :
    (x ≫ eqToHom e₀) ≫ (y ≫ eqToHom h₁) ≫ eqToHom h₂ =
      ((z ≫ eqToHom h₃) ≫ (eqToHom h₄ ≫ w ≫ eqToHom h₅) ≫ eqToHom h₆) ≫ eqToHom h₇ := by
  subst_vars
  simpa using k

/-- A map of strict diagrams carries the functor of lifting data to the functor of other lifting
data when the points are compatibly isomorphic; the isomorphism lies over identities. -/
theorem StrictLiftData.exists_mapIso (κ : K ⟶ K') (m : D ⥤ D₂) (L : StrictLiftData K (m ⋙ β))
    (M : StrictLiftData K' β) (hK : ∀ c, IsGroupoid (K'.obj c))
    (ξ : ∀ d, (κ.app (op ((m ⋙ β).obj d))).toFunctor.obj (L.pt d) ⟶ M.pt (m.obj d))
    (h : ∀ {a b : D} (f : a ⟶ b)
      (e : (κ.app (op ((m ⋙ β).obj a))).toFunctor.obj
          ((K.map ((m ⋙ β).map f).op).toFunctor.obj (L.pt b)) =
        (K'.map ((m ⋙ β).map f).op).toFunctor.obj
          ((κ.app (op ((m ⋙ β).obj b))).toFunctor.obj (L.pt b))),
      (κ.app (op ((m ⋙ β).obj a))).toFunctor.map (L.hom f) ≫ eqToHom e ≫
        (K'.map ((m ⋙ β).map f).op).toFunctor.map (ξ b) = ξ a ≫ M.hom (m.map f)) :
    ∃ N : L.functor ⋙ Pseudofunctor.CoGrothendieck.map
          ((𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans κ) ≅ m ⋙ M.functor,
      ∀ d, ∃ e, (N.hom.app d).base = eqToHom e := by
  have hid : ∀ (c : C) (x : K'.obj (op c)), (K'.map (𝟙 c).op).toFunctor.obj x = x := fun c x => by
    rw [op_id, K'.map_id]
    rfl
  have hmap : ∀ (c : C) {x y : K'.obj (op c)} (m : x ⟶ y),
      (K'.map (𝟙 c).op).toFunctor.map m = eqToHom (hid c x) ≫ m ≫ eqToHom (hid c y).symm :=
    fun c x y m => Functor.congr_hom (congrArg Cat.Hom.toFunctor
      ((congrArg K'.map (op_id (X := c))).trans (K'.map_id _))) m
  let F := L.functor ⋙ Pseudofunctor.CoGrothendieck.map
    ((𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans κ)
  let app : ∀ d, F.obj d ⟶ (m ⋙ M.functor).obj d := fun d =>
    ⟨𝟙 ((m ⋙ β).obj d), ξ d ≫ eqToHom (hid _ (M.pt (m.obj d))).symm⟩
  have hiso : ∀ d, IsIso (app d) := fun d => by
    have : ∀ c, IsGroupoid ((strictPseudofunctor K').obj c) := fun c => hK c.as
    have hb : IsIso ((Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor K')).map (app d)) :=
      inferInstanceAs (IsIso (𝟙 ((m ⋙ β).obj d)))
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor K'))
      ((Pseudofunctor.CoGrothendieck.forget (strictPseudofunctor K')).map (app d)) (app d)
  refine ⟨NatIso.ofComponents (fun d => @asIso _ _ _ _ (app d) (hiso d)) (fun {a b} f => ?_),
    fun d => ⟨rfl, rfl⟩⟩
  change F.map f ≫ app b = app a ≫ (m ⋙ M.functor).map f
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
  have hn : ∀ x : K.obj (op ((m ⋙ β).obj b)), ∃ e,
      (((𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans κ).naturality
        ((m ⋙ β).map f).op.toLoc).hom.toNatTrans.app x = eqToHom e := by
    intro x
    refine ⟨?_, ?_⟩
    · exact congrArg (fun T : K.obj (op ((m ⋙ β).obj b)) ⟶ K'.obj (op ((m ⋙ β).obj a)) => T.toFunctor.obj x)
        (κ.naturality ((m ⋙ β).map f).op)
    · rw [Pseudofunctor.mapNatTrans_naturality]
      have hm : ∀ {x y z : Cat.{w, w'}} (u : x ⟶ y) (v : y ⟶ z),
          (𝟭 Cat.{w, w'}).toPseudofunctor'.mapComp u.toLoc v.toLoc = Iso.refl _ := fun u v => by
        rfl
      simp only [Pseudofunctor.isoMapOfCommSq, Pseudofunctor.mapComp', map₂Iso_eqToIso']
      rw [hm, hm]
      have id2 : ∀ {X Y : Cat.{w, w'}} {p q : X ⟶ Y} (hpq : p = q) (y : X),
          (𝟙 p ≫ eqToHom hpq ≫ 𝟙 q : p ⟶ q).toNatTrans.app y =
            eqToHom (by rw [hpq]) := fun hpq y => by
        subst hpq
        simp
      exact id2 (κ.naturality ((m ⋙ β).map f).op) x
  obtain ⟨e₀, he₀⟩ := hn (L.pt b)
  have k := h f e₀
  have h1 := strictPseudofunctor_map_comp_fiber K' (F.map f) (app b) (F.map f ≫ app b) rfl
    (𝟭 (K'.obj (op ((m ⋙ β).obj a)))) (by
      change _ = (K'.map ((F.map f).base ≫ (app b).base).op).toFunctor.obj _
      rw [op_comp, K'.map_comp]
      rfl)
  have h2 := strictPseudofunctor_map_comp_fiber K' (app a) ((m ⋙ M.functor).map f)
    (app a ≫ (m ⋙ M.functor).map f) rfl (𝟭 (K'.obj (op ((m ⋙ β).obj a)))) (by
      change _ = (K'.map ((app a).base ≫ ((m ⋙ M.functor).map f).base).op).toFunctor.obj _
      rw [op_comp, K'.map_comp]
      rfl)
  refine h1.trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ eqToHom (by
    rw [show (app a ≫ (m ⋙ M.functor).map f).base = (F.map f ≫ app b).base from
      (Category.id_comp _).trans (Category.comp_id _).symm]
    rfl)) h2.symm)
  change (((κ.app (op ((m ⋙ β).obj a))).toFunctor.map (L.hom f) ≫
        (((𝟭 Cat.{w, w'}).toPseudofunctor'.mapNatTrans κ).naturality
          ((m ⋙ β).map f).op.toLoc).hom.toNatTrans.app (L.pt b)) ≫
      (K'.map ((m ⋙ β).map f).op).toFunctor.map (ξ b ≫ eqToHom (hid _ (M.pt (m.obj b))).symm) ≫ eqToHom _) =
    ((ξ a ≫ eqToHom (hid _ (M.pt (m.obj a))).symm) ≫
      (K'.map (𝟙 ((m ⋙ β).obj a)).op).toFunctor.map (M.hom (m.map f)) ≫ eqToHom _) ≫ eqToHom _
  rw [he₀]
  refine (congrArg (fun t => (_ ≫ eqToHom e₀) ≫ t ≫ _)
    (((K'.map ((m ⋙ β).map f).op).toFunctor.map_comp _ _).trans
      (congrArg (_ ≫ ·) (eqToHom_map _ _)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => ((_ ≫ eqToHom _) ≫ t ≫ _) ≫ _)
    (hmap ((m ⋙ β).obj a) (M.hom (m.map f)))).symm
  exact comp_eqToHom_aux _ e₀ _ _ _ rfl (k.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm)) _ _ _ _ _ _ _

end HodgeAtoms.Stack

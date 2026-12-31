module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import HodgeAtoms.Nodes.def.stack_layer.space_representation
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.baseChangeToComp
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase

/-! # The map `A ×_B h_Z ⟶ A ×_C h_T` on isomorphism classes -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {A B C : SchPseudofunctor.{u}} {f : A.StrongTrans B} {g : B.StrongTrans C}
  {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans C} {Z : Scheme.{u}}

/-- If `B ×_C h_T` is represented by a space and `B` has groupoid fibres, then `g` is injective on
parallel morphisms into the first component of any object of `B ×_C h_T`. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection"]
theorem SpaceRep.map_injective_of_groupoid (R : SpaceRep g t) (hB : IsGroupoidValued B)
    {b : Scheme.{u}ᵒᵖ} (c : CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    {β : B.obj ⟨b⟩} (φ φ' : β ⟶ c.fst)
    (h : (g.app ⟨b⟩).toFunctor.map φ = (g.app ⟨b⟩).toFunctor.map φ') : φ = φ' := by
  have : IsGroupoid (B.obj ⟨b⟩) := hB b.unop
  have : IsIso φ := IsGroupoid.all_isIso φ
  let x : CategoricalPullback (g.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    ⟨β, c.snd, (g.app ⟨b⟩).toFunctor.mapIso (asIso φ) ≪≫ c.iso⟩
  let m : x ⟶ c := ⟨φ, 𝟙 _, by simp [x]⟩
  let m' : x ⟶ c := ⟨φ', 𝟙 _, by simp [x, h]⟩
  have := (R.subsingleton_hom b x c).elim m m'
  exact congrArg CategoricalPullback.Hom.fst this

/-- Isomorphic objects of `A ×_B h_Z` have isomorphic images in `A ×_C h_T`. -/
theorem baseChangeToComp_iso
    (c₀ : CategoricalPullback (g.app ⟨op Z⟩).toFunctor (t.app ⟨op Z⟩).toFunctor)
    {b : Scheme.{u}ᵒᵖ}
    {d d' : CategoricalPullback (f.app ⟨b⟩).toFunctor ((pointTrans B Z c₀.fst).app ⟨b⟩).toFunctor}
    (e : d ≅ d') :
    Nonempty (baseChangeToComp f g t c₀ d ≅ baseChangeToComp f g t c₀ d') := by
  obtain ⟨a, ⟨⟨s⟩⟩, i⟩ := d
  obtain ⟨a', ⟨⟨s'⟩⟩, i'⟩ := d'
  obtain rfl : s = s' := hom_eq (yoneda.obj Z) (T := b.unop) e.hom.snd
  have hsnd : e.hom.snd = 𝟙 _ := Discrete.hom_eq
  have hw := e.hom.w
  rw [hsnd] at hw
  have hw' : (f.app ⟨b⟩).toFunctor.map e.hom.fst ≫ i'.hom = i.hom :=
    hw.trans ((congrArg (i.hom ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
  let G := (g.app ⟨b⟩).toFunctor
  have hG : G.map ((f.app ⟨b⟩).toFunctor.map e.hom.fst) ≫ G.map i'.hom = G.map i.hom := by
    rw [← G.map_comp, hw']
  refine ⟨CategoricalPullback.mkIso ((CategoricalPullback.π₁ _ _).mapIso e) (Iso.refl _) ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hG).trans ?_)
  exact (Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id (t.app ⟨b⟩).toFunctor _).symm)

/-- Over the same point of `h_Z`, objects of `A ×_B h_Z` with isomorphic images in `A ×_C h_T` are
isomorphic. -/
theorem baseChangeToComp_reflect (R : SpaceRep g t) (hB : IsGroupoidValued B)
    (c₀ : CategoricalPullback (g.app ⟨op Z⟩).toFunctor (t.app ⟨op Z⟩).toFunctor)
    {b : Scheme.{u}ᵒᵖ}
    {d d' : CategoricalPullback (f.app ⟨b⟩).toFunctor ((pointTrans B Z c₀.fst).app ⟨b⟩).toFunctor}
    (hs : pt (yoneda.obj Z) (T := b.unop) d.snd = pt (yoneda.obj Z) (T := b.unop) d'.snd)
    (e : baseChangeToComp f g t c₀ d ≅ baseChangeToComp f g t c₀ d') : Nonempty (d ≅ d') := by
  obtain ⟨a, ⟨⟨s⟩⟩, i⟩ := d
  obtain ⟨a', ⟨⟨s'⟩⟩, i'⟩ := d'
  obtain rfl : s = s' := hs
  let cs := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show op Z ⟶ b from s.op)).obj c₀
  let G := (g.app ⟨b⟩).toFunctor
  let α : a ⟶ a' := e.hom.fst
  have hsnd : e.hom.snd = 𝟙 _ := Discrete.hom_eq
  have hw : G.map ((f.app ⟨b⟩).toFunctor.map α) ≫ G.map i'.hom ≫ cs.iso.hom =
      (G.map i.hom ≫ cs.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map e.hom.snd := e.hom.w
  have hT : (t.app ⟨b⟩).toFunctor.map e.hom.snd = 𝟙 _ :=
    (congrArg (t.app ⟨b⟩).toFunctor.map hsnd).trans (CategoryTheory.Functor.map_id _ _)
  have hw₂ : G.map ((f.app ⟨b⟩).toFunctor.map α ≫ i'.hom) = G.map i.hom := by
    rw [G.map_comp]
    refine (cancel_mono cs.iso.hom).1 ?_
    exact (Category.assoc _ _ _).trans
      (hw.trans ((congrArg (_ ≫ ·) hT).trans (Category.comp_id _)))
  have hfin : (f.app ⟨b⟩).toFunctor.map α ≫ i'.hom = i.hom :=
    R.map_injective_of_groupoid hB cs _ _ hw₂
  refine ⟨CategoricalPullback.mkIso ((CategoricalPullback.π₁ _ _).mapIso e) (Iso.refl _) ?_⟩
  exact hfin.trans ((Category.comp_id _).symm.trans
    (congrArg (i.hom ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))

/-- An object of `A ×_C h_T` whose image in `B ×_C h_T` is the restriction of `c₀` along `s` comes
from an object of `A ×_B h_Z` over `s`. -/
theorem exists_baseChangeToComp_iso
    (c₀ : CategoricalPullback (g.app ⟨op Z⟩).toFunctor (t.app ⟨op Z⟩).toFunctor)
    {b : Scheme.{u}ᵒᵖ}
    (c : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
    (s : b.unop ⟶ Z)
    (e : (compFibreToBase f g t b).obj c ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show op Z ⟶ b from s.op)).obj c₀) :
    ∃ d : CategoricalPullback (f.app ⟨b⟩).toFunctor ((pointTrans B Z c₀.fst).app ⟨b⟩).toFunctor,
      pt (yoneda.obj Z) (T := b.unop) d.snd = s ∧ Nonempty (baseChangeToComp f g t c₀ d ≅ c) := by
  let d : CategoricalPullback (f.app ⟨b⟩).toFunctor ((pointTrans B Z c₀.fst).app ⟨b⟩).toFunctor :=
    ⟨c.fst, (show ULift.{u + 1} (Discrete (b.unop ⟶ Z)) from ⟨⟨s⟩⟩),
      (CategoricalPullback.π₁ _ _).mapIso e⟩
  refine ⟨d, rfl, ⟨CategoricalPullback.mkIso (Iso.refl _)
    ((CategoricalPullback.π₂ _ _).mapIso e).symm ?_⟩⟩
  let G := (g.app ⟨b⟩).toFunctor
  let cs := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show op Z ⟶ b from s.op)).obj c₀
  have hw : G.map e.hom.fst ≫ cs.iso.hom = c.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map e.hom.snd :=
    e.hom.w
  have hinv : (t.app ⟨b⟩).toFunctor.map e.hom.snd ≫ (t.app ⟨b⟩).toFunctor.map e.inv.snd = 𝟙 _ := by
    rw [← (t.app ⟨b⟩).toFunctor.map_comp]
    exact (congrArg (t.app ⟨b⟩).toFunctor.map
      (congrArg CategoricalPullback.Hom.snd e.hom_inv_id)).trans
        (CategoryTheory.Functor.map_id _ _)
  change ((f.vcomp g).app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom =
    (G.map e.hom.fst ≫ cs.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map e.inv.snd
  refine (congrArg (· ≫ c.iso.hom) (CategoryTheory.Functor.map_id _ _)).trans
    ((Category.id_comp _).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ (t.app ⟨b⟩).toFunctor.map e.inv.snd) hw).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Category.comp_id _).symm.trans (congrArg (c.iso.hom ≫ ·) hinv.symm)

/-- The image in `B ×_C h_T` of `baseChangeToComp c₀ d` is the restriction of `c₀` along the
point of `h_Z` underlying `d`. -/
theorem compFibreToBase_baseChangeToComp
    (c₀ : CategoricalPullback (g.app ⟨op Z⟩).toFunctor (t.app ⟨op Z⟩).toFunctor)
    {b : Scheme.{u}ᵒᵖ}
    (d : CategoricalPullback (f.app ⟨b⟩).toFunctor ((pointTrans B Z c₀.fst).app ⟨b⟩).toFunctor) :
    Nonempty ((compFibreToBase f g t b).obj (baseChangeToComp f g t c₀ d) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t
        (show op Z ⟶ b from (pt (yoneda.obj Z) (T := b.unop) d.snd).op)).obj c₀) :=
  ⟨CategoricalPullback.mkIso d.iso (Iso.refl _) ((Category.comp_id _).symm.trans
    (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id (t.app ⟨b⟩).toFunctor _).symm))⟩

end HodgeAtoms.Stack

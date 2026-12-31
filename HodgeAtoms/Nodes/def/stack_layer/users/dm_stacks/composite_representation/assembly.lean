module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

/-! # The fibres of `A ×_C h_T` are thin with a small set of isomorphism classes -/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

variable {A B C : SchPseudofunctor.{u}} {f : A.StrongTrans B} {g : B.StrongTrans C}
  {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans C}

/-- The fibres of `A ×_C h_T` have at most one morphism between two objects. -/
@[blueprint "def.stack_layer.users.dm_stacks.composite_representation.assembly"]
theorem compFibre_subsingleton (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (R : SpaceRep g t) (b : Scheme.{u}ᵒᵖ)
    (c d : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    Subsingleton (c ⟶ d) := by
  obtain ⟨hA, hB, hrep⟩ := hf
  have hfaith : ∀ {a a' : A.obj ⟨b⟩} (α α' : a ⟶ a'),
      (f.app ⟨b⟩).toFunctor.map α = (f.app ⟨b⟩).toFunctor.map α' → α = α' := by
    intro a a' α α' h
    have : IsGroupoid (A.obj ⟨b⟩) := hA b.unop
    have : IsIso α := IsGroupoid.all_isIso α
    obtain ⟨S, -⟩ := hrep b.unop (pointTrans B b.unop ((f.app ⟨b⟩).toFunctor.obj a'))
    let w := pointTrans B b.unop ((f.app ⟨b⟩).toFunctor.obj a')
    let p₀ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩ :=
      (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 _⟩⟩)
    let e : (f.app ⟨b⟩).toFunctor.obj a' ≅ (w.app ⟨b⟩).toFunctor.obj p₀ :=
      ((Cat.Hom.toNatIso (B.mapId ⟨b⟩)).app _).symm
    let d' : CategoricalPullback (f.app ⟨b⟩).toFunctor (w.app ⟨b⟩).toFunctor := ⟨a', p₀, e⟩
    let d₀ : CategoricalPullback (f.app ⟨b⟩).toFunctor (w.app ⟨b⟩).toFunctor :=
      ⟨a, p₀, (f.app ⟨b⟩).toFunctor.mapIso (asIso α) ≪≫ e⟩
    have hid : (w.app ⟨b⟩).toFunctor.map (𝟙 p₀) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    let m : d₀ ⟶ d' := ⟨α, 𝟙 p₀, (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm)⟩
    let m' : d₀ ⟶ d' := ⟨α', 𝟙 p₀, (congrArg (· ≫ e.hom) h.symm).trans
      ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm))⟩
    exact congrArg CategoricalPullback.Hom.fst ((S.subsingleton_hom b d₀ d').elim m m')
  exact ⟨fun p q => CategoricalPullback.hom_ext
    (hfaith _ _ (congrArg CategoricalPullback.Hom.fst ((R.subsingleton_hom b _ _).elim
      ((compFibreToBase f g t b).map p) ((compFibreToBase f g t b).map q))))
    Discrete.hom_eq⟩

/-- Every morphism in a categorical pullback of two groupoids is an isomorphism. -/
theorem compFibre_isIso {X : Type u} {Y : Type u} {Z : Type u}
    [Category.{v} X] [Category.{v} Y] [Category.{v} Z] [IsGroupoid X] [IsGroupoid Y]
    (F : X ⥤ Z) (G : Y ⥤ Z) {c d : CategoricalPullback F G} (k : c ⟶ d) : IsIso k :=
  (CategoricalPullback.isIso_iff F G k).mpr ⟨IsGroupoid.all_isIso k.fst, IsGroupoid.all_isIso k.snd⟩

/-- The isomorphism classes of a fibre of `A ×_C h_T` form a `u`-small set. -/
theorem compFibre_small (hf : IsRepresentableWith (HoldsViaSome @Etale) f)
    (R : SpaceRep g t) (b : Scheme.{u}ᵒᵖ) :
    Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) := by
  classical
  let π : Quotient (isIsomorphicSetoid
      (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) →
      R.space.obj b :=
    Quotient.lift (fun c => R.pointOf ((compFibreToBase f g t b).obj c))
      (fun c d h => (R.pointOf_eq_iff).2
        ⟨(compFibreToBase f g t b).mapIso (Classical.choice (show Nonempty (c ≅ d) from h))⟩)
  have hfib : ∀ x, Small.{u} {q // π q = x} := by
    intro x
    obtain ⟨S, -⟩ := hf.2.2 b.unop (pointTrans B b.unop (R.objOf x).fst)
    have hex : ∀ q : {q // π q = x}, ∃ d : CategoricalPullback (f.app ⟨b⟩).toFunctor
        ((pointTrans B b.unop (R.objOf x).fst).app ⟨b⟩).toFunctor,
        pt (yoneda.obj b.unop) (T := b.unop) d.snd = 𝟙 _ ∧
          Nonempty (baseChangeToComp f g t (R.objOf x) d ≅ q.1.out) := by
      rintro ⟨q, hq⟩
      have hπ : R.pointOf ((compFibreToBase f g t b).obj q.out) = x := by
        rw [← hq]
        conv_rhs => rw [← Quotient.out_eq q]
        rfl
      obtain ⟨e⟩ := (R.pointOf_eq_iff (c := (compFibreToBase f g t b).obj q.out)
        (d := R.objOf x)).1 (hπ.trans (R.pointOf_objOf x).symm)
      exact exists_baseChangeToComp_iso (R.objOf x) q.out (𝟙 _)
        (e ≪≫ ((twoFibreProductMapId.{u, u + 1} g t b).app (R.objOf x)).symm)
    choose δ hδ₁ hδ₂ using hex
    refine small_of_injective (f := fun q => S.pointOf (δ q)) ?_
    intro q q' h
    obtain ⟨e⟩ := (S.pointOf_eq_iff).1 h
    obtain ⟨e'⟩ := baseChangeToComp_iso (f := f) (g := g) (t := t) (R.objOf x) e
    obtain ⟨i⟩ := hδ₂ q
    obtain ⟨i'⟩ := hδ₂ q'
    refine Subtype.ext ?_
    rw [← Quotient.out_eq q.1, ← Quotient.out_eq q'.1]
    exact Quotient.sound ⟨i.symm ≪≫ e' ≪≫ i'⟩
  exact small_of_surjective (f := fun s : (Σ x, {q // π q = x}) => s.2.1)
    (fun q => ⟨⟨π q, q, rfl⟩, rfl⟩)

end HodgeAtoms.Stack

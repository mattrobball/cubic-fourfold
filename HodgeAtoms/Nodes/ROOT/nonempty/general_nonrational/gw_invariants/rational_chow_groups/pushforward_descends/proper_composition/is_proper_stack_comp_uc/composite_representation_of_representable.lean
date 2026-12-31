module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.assembly
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.comp_classes
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Representability of the first map and a representation of one base change of the second
map give a representation of the corresponding base change of their composite. -/
theorem compositeRepresentation_of_representable {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans C)
    (R : SpaceRep g t) :
    Nonempty (SpaceRep (f.vcomp g) t) := by
  classical
  have hsmall : ∀ b : Scheme.{u}ᵒᵖ,
      Small.{u} (Quotient (isIsomorphicSetoid
        (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor
          (t.app ⟨b⟩).toFunctor))) := by
    intro b
    let π : Quotient (isIsomorphicSetoid
        (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor
          (t.app ⟨b⟩).toFunctor)) → R.space.obj b :=
      Quotient.lift (fun c => R.pointOf ((compFibreToBase f g t b).obj c))
        (fun c d h => (R.pointOf_eq_iff).2
          ⟨(compFibreToBase f g t b).mapIso
            (Classical.choice (show Nonempty (c ≅ d) from h))⟩)
    have hfib : ∀ x, Small.{u} {q // π q = x} := by
      intro x
      obtain ⟨S, -⟩ := hf.2.2 b.unop
        (pointTrans B b.unop (R.objOf x).fst)
      have hex : ∀ q : {q // π q = x}, ∃ d :
          CategoricalPullback (f.app ⟨b⟩).toFunctor
            ((pointTrans B b.unop (R.objOf x).fst).app ⟨b⟩).toFunctor,
          pt (yoneda.obj b.unop) (T := b.unop) d.snd = 𝟙 _ ∧
            Nonempty (baseChangeToComp f g t (R.objOf x) d ≅ q.1.out) := by
        rintro ⟨q, hq⟩
        have hπ : R.pointOf ((compFibreToBase f g t b).obj q.out) = x := by
          rw [← hq]
          conv_rhs => rw [← Quotient.out_eq q]
          rfl
        obtain ⟨e⟩ := (R.pointOf_eq_iff
          (c := (compFibreToBase f g t b).obj q.out) (d := R.objOf x)).1
            (hπ.trans (R.pointOf_objOf x).symm)
        exact exists_baseChangeToComp_iso (R.objOf x) q.out (𝟙 _)
          (e ≪≫ ((twoFibreProductMapId.{u, u + 1} g t b).app (R.objOf x)).symm)
      choose δ hδ₁ hδ₂ using hex
      refine small_of_injective (f := fun q => S.pointOf (δ q)) ?_
      intro q q' h
      obtain ⟨e⟩ := (S.pointOf_eq_iff).1 h
      obtain ⟨e'⟩ := baseChangeToComp_iso (f := f) (g := g) (t := t)
        (R.objOf x) e
      obtain ⟨i⟩ := hδ₂ q
      obtain ⟨i'⟩ := hδ₂ q'
      refine Subtype.ext ?_
      rw [← Quotient.out_eq q.1, ← Quotient.out_eq q'.1]
      exact Quotient.sound ⟨i.symm ≪≫ e' ≪≫ i'⟩
    exact small_of_surjective
      (f := fun s : (Σ x, {q // π q = x}) => s.2.1)
      (fun q => ⟨⟨π q, q, rfl⟩, rfl⟩)
  letI : ∀ b : Scheme.{u}ᵒᵖ,
      Small.{u} (Quotient (isIsomorphicSetoid
        (CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor
          (t.app ⟨b⟩).toFunctor))) := hsmall
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ)
      (c d : CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor), Subsingleton (c ⟶ d) := by
    intro b c d
    obtain ⟨hA, hB, hrep⟩ := hf
    have hfaith : ∀ {a a' : A.obj ⟨b⟩} (α α' : a ⟶ a'),
        (f.app ⟨b⟩).toFunctor.map α = (f.app ⟨b⟩).toFunctor.map α' → α = α' := by
      intro a a' α α' h
      have : IsGroupoid (A.obj ⟨b⟩) := hA b.unop
      have : IsIso α := IsGroupoid.all_isIso α
      obtain ⟨S, -⟩ := hrep b.unop
        (pointTrans B b.unop ((f.app ⟨b⟩).toFunctor.obj a'))
      let w := pointTrans B b.unop ((f.app ⟨b⟩).toFunctor.obj a')
      let p₀ : (schemeStack b.unop).toSchPseudofunctor.obj ⟨b⟩ :=
        (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 _⟩⟩)
      let e : (f.app ⟨b⟩).toFunctor.obj a' ≅ (w.app ⟨b⟩).toFunctor.obj p₀ :=
        ((Cat.Hom.toNatIso (B.mapId ⟨b⟩)).app _).symm
      let d' : CategoricalPullback (f.app ⟨b⟩).toFunctor
          (w.app ⟨b⟩).toFunctor := ⟨a', p₀, e⟩
      let d₀ : CategoricalPullback (f.app ⟨b⟩).toFunctor
          (w.app ⟨b⟩).toFunctor :=
        ⟨a, p₀, (f.app ⟨b⟩).toFunctor.mapIso (asIso α) ≪≫ e⟩
      have hid : (w.app ⟨b⟩).toFunctor.map (𝟙 p₀) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      let m : d₀ ⟶ d' :=
        ⟨α, 𝟙 p₀, (Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) hid.symm)⟩
      let m' : d₀ ⟶ d' :=
        ⟨α', 𝟙 p₀, (congrArg (· ≫ e.hom) h.symm).trans
          ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) hid.symm))⟩
      exact congrArg CategoricalPullback.Hom.fst
        ((S.subsingleton_hom b d₀ d').elim m m')
    exact ⟨fun p q => CategoricalPullback.hom_ext
      (hfaith _ _ (congrArg CategoricalPullback.Hom.fst
        ((R.subsingleton_hom b _ _).elim
          ((compFibreToBase f g t b).map p)
          ((compFibreToBase f g t b).map q))))
      Discrete.hom_eq⟩
  have hclasses : IsAlgebraicSpace (compClasses f g t) := by
    refine isAlgebraicSpace_of_relative (compClassesToSpace R) R.isAlgebraicSpace
      fun Z z => ?_
    let x₀ : R.space.obj (op Z) := yonedaEquiv z
    let c₀ := R.objOf x₀
    obtain ⟨S, -⟩ := hf.2.2 Z (pointTrans B Z c₀.fst)
    have hzs : ∀ (b : Scheme.{u}ᵒᵖ) (s : b.unop ⟶ Z),
        z.app b (show (yoneda.obj Z).obj b from s) =
          R.space.map (show op Z ⟶ b from s.op) x₀ := fun b s => by
      have h := NatTrans.naturality_apply z (show op Z ⟶ b from s.op)
        (show (yoneda.obj Z).obj (op Z) from 𝟙 Z)
      refine Eq.trans ?_ h
      exact congrArg (z.app b) (Category.comp_id s).symm
    let k : S.space ⟶ compClasses f g t :=
      { app := fun b => TypeCat.ofHom fun y =>
          compClass f g t (baseChangeToComp f g t c₀ (S.objOf y))
        naturality := fun b b' v => by
          apply ConcreteCategory.hom_ext
          intro y
          change compClass f g t
              (baseChangeToComp f g t c₀ (S.objOf (S.space.map v y))) =
            (compClasses f g t).map v
              (compClass f g t (baseChangeToComp f g t c₀ (S.objOf y)))
          rw [map_isoClass]
          refine (isoClass_eq_iff _ _ _).2 ?_
          obtain ⟨e₁⟩ := baseChangeToComp_iso (f := f) (g := g) (t := t)
            c₀ (show S.objOf (S.space.map v y) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f _ v).obj (S.objOf y) from
                (S.naturality v).app
                  (show ULift.{u + 1} (Discrete (S.space.obj b)) from ⟨⟨y⟩⟩))
          obtain ⟨e₂⟩ := baseChangeToComp_restrict f g t c₀ v (S.objOf y)
          exact ⟨e₁ ≪≫ e₂⟩ }
    refine ⟨S.space, k, S.toBase,
      IsPullback.of_forall_isPullback_app fun b => ?_, S.isAlgebraicSpace⟩
    rw [Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro y
      change compClassPoint R b
          (compClass f g t (baseChangeToComp f g t c₀ (S.objOf y))) =
        z.app b (show (yoneda.obj Z).obj b from
          pt (yoneda.obj Z) (T := b.unop) (S.objOf y).snd)
      rw [compClassPoint_compClass, hzs]
      obtain ⟨e⟩ := compFibreToBase_baseChangeToComp
        (f := f) (g := g) (t := t) c₀ (S.objOf y)
      rw [(R.pointOf_eq_iff).2 ⟨e⟩, R.pointOf_restrict, R.pointOf_objOf]
    · rintro y y' ⟨h₁, h₂⟩
      obtain ⟨e⟩ := (compClass_eq_iff
        (c := baseChangeToComp f g t c₀ (S.objOf y))
        (d := baseChangeToComp f g t c₀ (S.objOf y'))).1 h₁
      obtain ⟨e'⟩ := baseChangeToComp_reflect R hf.2.1 c₀ h₂ e
      have := (S.pointOf_eq_iff (c := S.objOf y) (d := S.objOf y')).2 ⟨e'⟩
      exact (S.pointOf_objOf y).symm.trans (this.trans (S.pointOf_objOf y'))
    · intro ξ s hξs
      obtain ⟨c, rfl⟩ := exists_isoClass_eq _ _ _ ξ
      have h₀ : R.pointOf ((compFibreToBase f g t b).obj c) =
          R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t
            (show op Z ⟶ b from Quiver.Hom.op s)).obj c₀) := by
        rw [R.pointOf_restrict, R.pointOf_objOf, ← hzs b s,
          ← compClassPoint_compClass]
        exact hξs
      obtain ⟨e⟩ := (R.pointOf_eq_iff).1 h₀
      obtain ⟨d, hd, ⟨i⟩⟩ := exists_baseChangeToComp_iso c₀ c s e
      obtain ⟨j⟩ := (S.pointOf_eq_iff
        (c := S.objOf (S.pointOf d)) (d := d)).1 (S.pointOf_objOf _)
      refine ⟨S.pointOf d, ?_, ?_⟩
      · obtain ⟨j'⟩ := baseChangeToComp_iso (f := f) (g := g) (t := t) c₀ j
        exact (compClass_eq_iff
          (c := baseChangeToComp f g t c₀ (S.objOf (S.pointOf d)))
          (d := c)).2 ⟨j' ≪≫ i⟩
      · exact (hom_eq (yoneda.obj Z) (T := b.unop) j.hom.snd).trans hd
  have hrep : ∀ (b : Scheme.{u}ᵒᵖ) (x : (compClasses f g t).obj b),
      ∃ c, compClass f g t c = x := fun b x => exists_isoClass_eq _ _ _ x
  choose rep hrep' using hrep
  have hthin' := hthin
  let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (compClasses f g t)).obj ⟨b⟩ ⥤
      CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x => rep b (pt _ (T := b.unop) x)
      map := fun {x y} k => eqToHom (congrArg (rep b) (hom_eq _ (T := b.unop) k))
      map_id := fun _ => (hthin' b _ _).elim _ _
      map_comp := fun _ _ => (hthin' b _ _).elim _ _ }
  refine ⟨{
    space := compClasses f g t
    isAlgebraicSpace := hclasses
    equiv := E
    isEquivalence := fun b => ?_
    naturality := fun {b b'} v => NatIso.ofComponents (fun x => ?_)
      (fun _ => (hthin' b' _ _).elim _ _) }⟩
  · refine
      { faithful := ⟨fun _ => Discrete.hom_eq⟩
        full := ⟨fun {x y} k => ⟨homOfEq _ (T := b.unop) ?_,
          (hthin' b _ _).elim _ _⟩⟩
        essSurj := ⟨fun c => ⟨
          (show ULift.{u + 1} (Discrete ((compClasses f g t).obj b)) from
            ⟨⟨compClass f g t c⟩⟩),
          ⟨Classical.choice (compClass_eq_iff.1 (hrep' b _))⟩⟩⟩ }
    haveI : IsGroupoid (A.obj ⟨b⟩) := hf.1 b.unop
    haveI : IsGroupoid ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :=
      (schemeStack T).isGroupoid b.unop
    have := compFibre_isIso
      ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor k
    exact (hrep' b _).symm.trans
      ((compClass_eq_iff.2 ⟨asIso k⟩).trans (hrep' b _))
  · refine Classical.choice (compClass_eq_iff.1 ?_)
    refine (hrep' b' _).trans ?_
    exact (congrArg ((compClasses f g t).map v) (hrep' b _).symm).trans
      (map_isoClass _ _ _ v _)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- A property of every witness holds for the chosen one. Used with the witness and its
property left for unification, so that both are taken from the goal as they stand. -/
private theorem choose_prop {α : Sort*} {P : α → Prop} (h : ∃ x, P x) {Q : α → Prop}
    (hQ : ∀ x, P x → Q x) : Q (Classical.choose h) :=
  hQ _ (Classical.choose_spec h)

/-- The jointly chosen pushforward defines an additive morphism of the quotient
diagrams with their chosen monoidal restriction structures. -/
@[blueprint "additive_quotient_pushforward"]
theorem existsAdditiveQuotientPushforward {d e : Arrow (Sheaf J AddCommGrpCat.{w})}
    (sq : d ⟶ e) :
    ∃ f : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
        (quotientPicardRestriction J d) (quotientPicardRestriction J e),
      IsAdditiveQuotientPushforward J sq f := by
  have transportNat :
      ∀ {C₁ C₂ C₃ C₄ : Type _} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
        [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃] [MonoidalCategory C₄]
        [SymmetricCategory C₁] [SymmetricCategory C₂] [SymmetricCategory C₃] [SymmetricCategory C₄]
        {F₁ : C₁ ⥤ C₂} {G₁ : C₂ ⥤ C₄} {F₂ : C₁ ⥤ C₃} {G₂ : C₃ ⥤ C₄}
        (α : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂)
        (mF₁ mF₁' : F₁.Monoidal) (bG₁ : G₁.Braided)
        (bF₂ : F₂.Braided) (mG₂ mG₂' : G₂.Monoidal),
        mF₁ = mF₁' → mG₂ = mG₂' →
        (letI := mF₁; letI := bG₁; letI := bF₂; letI := mG₂; NatTrans.IsMonoidal α) →
        (letI := mF₁'; letI := bG₁; letI := bF₂; letI := mG₂'; NatTrans.IsMonoidal α) := by
    intro C₁ C₂ C₃ C₄ _ _ _ _ _ _ _ _ _ _ _ _ F₁ G₁ F₂ G₂ α mF₁ mF₁' bG₁ bF₂ mG₂ mG₂' h1 h2 h
    subst h1
    subst h2
    exact h
  have helper :
      ∀ (M : ∀ U : C, MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩))
        (M' : ∀ U : C, MonoidalCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩))
        (S : ∀ U : C, letI := M U; SymmetricCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩))
        (S' : ∀ U : C, letI := M' U; SymmetricCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩))
        (R : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
          @Functor.Monoidal _ _ (M X.as.unop) _ _ (M Y.as.unop)
            ((abelianQuotientStack J d.left d.right d.hom).map f).toFunctor)
        (R' : ∀ {X Y : LocallyDiscrete Cᵒᵖ} (f : X ⟶ Y),
          @Functor.Monoidal _ _ (M' X.as.unop) _ _ (M' Y.as.unop)
            ((abelianQuotientStack J e.left e.right e.hom).map f).toFunctor)
        (push : QuotientObject.MonoidalStackMorphism J d.left d.right e.left e.right d.hom e.hom M M' S S')
        (w : d.hom ≫ sq.right = sq.left ≫ e.hom),
        (∀ {U V : C} (g : V ⟶ U),
          @Eq (@Functor.Monoidal _ _ (M U) _ _ (M V)
                ((abelianQuotientStack J d.left d.right d.hom).map g.op.toLoc).toFunctor)
            (push.sourceRestriction g) (R g.op.toLoc)) →
        (∀ {U V : C} (g : V ⟶ U),
          @Eq (@Functor.Monoidal _ _ (M' U) _ _ (M' V)
                ((abelianQuotientStack J e.left e.right e.hom).map g.op.toLoc).toFunctor)
            (push.targetRestriction g) (R' g.op.toLoc)) →
        ∃ f : PicardStackMorphism
            (abelianQuotientStack J d.left d.right d.hom)
            (abelianQuotientStack J e.left e.right e.hom)
            (fun X => M X.as.unop) (fun X => M' X.as.unop)
            (fun X => S X.as.unop) (fun X => S' X.as.unop)
            R R',
          f.toStrongTrans = push.trans sq.left sq.right w ∧
            ∀ U, HEq (f.braided U) (push.fiber sq.left sq.right w U.as.unop) := by
    intro M M' S S' R R' push w hsrc htgt
    refine ⟨{
      toStrongTrans := push.trans sq.left sq.right w
      braided := fun U => push.fiber sq.left sq.right w U.as.unop
      naturalityMonoidal := fun {X Y} f => by
        cases X with | mk X =>
        cases X with | op U =>
        cases Y with | mk Y =>
        cases Y with | op V =>
        exact @transportNat
          ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩)
          ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op V⟩)
          ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩)
          ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op V⟩)
          _ _ _ _
          (M U) (M V) (M' U) (M' V)
          (S U) (S V) (S' U) (S' V)
          ((abelianQuotientStack J d.left d.right d.hom).map f).toFunctor
          ((push.trans sq.left sq.right w).app ⟨Opposite.op V⟩).toFunctor
          ((push.trans sq.left sq.right w).app ⟨Opposite.op U⟩).toFunctor
          ((abelianQuotientStack J e.left e.right e.hom).map f).toFunctor
          ((push.trans sq.left sq.right w).naturality f).hom.toNatTrans
          (push.sourceRestriction f.as.unop) (R f)
          (push.fiber sq.left sq.right w V)
          (push.fiber sq.left sq.right w U)
          (push.targetRestriction f.as.unop) (R' f)
          (hsrc f.as.unop) (htgt f.as.unop)
          (push.restriction sq.left sq.right w f.as.unop)
    }, rfl, fun _ => HEq.rfl⟩
  -- The same statement in the shape of the unfolded goal, with the symmetric structures as
  -- variables `S`, `S'` and an equation to the quotient's chosen ones.
  have helper' :
      ∀ (S : ∀ U : C, letI : MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩) :=
            Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom) U
          SymmetricCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩))
        (S' : ∀ U : C, letI : MonoidalCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩) :=
            Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom) U
          SymmetricCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩))
        (push : QuotientObject.MonoidalStackMorphism J d.left d.right e.left e.right d.hom e.hom
          (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom))
          (Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom)) S S')
        (w : d.hom ≫ sq.right = sq.left ≫ e.hom),
        (∀ {U V : C} (g : V ⟶ U),
          @Eq (@Functor.Monoidal _ _
                (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom) U) _ _
                (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom) V)
                ((abelianQuotientStack J d.left d.right d.hom).map g.op.toLoc).toFunctor)
            (push.sourceRestriction g) (quotientPicardRestriction J d g.op.toLoc)) →
        (∀ {U V : C} (g : V ⟶ U),
          @Eq (@Functor.Monoidal _ _
                (Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom) U) _ _
                (Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom) V)
                ((abelianQuotientStack J e.left e.right e.hom).map g.op.toLoc).toFunctor)
            (push.targetRestriction g) (quotientPicardRestriction J e g.op.toLoc)) →
        (∀ U, S U = quotientPicardSymmetric J d ⟨Opposite.op U⟩) →
        (∀ U, S' U = quotientPicardSymmetric J e ⟨Opposite.op U⟩) →
        ∃ f : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
            (quotientPicardRestriction J d) (quotientPicardRestriction J e),
          f.toStrongTrans = push.trans sq.left sq.right w ∧
            ∀ U, HEq (f.braided U) (push.fiber sq.left sq.right w U.as.unop) := by
    intro S S' push w hsrc htgt hS hS'
    obtain rfl : S = fun U => quotientPicardSymmetric J d ⟨Opposite.op U⟩ := funext hS
    obtain rfl : S' = fun U => quotientPicardSymmetric J e ⟨Opposite.op U⟩ := funext hS'
    exact helper _ _ _ _ (fun {_ _} f => quotientPicardRestriction J d f)
      (fun {_ _} f => quotientPicardRestriction J e f) push w hsrc htgt
  -- The symmetric structures and the chosen assignment are left as holes: unification takes
  -- them from the unfolded goal itself. Writing them out again would make Lean compare two
  -- separately elaborated copies of these large chosen terms, which is very slow.
  unfold IsAdditiveQuotientPushforward
  refine helper' _ _ _ _ ?_ ?_ ?_ ?_
  · refine choose_prop _
      (Q := fun (X : ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B'),
            QuotientObject.MonoidalStackMorphism J A B A' B' d d'
              (Classical.choose (abelianQuotientStack_picardStructure J A B d))
              (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
              (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
              (Classical.choose (Classical.choose_spec
                (abelianQuotientStack_picardStructure J A' B' d')))) =>
        ∀ {U V : C} (g : V ⟶ U), (X d.hom e.hom).sourceRestriction g =
          quotientPicardRestriction J d g.op.toLoc) ?_
    exact fun _ hX {_ _} g => ((hX.1 d.hom e.hom).2.2 g).1
  · refine choose_prop _
      (Q := fun (X : ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B'),
            QuotientObject.MonoidalStackMorphism J A B A' B' d d'
              (Classical.choose (abelianQuotientStack_picardStructure J A B d))
              (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
              (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
              (Classical.choose (Classical.choose_spec
                (abelianQuotientStack_picardStructure J A' B' d')))) =>
        ∀ {U V : C} (g : V ⟶ U), (X d.hom e.hom).targetRestriction g =
          quotientPicardRestriction J e g.op.toLoc) ?_
    exact fun _ hX {_ _} g => ((hX.1 d.hom e.hom).2.2 g).2
  · exact fun _ => rfl
  · exact fun _ => rfl

end HodgeAtoms.Stack

end

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- For an additive quotient pushforward `p` along a square `sq`, the jointly
chosen monoidal stack morphism for the square is fibre-compatible, and its
fibre braided structures agree with those of `p`. The statement uses the named
quotient Picard monoidal and symmetric families, with no choice terms. -/
theorem exists_fiberCompatible_monoidalStackMorphism_of_isAdditiveQuotientPushforward
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    {p : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    (hp : IsAdditiveQuotientPushforward J sq p) :
    ∃ F : QuotientObject.MonoidalStackMorphism J d.left d.right e.left e.right d.hom e.hom
        (fun U => quotientPicardMonoidal J d ⟨Opposite.op U⟩)
        (fun U => quotientPicardMonoidal J e ⟨Opposite.op U⟩)
        (fun U => quotientPicardSymmetric J d ⟨Opposite.op U⟩)
        (fun U => quotientPicardSymmetric J e ⟨Opposite.op U⟩),
      QuotientObject.MonoidalStackMorphism.fiberCompatible d.hom e.hom F ∧
        ∀ X, HEq (p.braided X) (F.fiber sq.left sq.right sq.w.symm X.as.unop) := by
  refine ⟨_, ?_, hp.2⟩
  refine choose_prop _
    (Q := fun (X : ∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) (d' : A' ⟶ B'),
          QuotientObject.MonoidalStackMorphism J A B A' B' d d'
            (fun U => quotientPicardMonoidal J (Arrow.mk d) ⟨Opposite.op U⟩)
            (fun U => quotientPicardMonoidal J (Arrow.mk d') ⟨Opposite.op U⟩)
            (fun U => quotientPicardSymmetric J (Arrow.mk d) ⟨Opposite.op U⟩)
            (fun U => quotientPicardSymmetric J (Arrow.mk d') ⟨Opposite.op U⟩)) =>
      QuotientObject.MonoidalStackMorphism.fiberCompatible d.hom e.hom (X d.hom e.hom)) ?_
  exact fun _ hX => hX.1 d.hom e.hom

end HodgeAtoms.Stack

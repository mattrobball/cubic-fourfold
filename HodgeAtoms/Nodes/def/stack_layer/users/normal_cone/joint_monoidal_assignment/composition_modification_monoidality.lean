module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fiber_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.composition_monoidality
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.isMonoidal_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardSymmetric
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_composition_isMonoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.pushforward_generator
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Step of the joint monoidal assignment: the composition modification

For fibre-compatible monoidal stack-morphism data `F₁`, `F₂`, `F₃` along `d → d'`, `d' → d''` and
`d → d''`, composable chain maps have a fibrewise invertible monoidal modification from the
transformation of the composite to the composite of the transformations, with components given by
the canonical compositor `c` from `QuotientObject.pushforward_coherence` on each slice.
-/
public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- The braided structure on a slice push-forward functor selected by local additivity
(`QuotientObject.pushforward_local_additive`) for the zero second map, for the selected
monoidal and symmetric structures on the two slice fibres. -/
private abbrev QuotientObject.chosenPushforwardBraided
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'} (U : C)
    (φ₀ : A.over U ⟶ A'.over U) (φ₁ : B.over U ⟶ B'.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d')) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    (QuotientObject.pushforward φ₀ φ₁ comm).Braided :=
  Classical.choose (QuotientObject.pushforward_local_additive
    (d := d) (d' := d') U φ₀ 0 φ₁ 0 comm
    ((Limits.comp_zero).trans (Limits.zero_comp).symm)).1

/-- Selected-instances form of `QuotientObject.pushforward_composition_isMonoidal`: at a fixed
`U`, with the selected monoidal and symmetric structures on the three slice fibres and the
selected section maps, the remaining chain-map, generator and transport data are arbitrary. -/
private theorem QuotientObject.pushforward_composition_isMonoidal_selected
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    ∀ (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
      (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
      (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
        φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
      (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
        ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
        (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (iP : (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).Braided)
      (iP₁ : (QuotientObject.pushforward φ₀ φ₁ comm).Braided)
      (iP₂ : (QuotientObject.pushforward ψ₀ ψ₁ comm').Braided)
      (hgenP : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP.toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
            (op W) ((quotientPicardSection J A B d U) x y W p q))
      (hgen₁ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A' B' d' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
            ((quotientPicardSection J A B d U) x y W p q))
      (hgen₂ : ∀ (x' y' : sliceQuotientObjects J A' B' d' U) (W : Over U)
          (p' : x'.torsor.sheaf.obj.obj (op W)) (q' : y'.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal x' y').toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p')
              ((y'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
                (op W) q')) =
          ((x' ⊗ y').torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
            (op W) ((quotientPicardSection J A' B' d' U) x' y' W p' q'))
      {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
        Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
      (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
      (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
        (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
      {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
      {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
      {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          F.Braided}
      {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          G.Braided}
      (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
      (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
      (hF : HEq iF iP₁) (hG : HEq iG iP₂)
      (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T.toFunctor.Braided)
      (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T'.toFunctor.Braided)
      (hiP : HEq iP (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp))
      {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
      (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
      (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
        c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hT : HEq iT (QuotientObject.chosenPushforwardBraided U c₀ c₁ commc))
      (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)),
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
    quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
  letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
    quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
  letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
    quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
  letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
    quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
  letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
    quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
  letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
    quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
  exact QuotientObject.pushforward_composition_isMonoidal (A := A) (B := B) (A' := A')
    (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'') U
    (quotientPicardSection J A B d U) (quotientPicardSection J A' B' d' U)
    (quotientPicardSection J A'' B'' d'' U)
    ((quotientPicardSection_spec J A'' B'' d'').1 U).2.2.2.2.2.2.2.2

/-- Stage: specialize the selected-instances helper by the selected composite
push-forward braided structure, leaving the two factor structures, the generator
hypotheses and the transport data arbitrary. -/
private theorem QuotientObject.composition_modification_isMonoidal_sliceP
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    ∀ (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
      (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
      (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
        φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
      (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
        ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
        (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (iP₁ : (QuotientObject.pushforward φ₀ φ₁ comm).Braided)
      (iP₂ : (QuotientObject.pushforward ψ₀ ψ₁ comm').Braided)
      (hgenP : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
            (op W) ((quotientPicardSection J A B d U) x y W p q))
      (hgen₁ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₁.toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A' B' d' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
            ((quotientPicardSection J A B d U) x y W p q))
      (hgen₂ : ∀ (x' y' : sliceQuotientObjects J A' B' d' U) (W : Over U)
          (p' : x'.torsor.sheaf.obj.obj (op W)) (q' : y'.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal x' y').toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p')
              ((y'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
                (op W) q')) =
          ((x' ⊗ y').torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
            (op W) ((quotientPicardSection J A' B' d' U) x' y' W p' q'))
      {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
        Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
      (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
      (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
        (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
      {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
      {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
      {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          F.Braided}
      {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          G.Braided}
      (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
      (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
      (hF : HEq iF iP₁) (hG : HEq iG iP₂)
      (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T.toFunctor.Braided)
      (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T'.toFunctor.Braided)
      (hiP : HEq (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp) (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp))
      {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
      (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
      (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
        c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hT : HEq iT (QuotientObject.chosenPushforwardBraided U c₀ c₁ commc))
      (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)),
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  refine fun φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp => ?_
  exact QuotientObject.pushforward_composition_isMonoidal_selected (A := A) (B := B)
    (A' := A') (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'') U
    φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp
    (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp)

/-- Stage: specialize the previous stage by the selected first-factor
push-forward braided structure, leaving the second-factor structure, the
generator hypotheses and the transport data arbitrary. -/
private theorem QuotientObject.composition_modification_isMonoidal_sliceP1
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    ∀ (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
      (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
      (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
        φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
      (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
        ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
        (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (iP₂ : (QuotientObject.pushforward ψ₀ ψ₁ comm').Braided)
      (hgenP : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
            (op W) ((quotientPicardSection J A B d U) x y W p q))
      (hgen₁ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm).toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A' B' d' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
            ((quotientPicardSection J A B d U) x y W p q))
      (hgen₂ : ∀ (x' y' : sliceQuotientObjects J A' B' d' U) (W : Over U)
          (p' : x'.torsor.sheaf.obj.obj (op W)) (q' : y'.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ iP₂.toLaxMonoidal x' y').toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p')
              ((y'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
                (op W) q')) =
          ((x' ⊗ y').torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
            (op W) ((quotientPicardSection J A' B' d' U) x' y' W p' q'))
      {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
        Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
      (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
      (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
        (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
      {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
      {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
      {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          F.Braided}
      {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          G.Braided}
      (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
      (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
      (hF : HEq iF (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm)) (hG : HEq iG iP₂)
      (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T.toFunctor.Braided)
      (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T'.toFunctor.Braided)
      (hiP : HEq (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp) (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp))
      {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
      (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
      (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
        c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hT : HEq iT (QuotientObject.chosenPushforwardBraided U c₀ c₁ commc))
      (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)),
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  refine fun φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp => ?_
  exact QuotientObject.composition_modification_isMonoidal_sliceP (A := A) (B := B)
    (A' := A') (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'') U
    φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp
    (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm)

/-- Stage: specialize the previous stage by the selected second-factor
push-forward braided structure, leaving the generator hypotheses and the
transport data arbitrary. -/
private theorem QuotientObject.composition_modification_isMonoidal_sliceP12
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    ∀ (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
      (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
      (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
        φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
      (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
        ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
        (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hgenP : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map (φ₀ ≫ ψ₀))).hom.app
            (op W) ((quotientPicardSection J A B d U) x y W p q))
      (hgen₁ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm).toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A' B' d' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
            ((quotientPicardSection J A B d U) x y W p q))
      (hgen₂ : ∀ (x' y' : sliceQuotientObjects J A' B' d' U) (W : Over U)
          (p' : x'.torsor.sheaf.obj.obj (op W)) (q' : y'.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm').toLaxMonoidal x' y').toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p')
              ((y'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
                (op W) q')) =
          ((x' ⊗ y').torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
            (op W) ((quotientPicardSection J A' B' d' U) x' y' W p' q'))
      {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
        Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
      (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
      (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
        (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
      {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
      {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
      {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          F.Braided}
      {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          G.Braided}
      (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
      (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
      (hF : HEq iF (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm)) (hG : HEq iG (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm'))
      (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T.toFunctor.Braided)
      (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T'.toFunctor.Braided)
      (hiP : HEq (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp) (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp))
      {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
      (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
      (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
        c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hT : HEq iT (QuotientObject.chosenPushforwardBraided U c₀ c₁ commc))
      (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)),
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  refine fun φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp => ?_
  exact QuotientObject.composition_modification_isMonoidal_sliceP1 (A := A) (B := B)
    (A' := A') (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'') U
    φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp
    (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm')

/-- Stage: specialize the previous stage by the composite generator fact
from `QuotientObject.pushforward_generator`, leaving the two factor
generator hypotheses and the transport data arbitrary. -/
private theorem QuotientObject.composition_modification_isMonoidal_slice_genP
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    ∀ (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
      (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
      (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
        φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
      (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
        ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
        (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hgen₁ : ∀ (x y : sliceQuotientObjects J A B d U) (W : Over U)
          (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm).toLaxMonoidal x y).toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A' B' d' U) _ _ W
              ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W) p)
              ((y.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app
                (op W) q)) =
          ((x ⊗ y).torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map φ₀)).hom.app (op W)
            ((quotientPicardSection J A B d U) x y W p q))
      (hgen₂ : ∀ (x' y' : sliceQuotientObjects J A' B' d' U) (W : Over U)
          (p' : x'.torsor.sheaf.obj.obj (op W)) (q' : y'.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm').toLaxMonoidal x' y').toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p')
              ((y'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
                (op W) q')) =
          ((x' ⊗ y').torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
            (op W) ((quotientPicardSection J A' B' d' U) x' y' W p' q'))
      {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
        Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
      (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
      (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
        (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
      {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
      {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
      {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          F.Braided}
      {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          G.Braided}
      (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
      (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
      (hF : HEq iF (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm)) (hG : HEq iG (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm'))
      (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T.toFunctor.Braided)
      (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T'.toFunctor.Braided)
      (hiP : HEq (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp) (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp))
      {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
      (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
      (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
        c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hT : HEq iT (QuotientObject.chosenPushforwardBraided U c₀ c₁ commc))
      (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)),
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  refine fun φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp => ?_
  exact QuotientObject.composition_modification_isMonoidal_sliceP12 (A := A) (B := B)
    (A' := A') (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'') U
    φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp
    (QuotientObject.pushforward_generator (d := d) (d' := d'') U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp)

/-- Stage: specialize the previous stage by the first-factor generator
fact from `QuotientObject.pushforward_generator`, leaving the second-factor
generator hypothesis and the transport data arbitrary. -/
private theorem QuotientObject.composition_modification_isMonoidal_slice_gen1
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    ∀ (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
      (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
      (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
        φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
      (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
        ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
        (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hgen₂ : ∀ (x' y' : sliceQuotientObjects J A' B' d' U) (W : Over U)
          (p' : x'.torsor.sheaf.obj.obj (op W)) (q' : y'.torsor.sheaf.obj.obj (op W)),
        (@Functor.LaxMonoidal.μ _ _ _ _ _ _ _ (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm').toLaxMonoidal x' y').toIso.hom.hom.hom.app
            (op W)
            ((quotientPicardSection J A'' B'' d'' U) _ _ W
              ((x'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app (op W) p')
              ((y'.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
                (op W) q')) =
          ((x' ⊗ y').torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map ψ₀)).hom.app
            (op W) ((quotientPicardSection J A' B' d' U) x' y' W p' q'))
      {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
        Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
      (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
      (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
        (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
      {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
      {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
      {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          F.Braided}
      {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          G.Braided}
      (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
      (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
      (hF : HEq iF (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm)) (hG : HEq iG (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm'))
      (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T.toFunctor.Braided)
      (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T'.toFunctor.Braided)
      (hiP : HEq (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp) (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp))
      {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
      (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
      (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
        c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hT : HEq iT (QuotientObject.chosenPushforwardBraided U c₀ c₁ commc))
      (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)),
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  refine fun φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp => ?_
  exact QuotientObject.composition_modification_isMonoidal_slice_genP (A := A) (B := B)
    (A' := A') (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'') U
    φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp
    (QuotientObject.pushforward_generator (d := d) (d' := d') U φ₀ φ₁ comm)

/-- Stage: specialize the previous stage by the second-factor generator
fact from `QuotientObject.pushforward_generator`, leaving only the
transport data arbitrary. -/
private theorem QuotientObject.composition_modification_isMonoidal_slice_gen
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''} (U : C) :
    letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    ∀ (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
      (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
      (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
        φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
      (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
        ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
        (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
      {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
        Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
      (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
      (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
        (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
      {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
      {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
      {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          F.Braided}
      {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          G.Braided}
      (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
      (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
      (hF : HEq iF (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm)) (hG : HEq iG (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm'))
      (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T.toFunctor.Braided)
      (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T'.toFunctor.Braided)
      (hiP : HEq (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp) (QuotientObject.chosenPushforwardBraided U (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp))
      {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
      (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
      (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
        c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hT : HEq iT (QuotientObject.chosenPushforwardBraided U c₀ c₁ commc))
      (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)),
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  refine fun φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp => ?_
  exact QuotientObject.composition_modification_isMonoidal_slice_gen1 (A := A) (B := B)
    (A' := A') (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'') U
    φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp
    (QuotientObject.pushforward_generator (d := d') (d' := d'') U ψ₀ ψ₁ comm')

/-- At fixed `U`, the transported canonical compositor of slice push-forwards is monoidal
for the selected fibre structures. The functors and their braided structures are abstract,
subject only to the stated transport identifications; no stack-morphism data appear. -/
private theorem QuotientObject.composition_modification_isMonoidal_slice_staged
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (U : C)
    (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
      (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
      (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
        φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
      (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
        ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
        (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
      {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
        Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
      (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
      (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
        (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
      {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
      {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
      {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          F.Braided}
      {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          G.Braided}
      (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
      (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
      (hF : HEq iF (QuotientObject.chosenPushforwardBraided U φ₀ φ₁ comm)) (hG : HEq iG (QuotientObject.chosenPushforwardBraided U ψ₀ ψ₁ comm'))
      (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T.toFunctor.Braided)
      (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          T'.toFunctor.Braided)
      {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
      (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
      (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
        c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
      (hT : HEq iT (QuotientObject.chosenPushforwardBraided U c₀ c₁ commc))
      (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
          letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
            quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
            quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
          letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
            quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
          HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)) :
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  exact QuotientObject.composition_modification_isMonoidal_slice_gen (A := A) (B := B)
    (A' := A') (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'')
    (T := T) (T' := T') (F := F) (G := G) (iF := iF) (iG := iG) (c₀ := c₀) (c₁ := c₁) U
    φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp hl hr hf hg hF hG iT iT' HEq.rfl hc₀ hc₁ commc hT hT'

/-- At fixed `U`, the transported canonical compositor of slice push-forwards is monoidal
for the selected fibre structures. The functors and their braided structures are abstract,
subject only to the stated transport identifications; no stack-morphism data appear. -/
private theorem QuotientObject.composition_modification_isMonoidal_slice
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (U : C)
    (φ₀ : A.over U ⟶ A'.over U) (ψ₀ : A'.over U ⟶ A''.over U)
    (φ₁ : B.over U ⟶ B'.over U) (ψ₁ : B'.over U ⟶ B''.over U)
    (comm : ((J.overPullback AddCommGrpCat U).map d) ≫ φ₁ =
      φ₀ ≫ ((J.overPullback AddCommGrpCat U).map d'))
    (comm' : ((J.overPullback AddCommGrpCat U).map d') ≫ ψ₁ =
      ψ₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
    (commcomp : ((J.overPullback AddCommGrpCat U).map d) ≫ (φ₁ ≫ ψ₁) =
      (φ₀ ≫ ψ₀) ≫ ((J.overPullback AddCommGrpCat U).map d''))
    {T T' : Cat.of (sliceQuotientObjects J A B d U) ⟶
      Cat.of (sliceQuotientObjects J A'' B'' d'' U)}
    (hl : T = (QuotientObject.pushforward (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcomp).toCatHom)
    (hr : T' = ((QuotientObject.pushforward φ₀ φ₁ comm) ⋙
      (QuotientObject.pushforward ψ₀ ψ₁ comm')).toCatHom)
    {F : sliceQuotientObjects J A B d U ⥤ sliceQuotientObjects J A' B' d' U}
    {G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A'' B'' d'' U}
    {iF : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
          quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
        letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
          quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
        letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
          quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
        letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
          quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
        F.Braided}
    {iG : letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
          quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
        letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
          quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
        letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
          quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
        letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
          quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
        G.Braided}
    (hf : F = QuotientObject.pushforward φ₀ φ₁ comm)
    (hg : G = QuotientObject.pushforward ψ₀ ψ₁ comm')
    (hF : HEq iF (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d) (d' := d') U φ₀ 0 φ₁ 0 comm
      (by simp)).1))
    (hG : HEq iG (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d') (d' := d'') U ψ₀ 0 ψ₁ 0 comm'
      (by simp)).1))
    (iT : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
          quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
        letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
          quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
        letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
          quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
        letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
          quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
        T.toFunctor.Braided)
    (iT' : letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
          quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
        letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
          quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
        letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
          quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
        letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
          quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
        T'.toFunctor.Braided)
    {c₀ : A.over U ⟶ A''.over U} {c₁ : B.over U ⟶ B''.over U}
    (hc₀ : c₀ = φ₀ ≫ ψ₀) (hc₁ : c₁ = φ₁ ≫ ψ₁)
    (commc : ((J.overPullback AddCommGrpCat U).map d) ≫ c₁ =
      c₀ ≫ ((J.overPullback AddCommGrpCat U).map d''))
    (hT : HEq iT (Classical.choose (QuotientObject.pushforward_local_additive
      (d := d) (d' := d'') U c₀ 0 c₁ 0 commc
      (by simp)).1))
    (hT' : letI : MonoidalCategory (sliceQuotientObjects J A B d U) :=
          quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
        letI : MonoidalCategory (sliceQuotientObjects J A' B' d' U) :=
          quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
        letI : MonoidalCategory (sliceQuotientObjects J A'' B'' d'' U) :=
          quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
        letI : SymmetricCategory (sliceQuotientObjects J A B d U) :=
          quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
        letI : SymmetricCategory (sliceQuotientObjects J A' B' d' U) :=
          quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
        letI : SymmetricCategory (sliceQuotientObjects J A'' B'' d'' U) :=
          quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
        HEq iT' (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ _ _ iF iG)) :
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A B d U)) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory (Cat.of (sliceQuotientObjects J A'' B'' d'' U)) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI := iT
    letI := iT'
    NatTrans.IsMonoidal (eqToHom hl ≫
      (QuotientObject.canonicalPushforwardCompositor φ₀ φ₁ comm ψ₀ ψ₁ comm').hom.toCatHom₂ ≫
      eqToHom hr.symm).toNatTrans := by
  exact QuotientObject.composition_modification_isMonoidal_slice_staged (A := A) (B := B)
    (A' := A') (B' := B') (A'' := A'') (B'' := B'') (d := d) (d' := d') (d'' := d'')
    (T := T) (T' := T') (F := F) (G := G) (iF := iF) (iG := iG) (c₀ := c₀) (c₁ := c₁) U
    φ₀ ψ₀ φ₁ ψ₁ comm comm' commcomp hl hr hf hg hF hG iT iT' hc₀ hc₁ commc hT hT'

/-- For fibre-compatible `F`, its fibre braided structure at `U` is the selected
push-forward braided structure for the restricted chain map. -/
private theorem QuotientObject.fiber_choose_transport
    {A B A' B' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B} {d' : A' ⟶ B'}
    (F : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (fun U => quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩)
      (fun U => quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩))
    (hF : QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F)
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (U : C) :
    HEq (F.fiber φ₀ φ₁ comm U)
      (Classical.choose (QuotientObject.pushforward_local_additive (d := d) (d' := d') U
        ((J.overPullback AddCommGrpCat U).map φ₀) 0 ((J.overPullback AddCommGrpCat U).map φ₁) 0
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w
        (by simp)).1) :=
  hF.2.1 φ₀ φ₁ comm U

/-- At a fixed `U`, the transported canonical compositor is monoidal for the selected
fibre structures, given fibre-compatible `F₁`, `F₂`, `F₃`. -/
private theorem QuotientObject.composition_modification_isMonoidal_at
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (F₁ : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (fun U => quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩)
      (fun U => quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩))
    (hF₁ : QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F₁)
    (F₂ : QuotientObject.MonoidalStackMorphism J A' B' A'' B'' d' d''
      (fun U => quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩)
      (fun U => quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩))
    (hF₂ : QuotientObject.MonoidalStackMorphism.fiberCompatible d' d'' F₂)
    (F₃ : QuotientObject.MonoidalStackMorphism J A B A'' B'' d d''
      (fun U => quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩)
      (fun U => quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩)
      (fun U => quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩))
    (hF₃ : QuotientObject.MonoidalStackMorphism.fiberCompatible d d'' F₃)
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
    (comm : d ≫ φ₁ = φ₀ ≫ d') (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'')
    (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
    (U : C)
    (hl : (F₃.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).app ⟨op U⟩ =
        (QuotientObject.pushforward
          ((J.overPullback AddCommGrpCat U).map φ₀ ≫ (J.overPullback AddCommGrpCat U).map ψ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁ ≫ (J.overPullback AddCommGrpCat U).map ψ₁)
          (by rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm,
            Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm', Category.assoc])).toCatHom)
    (hr : (Pseudofunctor.StrongTrans.vcomp (F₁.trans φ₀ φ₁ comm)
          (F₂.trans ψ₀ ψ₁ comm')).app ⟨op U⟩ =
        ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
          (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom) :
    letI : MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
      quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩
    letI : MonoidalCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
      quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩
    letI : MonoidalCategory ((abelianQuotientStack J A'' B'' d'').obj ⟨op U⟩) :=
      quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩
    letI : SymmetricCategory ((abelianQuotientStack J A B d).obj ⟨op U⟩) :=
      quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩
    letI : SymmetricCategory ((abelianQuotientStack J A' B' d').obj ⟨op U⟩) :=
      quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩
    letI : SymmetricCategory ((abelianQuotientStack J A'' B'' d'').obj ⟨op U⟩) :=
      quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩
    letI : ((F₁.trans φ₀ φ₁ comm).app ⟨op U⟩).toFunctor.Braided := F₁.fiber φ₀ φ₁ comm U
    letI : ((F₂.trans ψ₀ ψ₁ comm').app ⟨op U⟩).toFunctor.Braided := F₂.fiber ψ₀ ψ₁ comm' U
    letI : ((F₃.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
        (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).app ⟨op U⟩).toFunctor.Braided :=
      F₃.fiber _ _ _ U
    letI : ((Pseudofunctor.StrongTrans.vcomp (F₁.trans φ₀ φ₁ comm)
        (F₂.trans ψ₀ ψ₁ comm')).app ⟨op U⟩).toFunctor.Braided :=
      @Functor.Braided.instComp _ _
        (quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩)
        (quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩).toBraidedCategory
        _ _
        (quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩)
        (quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩).toBraidedCategory
        _ _
        (quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩)
        (quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩).toBraidedCategory
        _ _ (F₁.fiber φ₀ φ₁ comm U) (F₂.fiber ψ₀ ψ₁ comm' U)
    NatTrans.IsMonoidal (eqToHom hl ≫ (Cat.Hom.isoMk
      (QuotientObject.canonicalPushforwardCompositor (J := J.over U)
        ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁)
        (by rw [← Functor.map_comp, ← Functor.map_comp, comm])
        ((J.overPullback AddCommGrpCat U).map ψ₀)
        ((J.overPullback AddCommGrpCat U).map ψ₁)
        (by rw [← Functor.map_comp, ← Functor.map_comp, comm']))).hom ≫
      eqToHom hr.symm).toNatTrans := by
  let R := J.overPullback AddCommGrpCat U
  have commcompG : d ≫ (φ₁ ≫ ψ₁) = (φ₀ ≫ ψ₀) ≫ d'' := by
    rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]
  have commcompSlice : (R.map d) ≫ ((R.map φ₁) ≫ (R.map ψ₁)) =
      ((R.map φ₀) ≫ (R.map ψ₀)) ≫ (R.map d'') := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact (R.map_commSq (CommSq.mk commcompG)).w
  have hf₁ : ((F₁.trans φ₀ φ₁ comm).app ⟨op U⟩).toFunctor =
      QuotientObject.pushforward (R.map φ₀) (R.map φ₁)
        (R.map_commSq (CommSq.mk comm)).w :=
    congrArg Cat.Hom.toFunctor (hF₁.1 φ₀ φ₁ comm U)
  have hf₂ : ((F₂.trans ψ₀ ψ₁ comm').app ⟨op U⟩).toFunctor =
      QuotientObject.pushforward (R.map ψ₀) (R.map ψ₁)
        (R.map_commSq (CommSq.mk comm')).w :=
    congrArg Cat.Hom.toFunctor (hF₂.1 ψ₀ ψ₁ comm' U)
  exact QuotientObject.composition_modification_isMonoidal_slice
    (T := (F₃.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcompG).app ⟨op U⟩)
    (T' := (Pseudofunctor.StrongTrans.vcomp (F₁.trans φ₀ φ₁ comm)
      (F₂.trans ψ₀ ψ₁ comm')).app ⟨op U⟩)
    (F := ((F₁.trans φ₀ φ₁ comm).app ⟨op U⟩).toFunctor)
    (G := ((F₂.trans ψ₀ ψ₁ comm').app ⟨op U⟩).toFunctor)
    (iF := F₁.fiber φ₀ φ₁ comm U)
    (iG := F₂.fiber ψ₀ ψ₁ comm' U)
    (c₀ := R.map (φ₀ ≫ ψ₀)) (c₁ := R.map (φ₁ ≫ ψ₁))
    U (R.map φ₀) (R.map ψ₀) (R.map φ₁) (R.map ψ₁)
    (R.map_commSq (CommSq.mk comm)).w (R.map_commSq (CommSq.mk comm')).w commcompSlice
    hl hr hf₁ hf₂
    (QuotientObject.fiber_choose_transport F₁ hF₁ φ₀ φ₁ comm U)
    (QuotientObject.fiber_choose_transport F₂ hF₂ ψ₀ ψ₁ comm' U)
    (F₃.fiber (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcompG U)
    (@Functor.Braided.instComp (sliceQuotientObjects J A B d U) _
      (quotientPicardMonoidal J (Arrow.mk d) ⟨op U⟩)
      (quotientPicardSymmetric J (Arrow.mk d) ⟨op U⟩).toBraidedCategory
      (sliceQuotientObjects J A' B' d' U) _
      (quotientPicardMonoidal J (Arrow.mk d') ⟨op U⟩)
      (quotientPicardSymmetric J (Arrow.mk d') ⟨op U⟩).toBraidedCategory
      (sliceQuotientObjects J A'' B'' d'' U) _
      (quotientPicardMonoidal J (Arrow.mk d'') ⟨op U⟩)
      (quotientPicardSymmetric J (Arrow.mk d'') ⟨op U⟩).toBraidedCategory
      _ _ (F₁.fiber φ₀ φ₁ comm U) (F₂.fiber ψ₀ ψ₁ comm' U))
    (R.map_comp φ₀ ψ₀) (R.map_comp φ₁ ψ₁)
    (R.map_commSq (CommSq.mk commcompG)).w
    (QuotientObject.fiber_choose_transport F₃ hF₃ (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁) commcompG U) HEq.rfl

/-- A modification whose slice components are the canonical compositor
`QuotientObject.canonicalPushforwardCompositor` of the slice pushforward functors is
fibrewise invertible and monoidal. -/
@[blueprint "def.stack_layer.users.normal_cone.joint_monoidal_assignment.composition_modification_monoidality"]
theorem QuotientObject.MonoidalStackMorphism.composition_modification_is_monoidal
    {A B A' B' A'' B'' : Sheaf J AddCommGrpCat.{w}} {d : A ⟶ B}
    {d' : A' ⟶ B'} {d'' : A'' ⟶ B''}
    (F₁ : QuotientObject.MonoidalStackMorphism J A B A' B' d d'
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))))
    (hF₁ : QuotientObject.MonoidalStackMorphism.fiberCompatible d d' F₁)
    (F₂ : QuotientObject.MonoidalStackMorphism J A' B' A'' B'' d' d''
      (Classical.choose (abelianQuotientStack_picardStructure J A' B' d'))
      (Classical.choose (abelianQuotientStack_picardStructure J A'' B'' d''))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d')))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A'' B'' d''))))
    (hF₂ : QuotientObject.MonoidalStackMorphism.fiberCompatible d' d'' F₂)
    (F₃ : QuotientObject.MonoidalStackMorphism J A B A'' B'' d d''
      (Classical.choose (abelianQuotientStack_picardStructure J A B d))
      (Classical.choose (abelianQuotientStack_picardStructure J A'' B'' d''))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d)))
      (Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A'' B'' d''))))
    (hF₃ : QuotientObject.MonoidalStackMorphism.fiberCompatible d d'' F₃)
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B')
    (comm : d ≫ φ₁ = φ₀ ≫ d') (ψ₀ : A' ⟶ A'') (ψ₁ : B' ⟶ B'')
    (comm' : d' ≫ ψ₁ = ψ₀ ≫ d'')
    (Γ : Pseudofunctor.StrongTrans.Modification
        (F₃.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
          (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc]))
        (Pseudofunctor.StrongTrans.vcomp (F₁.trans φ₀ φ₁ comm) (F₂.trans ψ₀ ψ₁ comm')))
    (hΓ : ∀ U : C,
        let c := QuotientObject.canonicalPushforwardCompositor (J := J.over U)
        let e := c ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm])
          ((J.overPullback AddCommGrpCat U).map ψ₀)
          ((J.overPullback AddCommGrpCat U).map ψ₁)
          (by rw [← Functor.map_comp, ← Functor.map_comp, comm'])
        ∃ (hl : (F₃.trans (φ₀ ≫ ψ₀) (φ₁ ≫ ψ₁)
              (by rw [← Category.assoc, comm, Category.assoc, comm', Category.assoc])).app ⟨op U⟩ =
            (QuotientObject.pushforward
              ((J.overPullback AddCommGrpCat U).map φ₀ ≫ (J.overPullback AddCommGrpCat U).map ψ₀)
              ((J.overPullback AddCommGrpCat U).map φ₁ ≫ (J.overPullback AddCommGrpCat U).map ψ₁)
              (by rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm,
                Category.assoc, ← Functor.map_comp, ← Functor.map_comp, comm', Category.assoc])).toCatHom)
          (hr : (Pseudofunctor.StrongTrans.vcomp (F₁.trans φ₀ φ₁ comm)
              (F₂.trans ψ₀ ψ₁ comm')).app ⟨op U⟩ =
            ((let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w) ⋙
              (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map ψ₀) (restrict.map ψ₁) (restrict.map_commSq (CommSq.mk comm')).w)).toCatHom),
          Γ.app ⟨op U⟩ = eqToHom hl ≫ (Cat.Hom.isoMk e).hom ≫ eqToHom hr.symm) :
      QuotientObject.MonoidalStackMorphism.compositionMonoidal _ _ _ _ _ _
        F₁ F₂ F₃ φ₀ φ₁ comm ψ₀ ψ₁ comm' Γ := by
  intro U
  obtain ⟨hl, hr, hΓapp⟩ := hΓ U
  refine ⟨?_, ?_⟩
  · rw [hΓapp]
    exact IsIso.comp_isIso' (Iso.isIso_hom (eqToIso hl))
      (IsIso.comp_isIso' (Iso.isIso_hom _) (Iso.isIso_hom (eqToIso hr.symm)))
  · rw [hΓapp]
    exact QuotientObject.composition_modification_isMonoidal_at F₁ hF₁ F₂ hF₂ F₃ hF₃
      φ₀ φ₁ comm ψ₀ ψ₁ comm' U hl hr

end HodgeAtoms.Stack

end

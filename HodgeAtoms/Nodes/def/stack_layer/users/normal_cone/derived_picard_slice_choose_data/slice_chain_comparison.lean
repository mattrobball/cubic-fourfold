module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.truncation_iso_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w ux vx uxu vxu u' v'

/-- The composite of two additive equivalences of Picard stack diagrams is an
additive equivalence. -/
theorem picardStackDiagram_comp_isEquivalence {B : Type*} [Category* B]
    {P Q L : PicardStackDiagram B}
    {hP : P.Transition} {hQ : Q.Transition} {hL : L.Transition}
    {a : P.Hom Q hP hQ} {b : Q.Hom L hQ hL}
    (ha : PicardStackDiagram.IsEquivalence a)
    (hb : PicardStackDiagram.IsEquivalence b) :
    PicardStackDiagram.IsEquivalence (a.comp b) := by
  obtain ⟨a', haL, haR⟩ := ha
  obtain ⟨b', hbL, hbR⟩ := hb
  open PicardStackMorphism in
  refine ⟨b'.comp a', ?_, ?_⟩
  · exact (comp_assoc_isIsomorphic a b (b'.comp a')).trans <|
      (IsIsomorphic.comp (IsIsomorphic.refl a)
        ((comp_assoc_isIsomorphic b b' a').symm.trans <|
          (IsIsomorphic.comp hbL (IsIsomorphic.refl a')).trans
            (id_comp_isIsomorphic a'))).trans haL
  · exact (comp_assoc_isIsomorphic b' a' (a.comp b)).trans <|
      (IsIsomorphic.comp (IsIsomorphic.refl b')
        ((comp_assoc_isIsomorphic a' a b).symm.trans <|
          (IsIsomorphic.comp haR (IsIsomorphic.refl b)).trans
            (id_comp_isIsomorphic b))).trans hbR

/-- Pasting two adjacent squares of additive morphisms of Picard stack
diagrams: the composite square is isomorphic by an invertible monoidal
modification to the composite square along the other route. -/
theorem picardStackMorphism_paste_squares {B : Type*} [Category* B]
    {P₁ P₂ Q₁ Q₂ L₁ L₂ : Pseudofunctor (LocallyDiscrete B) Cat.{v', u'}}
    {MP₁ : ∀ X, MonoidalCategory (P₁.obj X)} {MP₂ : ∀ X, MonoidalCategory (P₂.obj X)}
    {MQ₁ : ∀ X, MonoidalCategory (Q₁.obj X)} {MQ₂ : ∀ X, MonoidalCategory (Q₂.obj X)}
    {ML₁ : ∀ X, MonoidalCategory (L₁.obj X)} {ML₂ : ∀ X, MonoidalCategory (L₂.obj X)}
    {SP₁ : ∀ X, letI := MP₁ X; SymmetricCategory (P₁.obj X)}
    {SP₂ : ∀ X, letI := MP₂ X; SymmetricCategory (P₂.obj X)}
    {SQ₁ : ∀ X, letI := MQ₁ X; SymmetricCategory (Q₁.obj X)}
    {SQ₂ : ∀ X, letI := MQ₂ X; SymmetricCategory (Q₂.obj X)}
    {SL₁ : ∀ X, letI := ML₁ X; SymmetricCategory (L₁.obj X)}
    {SL₂ : ∀ X, letI := ML₂ X; SymmetricCategory (L₂.obj X)}
    {RP₁ : ∀ {X Y} (f : X ⟶ Y), letI := MP₁ X; letI := MP₁ Y; (P₁.map f).toFunctor.Monoidal}
    {RP₂ : ∀ {X Y} (f : X ⟶ Y), letI := MP₂ X; letI := MP₂ Y; (P₂.map f).toFunctor.Monoidal}
    {RQ₁ : ∀ {X Y} (f : X ⟶ Y), letI := MQ₁ X; letI := MQ₁ Y; (Q₁.map f).toFunctor.Monoidal}
    {RQ₂ : ∀ {X Y} (f : X ⟶ Y), letI := MQ₂ X; letI := MQ₂ Y; (Q₂.map f).toFunctor.Monoidal}
    {RL₁ : ∀ {X Y} (f : X ⟶ Y), letI := ML₁ X; letI := ML₁ Y; (L₁.map f).toFunctor.Monoidal}
    {RL₂ : ∀ {X Y} (f : X ⟶ Y), letI := ML₂ X; letI := ML₂ Y; (L₂.map f).toFunctor.Monoidal}
    (f : PicardStackMorphism P₁ P₂ MP₁ MP₂ SP₁ SP₂ RP₁ RP₂)
    (g : PicardStackMorphism Q₁ Q₂ MQ₁ MQ₂ SQ₁ SQ₂ RQ₁ RQ₂)
    (k : PicardStackMorphism L₁ L₂ ML₁ ML₂ SL₁ SL₂ RL₁ RL₂)
    (a₁ : PicardStackMorphism P₁ Q₁ MP₁ MQ₁ SP₁ SQ₁ RP₁ RQ₁)
    (a₂ : PicardStackMorphism P₂ Q₂ MP₂ MQ₂ SP₂ SQ₂ RP₂ RQ₂)
    (b₁ : PicardStackMorphism Q₁ L₁ MQ₁ ML₁ SQ₁ SL₁ RQ₁ RL₁)
    (b₂ : PicardStackMorphism Q₂ L₂ MQ₂ ML₂ SQ₂ SL₂ RQ₂ RL₂)
    (h₁ : (f.comp a₂).IsIsomorphic (a₁.comp g))
    (h₂ : (g.comp b₂).IsIsomorphic (b₁.comp k)) :
    (f.comp (a₂.comp b₂)).IsIsomorphic ((a₁.comp b₁).comp k) := by
  open PicardStackMorphism in
  exact (comp_assoc_isIsomorphic f a₂ b₂).symm.trans <|
    (IsIsomorphic.comp h₁ (IsIsomorphic.refl b₂)).trans <|
    (comp_assoc_isIsomorphic a₁ g b₂).trans <|
    (IsIsomorphic.comp (IsIsomorphic.refl a₁) h₂).trans
      (comp_assoc_isIsomorphic a₁ b₁ k).symm

/-- The composite of two natural families of additive comparisons is a
natural family of additive equivalences: pasting the two naturality squares.
This is the public form of the comparison-of-squares argument used for
transported comparisons in `slice_chain_comparison`. -/
@[blueprint "canonical_slice_chain_pasting"]
theorem picardStackMorphism_comparison_of_squares {B : Type*} [Category* B] {B' : Type*} [Category* B']
    (k : B' ⥤ B) {X : Type*} [Category* X]
    {P : X → PicardStackDiagram B} {Q L : X → PicardStackDiagram B'}
    {hP : ∀ K, (P K).Transition} {hQ : ∀ K, (Q K).Transition} {hL : ∀ K, (L K).Transition}
    (f : ∀ {K K' : X}, (K ⟶ K') → (P K).Hom (P K') (hP K) (hP K'))
    (p : ∀ {K K' : X}, (K ⟶ K') → (Q K).Hom (Q K') (hQ K) (hQ K'))
    (fU : ∀ {K K' : X}, (K ⟶ K') → (L K).Hom (L K') (hL K) (hL K'))
    (η : ∀ K, ((P K).reindex k).Hom (Q K)
      (PicardStackDiagram.reindexTransition k (hP K)) (hQ K))
    (τ : ∀ K, (Q K).Hom (L K) (hQ K) (hL K))
    (hη : ∀ K, PicardStackDiagram.IsEquivalence (η K))
    (hτ : ∀ K, PicardStackDiagram.IsEquivalence (τ K))
    (hηNat : ∀ {K K' : X} (g : K ⟶ K'),
      (((f g).reindex k).comp (η K')).IsIsomorphic ((η K).comp (p g)))
    (hτNat : ∀ {K K' : X} (g : K ⟶ K'),
      ((p g).comp (τ K')).IsIsomorphic ((τ K).comp (fU g))) :
    let comp := fun K => (η K).comp (τ K)
    (∀ K, PicardStackDiagram.IsEquivalence (comp K)) ∧
      (∀ {K K' : X} (g : K ⟶ K'),
        (((f g).reindex k).comp (comp K')).IsIsomorphic ((comp K).comp (fU g))) :=
  ⟨fun K => picardStackDiagram_comp_isEquivalence (hη K) (hτ K), fun {K K'} g =>
    picardStackMorphism_paste_squares ((f g).reindex k) (p g) (fU g) (η K) (η K') (τ K) (τ K')
      (hηNat g) (hτNat g)⟩

/-- Transport a comparison along equalities of its diagrams and their transitions. -/
private noncomputable def transport_comparison {B : Type*} [Category* B] {B' : Type*}
    [Category* B'] (k : B' ⥤ B) {X : Type*} [Category* X] {XU : Type*} [Category* XU] (R : X ⥤ XU)
    {H H' : X → PicardStackDiagram B}
    {h : ∀ K, (H K).Transition} {h' : ∀ K, (H' K).Transition}
    {HU HU' : XU → PicardStackDiagram B'}
    {hU : ∀ K, (HU K).Transition} {hU' : ∀ K, (HU' K).Transition}
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) = ⟨H' K, h' K⟩)
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) = ⟨HU' K, hU' K⟩)
    (comp : ∀ K, ((H' K).reindex k).Hom (HU' (R.obj K))
      (PicardStackDiagram.reindexTransition k (h' K)) (hU' (R.obj K)))
    (K : X) : ((H K).reindex k).Hom (HU (R.obj K))
      (PicardStackDiagram.reindexTransition k (h K)) (hU (R.obj K)) :=
  let homType (P : Σ P : PicardStackDiagram B, P.Transition)
      (Q : Σ P : PicardStackDiagram B', P.Transition) :=
    (P.1.reindex k).Hom Q.1 (PicardStackDiagram.reindexTransition k P.2) Q.2
  cast (congrArg₂ homType (hDiag K) (hDiagU (R.obj K))).symm (comp K)

private theorem comparison_transport {B : Type*} [Category* B] {B' : Type*} [Category* B']
    (k : B' ⥤ B) {X : Type*} [Category* X] {XU : Type*} [Category* XU] (R : X ⥤ XU)
    {H H' : X → PicardStackDiagram B}
    {h : ∀ K, (H K).Transition} {h' : ∀ K, (H' K).Transition}
    (f : ∀ {K L : X}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) = ⟨H' K, h' K⟩)
    (good : ∀ {K L : X}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L) → Prop)
    (hf : ∀ {K L : X} (g : K ⟶ L), ∃ g', good g g' ∧ HEq (f g) g')
    {HU HU' : XU → PicardStackDiagram B'}
    {hU : ∀ K, (HU K).Transition} {hU' : ∀ K, (HU' K).Transition}
    (fU : ∀ {K L : XU}, (K ⟶ L) → (HU K).Hom (HU L) (hU K) (hU L))
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) = ⟨HU' K, hU' K⟩)
    (goodU : ∀ {K L : XU}, (K ⟶ L) → (HU' K).Hom (HU' L) (hU' K) (hU' L) → Prop)
    (hfU : ∀ {K L : XU} (g : K ⟶ L), ∃ g', goodU g g' ∧ HEq (fU g) g')
    (comp' : ∀ K, ((H' K).reindex k).Hom (HU' (R.obj K))
      (PicardStackDiagram.reindexTransition k (h' K)) (hU' (R.obj K)))
    (hcanonical : ∀ (c : ∀ {K L : X}, (K ⟶ L) → (H' K).Hom (H' L) (h' K) (h' L))
      (_ : ∀ {K L : X} (g : K ⟶ L), good g (c g))
      (cU : ∀ {K L : XU}, (K ⟶ L) → (HU' K).Hom (HU' L) (hU' K) (hU' L))
      (_ : ∀ {K L : XU} (g : K ⟶ L), goodU g (cU g)),
      ∃ comp : ∀ K : X, ((H' K).reindex k).Hom (HU' (R.obj K))
          (PicardStackDiagram.reindexTransition k (h' K)) (hU' (R.obj K)),
        comp = comp' ∧
        (∀ K, PicardStackDiagram.IsEquivalence (comp K)) ∧
        (∀ {K L : X} (g : K ⟶ L),
          (((c g).reindex k).comp (comp L)).IsIsomorphic ((comp K).comp (cU (R.map g))))) :
    let comp := transport_comparison k R hDiag hDiagU comp'
    (∀ K, PicardStackDiagram.IsEquivalence (comp K)) ∧
      (∀ {K L : X} (g : K ⟶ L),
        (((f g).reindex k).comp (comp L)).IsIsomorphic ((comp K).comp (fU (R.map g)))) := by
  obtain rfl : H = H' := funext fun K => congrArg Sigma.fst (hDiag K)
  obtain rfl : HU = HU' := funext fun K => congrArg Sigma.fst (hDiagU K)
  obtain rfl : h = h' := funext fun K => eq_of_heq (Sigma.mk.inj (hDiag K)).2
  obtain rfl : hU = hU' := funext fun K => eq_of_heq (Sigma.mk.inj (hDiagU K)).2
  have hf' : ∀ {K L : X} (g : K ⟶ L), good g (f g) := by
    intro K L g
    obtain ⟨g', hg', hheq⟩ := hf g
    rwa [eq_of_heq hheq]
  have hfU' : ∀ {K L : XU} (g : K ⟶ L), goodU g (fU g) := by
    intro K L g
    obtain ⟨g', hg', hheq⟩ := hfU g
    rwa [eq_of_heq hheq]
  obtain ⟨comp, hEq, hEquiv, hNat⟩ := hcanonical @f @hf' @fU @hfU'
  subst comp
  have hTransport (K) : transport_comparison k R hDiag hDiagU comp' K = comp' K := by
    unfold transport_comparison
    rfl
  exact ⟨fun K => by simpa only [hTransport] using hEquiv K,
    fun {_ _} g => by simpa only [hTransport] using hNat g⟩

/-- Arrow-level quotient restriction followed by the pushforward of an arrow isomorphism. -/
noncomputable def quotientPicardSliceComparison
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d : Arrow (Sheaf J AddCommGrpCat.{w})}
    {e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    (iso : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ≅ e) :
    ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
      (PicardStackDiagram.ofArrow (J.over U) e)
      (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
      (quotientPicardRestriction (J.over U) e) :=
  (quotientPicardSliceRestriction J U d).comp (additiveQuotientPushforward (J.over U) iso.hom)

theorem quotientPicardSliceComparison_def
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d : Arrow (Sheaf J AddCommGrpCat.{w})}
    {e : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    (iso : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ≅ e) :
    quotientPicardSliceComparison J U (d := d) iso =
      (quotientPicardSliceRestriction J U d).comp
        (additiveQuotientPushforward (J.over U) iso.hom) := by
  rfl

private theorem canonical_comparison
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X] {XU : Type uxu} [Category.{vxu} XU]
    (R : X ⥤ XU)
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w}))
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅ R ⋙ TU)
    (c : ∀ {K L : X}, (K ⟶ L) → (PicardStackDiagram.ofArrow J (T.obj K)).Hom
      (PicardStackDiagram.ofArrow J (T.obj L))
      (quotientPicardRestriction J (T.obj K)) (quotientPicardRestriction J (T.obj L)))
    (hc : ∀ {K L : X} (g : K ⟶ L), IsAdditiveQuotientPushforward J (T.map g) (c g))
    (cU : ∀ {K L : XU}, (K ⟶ L) → (PicardStackDiagram.ofArrow (J.over U) (TU.obj K)).Hom
      (PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
      (quotientPicardRestriction (J.over U) (TU.obj K))
      (quotientPicardRestriction (J.over U) (TU.obj L)))
    (hcU : ∀ {K L : XU} (g : K ⟶ L),
      IsAdditiveQuotientPushforward (J.over U) (TU.map g) (cU g)) :
    ∃ comp : ∀ K : X,
        ((PicardStackDiagram.ofArrow J (T.obj K)).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U) (TU.obj (R.obj K)))
          (PicardStackDiagram.reindexTransition (Over.forget U).op
            (quotientPicardRestriction J (T.obj K)))
          (quotientPicardRestriction (J.over U) (TU.obj (R.obj K))),
      (comp = fun K => quotientPicardSliceComparison J U (d := T.obj K) (eTrunc.app K)) ∧
      (∀ K, PicardStackDiagram.IsEquivalence (comp K)) ∧
      (∀ {K L : X} (g : K ⟶ L),
        (((c g).reindex (Over.forget U).op).comp (comp L)).IsIsomorphic
          ((comp K).comp (cU (R.map g)))) := by
  obtain ⟨η, hη, hηEquiv, hηNat⟩ := quotientPicardSliceRestriction_witness J U
  have hEx : ∀ {K L : X} (g : K ⟶ L), ∃ p, IsAdditiveQuotientPushforward (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map (T.map g)) p :=
    fun g => ⟨additiveQuotientPushforward (J.over U) _,
      additiveQuotientPushforward_spec (J.over U) _⟩
  choose p hp using @hEx
  obtain ⟨τ, hτ, hτEquiv, hτNat⟩ :=
    truncationIso_picardComparison_witness (J.over U)
      (fun K => (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (T.obj K))
      (fun K => TU.obj (R.obj K))
      (fun g => (J.overPullback AddCommGrpCat.{w} U).mapArrow.map (T.map g))
      (fun g => TU.map (R.map g))
      (fun K => eTrunc.app K) (fun g => eTrunc.hom.naturality g)
      (fun {_ _} g => p g) (fun {_ _} g => cU (R.map g))
      (fun {_ _} g => hp g) (fun {_ _} g => hcU (R.map g))
  refine ⟨fun K => (η (T.obj K)).comp (τ K), ?_, ?_⟩
  · funext K
    exact (congrArg₂ PicardStackMorphism.comp
      (congrFun hη (T.obj K)) (congrFun hτ K)).trans
        (quotientPicardSliceComparison_def J U (d := T.obj K) (eTrunc.app K)).symm
  · exact picardStackMorphism_comparison_of_squares (Over.forget U).op
      (P := fun K => PicardStackDiagram.ofArrow J (T.obj K))
      (Q := fun K => PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (T.obj K)))
      (L := fun K => PicardStackDiagram.ofArrow (J.over U) (TU.obj (R.obj K)))
      (hP := fun K => quotientPicardRestriction J (T.obj K))
      (hQ := fun K => quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj (T.obj K)))
      (hL := fun K => quotientPicardRestriction (J.over U) (TU.obj (R.obj K)))
      c (fun {_ _} g => p g) (fun {_ _} g => cU (R.map g))
      (fun K => η (T.obj K)) τ (fun K => hηEquiv (T.obj K)) hτEquiv
      (fun {_ _} g => hηNat (T.map g) (c g) (p g) (hc g) (hp g)) hτNat


/-- The arrow-level restriction and truncation comparison, transported to
the specified diagrams and transitions. -/
noncomputable def sliceChainComparisonMap
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X] {XU : Type uxu} [Category.{vxu} XU]
    (R : X ⥤ XU)
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w}))
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅ R ⋙ TU)
    (H : X → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩)
    (HU : XU → PicardStackDiagram.{max u v, v, max u v (w + 1), max u v w} (Over U)ᵒᵖ)
    (hU : ∀ K, (HU K).Transition)
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow (J.over U) (TU.obj K),
        quotientPicardRestriction (J.over U) (TU.obj K)⟩) :
    ∀ K : X, ((H K).reindex (Over.forget U).op).Hom (HU (R.obj K))
      (PicardStackDiagram.reindexTransition (Over.forget U).op (h K)) (hU (R.obj K)) :=
  transport_comparison (Over.forget U).op R hDiag hDiagU
    (fun K => quotientPicardSliceComparison J U (d := T.obj K) (eTrunc.app K))

/-- The transported comparison agrees with the arrow-level composite. -/
theorem sliceChainComparisonMap_heq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X] {XU : Type uxu} [Category.{vxu} XU]
    (R : X ⥤ XU)
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w}))
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅ R ⋙ TU)
    (H : X → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩)
    (HU : XU → PicardStackDiagram.{max u v, v, max u v (w + 1), max u v w} (Over U)ᵒᵖ)
    (hU : ∀ K, (HU K).Transition)
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow (J.over U) (TU.obj K),
        quotientPicardRestriction (J.over U) (TU.obj K)⟩) :
    ∀ K : X, HEq (sliceChainComparisonMap J U R T TU eTrunc H h hDiag HU hU hDiagU K)
      (quotientPicardSliceComparison J U (d := T.obj K) (eTrunc.app K)) := by
  intro K
  unfold sliceChainComparisonMap transport_comparison
  exact cast_heq _ _

/-- The transported arrow-level composite is a chain comparison equivalence. -/
theorem sliceChainComparisonMap_spec
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X] {XU : Type uxu} [Category.{vxu} XU]
    (R : X ⥤ XU)
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w}))
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅ R ⋙ TU)
    (H : X → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (chain : ∀ {K L : X}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩)
    (hChain : ∀ {K L : X} (g : K ⟶ L),
      ∃ g' : (PicardStackDiagram.ofArrow J (T.obj K)).Hom
          (PicardStackDiagram.ofArrow J (T.obj L))
          (quotientPicardRestriction J (T.obj K)) (quotientPicardRestriction J (T.obj L)),
        IsAdditiveQuotientPushforward J (T.map g) g' ∧ HEq (chain g) g')
    (HU : XU → PicardStackDiagram.{max u v, v, max u v (w + 1), max u v w} (Over U)ᵒᵖ)
    (hU : ∀ K, (HU K).Transition)
    (chainU : ∀ {K L : XU}, (K ⟶ L) → (HU K).Hom (HU L) (hU K) (hU L))
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow (J.over U) (TU.obj K),
        quotientPicardRestriction (J.over U) (TU.obj K)⟩)
    (hChainU : ∀ {K L : XU} (g : K ⟶ L),
      ∃ g' : (PicardStackDiagram.ofArrow (J.over U) (TU.obj K)).Hom
          (PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
          (quotientPicardRestriction (J.over U) (TU.obj K))
          (quotientPicardRestriction (J.over U) (TU.obj L)),
        IsAdditiveQuotientPushforward (J.over U) (TU.map g) g' ∧ HEq (chainU g) g') :
    let comp := sliceChainComparisonMap J U R T TU eTrunc H h hDiag HU hU hDiagU
    (∀ K, PicardStackDiagram.IsEquivalence (comp K)) ∧
      (∀ {K L : X} (g : K ⟶ L),
        (((chain g).reindex (Over.forget U).op).comp (comp L)).IsIsomorphic
          ((comp K).comp (chainU (R.map g)))) := by
  exact comparison_transport (Over.forget U).op R
    (H' := fun K => PicardStackDiagram.ofArrow J (T.obj K))
    (h' := fun K => quotientPicardRestriction J (T.obj K))
    (HU' := fun K => PicardStackDiagram.ofArrow (J.over U) (TU.obj K))
    (hU' := fun K => quotientPicardRestriction (J.over U) (TU.obj K))
    @chain hDiag (fun {_ _} g f => IsAdditiveQuotientPushforward J (T.map g) f) @hChain
    @chainU hDiagU (fun {_ _} g f => IsAdditiveQuotientPushforward (J.over U) (TU.map g) f)
    @hChainU
    (fun K => quotientPicardSliceComparison J U (d := T.obj K) (eTrunc.app K))
    (fun c hc cU hcU => canonical_comparison J U R T TU eTrunc @c @hc @cU @hcU)

/-- Combine arrow-level quotient Picard slice restriction with a natural isomorphism
of arrow-valued functors to obtain chain-level additive comparison equivalences for
any two families of diagrams and chain representatives agreeing with quotient pushforwards. -/
@[blueprint "slice_chain_comparison"]
theorem sliceChainComparison
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {X : Type ux} [Category.{vx} X] {XU : Type uxu} [Category.{vxu} XU]
    (R : X ⥤ XU)
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w}))
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (eTrunc : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅ R ⋙ TU)
    (H : X → PicardStackDiagram.{u, v, max u v (w + 1), max u v w} Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (chain : ∀ {K L : X}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hDiag : ∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩)
    (hChain : ∀ {K L : X} (g : K ⟶ L),
      ∃ g' : (PicardStackDiagram.ofArrow J (T.obj K)).Hom
          (PicardStackDiagram.ofArrow J (T.obj L))
          (quotientPicardRestriction J (T.obj K)) (quotientPicardRestriction J (T.obj L)),
        IsAdditiveQuotientPushforward J (T.map g) g' ∧ HEq (chain g) g')
    (HU : XU → PicardStackDiagram.{max u v, v, max u v (w + 1), max u v w} (Over U)ᵒᵖ)
    (hU : ∀ K, (HU K).Transition)
    (chainU : ∀ {K L : XU}, (K ⟶ L) → (HU K).Hom (HU L) (hU K) (hU L))
    (hDiagU : ∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) =
      ⟨PicardStackDiagram.ofArrow (J.over U) (TU.obj K),
        quotientPicardRestriction (J.over U) (TU.obj K)⟩)
    (hChainU : ∀ {K L : XU} (g : K ⟶ L),
      ∃ g' : (PicardStackDiagram.ofArrow (J.over U) (TU.obj K)).Hom
          (PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
          (quotientPicardRestriction (J.over U) (TU.obj K))
          (quotientPicardRestriction (J.over U) (TU.obj L)),
        IsAdditiveQuotientPushforward (J.over U) (TU.map g) g' ∧ HEq (chainU g) g') :
    ∃ comp : ∀ K : X, ((H K).reindex (Over.forget U).op).Hom (HU (R.obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h K)) (hU (R.obj K)),
      (∀ K, PicardStackDiagram.IsEquivalence (comp K)) ∧
      (∀ {K L : X} (g : K ⟶ L),
        (((chain g).reindex (Over.forget U).op).comp (comp L)).IsIsomorphic
          ((comp K).comp (chainU (R.map g)))) := by
  refine ⟨sliceChainComparisonMap J U R T TU eTrunc H h hDiag HU hU hDiagU, ?_⟩
  exact sliceChainComparisonMap_spec J U R T TU eTrunc H h @chain hDiag @hChain
    HU hU @chainU hDiagU @hChainU


end HodgeAtoms.Stack

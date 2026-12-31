module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_scaling_curve.below_rank_translation_whole_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack.etale_atlas_invariants
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.points_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack.points_irreducible
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private lemma belowRankTranslationZeroSection_closureClause
    {K : Type u} [Field K] (N T : Over (Spec (CommRingCat.of K)))
    {z : N.left ⟶ T.left}
    {W : ClosedSubstack (schemeStack T.left)}
    {pZ : StackInGroupoids.Hom (schemeStack N.left) W.toStack}
    (hpZsurj : Function.Surjective (StackPoints.ofScheme pZ))
    (hpZincl : pZ.vcomp
      (W.inclusionOver (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom)))).left =
        schemeStackMap z)
    (η : T.left) (hη : closure {η} = Set.range z)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W.toStack)
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q) :
    closure {StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) η} =
      Set.range (StackPoints.ofScheme (q.vcomp
        (W.inclusionOver (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom)))).left)) := by
  have haSmooth : IsRepresentableWith (HoldsViaSome @Smooth) q := by
    refine ⟨hqE.1, hqE.2.1, fun S b => ?_⟩
    obtain ⟨R, p, hp⟩ := hqE.2.2 S b
    let _ : Etale (yoneda.preimage (p.a ≫ R.toBase)) := hp
    exact ⟨R, p, inferInstance⟩
  have hqSurj : Function.Surjective (StackPoints.ofScheme q) :=
    smoothAtlas_pointOfScheme_surjective W.toStack ⟨U, q, haSmooth, hqS⟩
  obtain ⟨fincl, -, hfincl⟩ := points_map_continuous_native (W.inclusionOver (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom)))).left
  have hrange1 : Set.range (StackPoints.ofScheme (q.vcomp (W.inclusionOver (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom)))).left)) =
      Set.range fincl := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨StackPoints.ofScheme q s, hfincl U q s⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨s, rfl⟩ := hqSurj x
      exact ⟨s, (hfincl U q s).symm⟩
  have hrange2 : Set.range fincl =
      Set.range (StackPoints.ofScheme (schemeStackMap z)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨s, rfl⟩ := hpZsurj x
      exact ⟨s, ((hfincl N.left pZ s).trans
        (congrArg (fun g => StackPoints.ofScheme g s) hpZincl)).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨StackPoints.ofScheme pZ s, ?_⟩
      exact (hfincl N.left pZ s).trans
        (congrArg (fun g => StackPoints.ofScheme g s) hpZincl)
  have hrange3 : Set.range (StackPoints.ofScheme (schemeStackMap z)) =
      (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor)) ''
        Set.range z := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨z.base s, ⟨s, rfl⟩,
        (StackPoints.ofScheme_precomp
          (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) z s).symm⟩
    · rintro ⟨t, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, StackPoints.ofScheme_precomp
        (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) z s⟩
  have hhomeo := isHomeomorph_stackPointsOfScheme_id T.left
  have h0 : closure {StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) η} = (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor)) '' closure {η} := by
    conv_lhs => rw [← Set.image_singleton]
    exact (hhomeo.image_closure {η}).symm
  rw [h0, hη, ← hrange3, ← hrange2, ← hrange1]

/-- Step of `below_rank_translation_map`: a closed immersion of normal integral schemes
with `m`-dimensional source and `(m+1)`-dimensional target determines an integral closed
substack `D` of the scheme stack of the target, isomorphic to the source, and the generic
point of the image is the closure of the point `η`. -/
@[blueprint "below_rank_translation_zero_section"]
theorem belowRankTranslationZeroSection
    {K : Type u} [Field K] (N T : Over (Spec (CommRingCat.of K)))
    (hNint : IsIntegral N.left) (hNnorm : IsNormalScheme N.left)
    (hTint : IsIntegral T.left) (hTnorm : IsNormalScheme T.left)
    (hTsep : IsSeparated T.hom) (hTlft : LocallyOfFiniteType T.hom)
    (hTqc : QuasiCompact T.hom)
    (m : ℤ) (hm : 0 ≤ m)
    (hNdim : topologicalKrullDim N.left = WithBot.some (Int.toNat m : ℕ∞))
    (hTdim : topologicalKrullDim T.left =
      (if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥))
    (z : N.left ⟶ T.left) (hz : AlgebraicGeometry.IsClosedImmersion z)
    (hzOver : z ≫ T.hom = N.hom)
    (η : T.left) (hη : closure {η} = Set.range z) :
    let S : StackOver (Spec (CommRingCat.of K)) :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))
    let zOver : Over.mk (AlgSpace.ofScheme.map N.hom) ⟶
        Over.mk (AlgSpace.ofScheme.map T.hom) :=
      Over.homMk (AlgSpace.ofScheme.map z) (by
        change AlgSpace.ofScheme.map z ≫ AlgSpace.ofScheme.map T.hom = _
        rw [← AlgSpace.ofScheme.map_comp, hzOver]
        rfl)
    let zS : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) S :=
      StackOver.ofAlgSpaceMap zOver
    ∃ (hS : IsDeligneMumford S.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack S ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack S)
      (D : {D : IntegralSubstack.IntegralClosedSubstack S //
        D.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
      (e : (D.1.W.toStackOver S).toOver ≅
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).toOver),
      (e.inv.left.vcomp (D.1.W.inclusionOver S).left = zS.left) ∧
      (∀ (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) D.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) q →
        IsRepresentableWith (HoldsViaSome @Surjective) q →
        closure {(StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack T.left).toSchPseudofunctor) η)} =
          Set.range (StackPoints.ofScheme
            (q.vcomp ((D.1.W.inclusionOver S)).left))) := by
  intro S zOver zS
  classical
  letI : AlgebraicGeometry.IsClosedImmersion z := hz
  letI : IsIntegral N.left := hNint
  have hSeq : S.X = schemeStack T.left := rfl
  have hS : IsDeligneMumford S.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S := by
    have hgood := @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) T hTsep hTlft hTqc
    have h1 : IsDeligneMumford
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))).X := by
      simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    have h2 : dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) := by
      simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    have h3 : dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map T.hom))) := by
      simpa [StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
    exact ⟨h1, h2, h3⟩
  obtain ⟨W0, hW0⟩ := closedSubstack_of_isClosedImmersion z
  let W : ClosedSubstack S.X := W0
  have hW : ∀ (T' : Scheme.{u}) (f : T' ⟶ T.left),
      W.objects.prop ⟨op T'⟩ ⟨⟨f⟩⟩ ↔ ∃ g : T' ⟶ N.left, g ≫ z = f := hW0
  have hzS : zS.left = schemeStackMap z := by
    rw [StackOver.ofAlgSpaceMap_left zOver]
    rfl
  have thinZ : ∀ (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack N.left).toSchPseudofunctor.obj ⟨b⟩) (k₁ l₁ : x ⟶ y),
      k₁ = l₁ := by
    intro b x y k₁ l₁
    exact Subsingleton.elim (α := x.down ⟶ y.down) k₁ l₁
  have hW_thin : ∀ (b : Scheme.{u}ᵒᵖ)
      (w₁ w₂ : W.toStack.toSchPseudofunctor.obj ⟨b⟩) (α β : w₁ ⟶ w₂), α = β := by
    intro b w₁ w₂ α β
    cases α; cases β
    congr 1
    exact Subsingleton.elim (α := w₁.obj.down ⟶ w₂.obj.down) _ _
  have hW_eq : ∀ (b : Scheme.{u}ᵒᵖ)
      (w₁ w₂ : W.toStack.toSchPseudofunctor.obj ⟨b⟩), (w₁ ⟶ w₂) → w₁ = w₂ := by
    intro b w₁ w₂ α
    have hobj : w₁.obj = w₂.obj := ULift.ext (Discrete.ext (hom_eq (yoneda.obj T.left) α.hom))
    cases w₁; cases w₂; cases hobj; rfl
  let pZ : StackInGroupoids.Hom (schemeStack N.left) W.toStack :=
    { app := fun ⟨b⟩ =>
        Cat.Hom.ofFunctor
          { obj := fun φ => ⟨⟨⟨φ.down.as ≫ z⟩⟩,
              (hW b.unop (φ.down.as ≫ z)).2 ⟨φ.down.as, rfl⟩⟩
            map := fun {φ₁ φ₂} α => by
              have hφ : φ₁ = φ₂ := ULift.ext (Discrete.ext (Discrete.eq_of_hom α))
              subst hφ
              exact 𝟙 _
            map_id := fun _ => hW_thin b _ _ _ _
            map_comp := fun _ _ => hW_thin b _ _ _ _ }
      naturality := fun {b b'} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun φ => eqToIso (CategoryTheory.ObjectProperty.FullSubcategory.ext
            (ULift.ext (Discrete.ext (Category.assoc u.as.unop φ.down.as z)))))
          (fun _ => hW_thin b'.as _ _ _ _))
      naturality_naturality := fun _ => by ext x; exact hW_thin _ _ _ _ _
      naturality_id := fun _ => by ext x; exact hW_thin _ _ _ _ _
      naturality_comp := fun _ _ => by ext x; exact hW_thin _ _ _ _ _ }
  have hpZ_obj : ∀ (T' : Scheme.{u}) (φ : T' ⟶ N.left),
      ((pZ.app ⟨op T'⟩).toFunctor.obj ⟨⟨φ⟩⟩).obj = ⟨⟨φ ≫ z⟩⟩ := by
    intro T' φ
    rfl
  let liftZ (T' : Scheme.{u}) (w : W.toStack.toSchPseudofunctor.obj ⟨op T'⟩) :
      T' ⟶ N.left :=
    Classical.choose ((hW T' w.obj.down.as).1 w.property)
  have hliftZ (T' : Scheme.{u}) (w : W.toStack.toSchPseudofunctor.obj ⟨op T'⟩) :
      liftZ T' w ≫ z = w.obj.down.as :=
    Classical.choose_spec ((hW T' w.obj.down.as).1 w.property)
  let pZInv : StackInGroupoids.Hom W.toStack (schemeStack N.left) :=
    { app := fun ⟨b⟩ =>
        Cat.Hom.ofFunctor
          { obj := fun w => ⟨⟨liftZ b.unop w⟩⟩
            map := fun {w₁ w₂} α => by
              have hw := hW_eq b w₁ w₂ α
              subst hw
              exact 𝟙 _
            map_id := fun _ => thinZ b _ _ _ _
            map_comp := fun _ _ => thinZ b _ _ _ _ }
      naturality := fun {b b'} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun w => eqToIso (ULift.ext (Discrete.ext (by
            apply (cancel_mono z).mp
            calc liftZ b'.as.unop ((W.toStack.toSchPseudofunctor.map u).toFunctor.obj w) ≫ z
                = u.as.unop ≫ w.obj.down.as := hliftZ b'.as.unop _
              _ = u.as.unop ≫ (liftZ b.as.unop w ≫ z) := by rw [hliftZ]
              _ = (u.as.unop ≫ liftZ b.as.unop w) ≫ z := (Category.assoc _ _ _).symm))))
          (fun _ => thinZ b'.as _ _ _ _))
      naturality_naturality := fun _ => by ext x; exact thinZ _ _ _ _ _
      naturality_id := fun _ => by ext x; exact thinZ _ _ _ _ _
      naturality_comp := fun _ _ => by ext x; exact thinZ _ _ _ _ _ }
  have hpZInv_obj : ∀ (T' : Scheme.{u})
      (w : W.toStack.toSchPseudofunctor.obj ⟨op T'⟩),
      ((pZInv.app ⟨op T'⟩).toFunctor.obj w).down.as = liftZ T' w := by
    intro T' w
    rfl
  have thinSch : ∀ (V : Scheme.{u}) (b : Scheme.{u}ᵒᵖ)
      (x y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩) (k l : x ⟶ y), k = l := by
    intro V b x y k l
    exact Subsingleton.elim (α := x.down ⟶ y.down) k l
  have stExtSch : ∀ {F G : SchPseudofunctor.{u}}
      (α β : Pseudofunctor.StrongTrans F G)
      (hthin : ∀ (b : Scheme.{u}ᵒᵖ) (x y : G.obj ⟨b⟩) (k l : x ⟶ y), k = l)
      (hobj : ∀ (T : Scheme.{u}) (x : F.obj (.mk (op T))),
        (α.app (.mk (op T))).toFunctor.obj x = (β.app (.mk (op T))).toFunctor.obj x),
      α = β := by
    intro F G α β hthin hobj
    obtain ⟨app₁, nat₁, _, _, _⟩ := α
    obtain ⟨app₂, nat₂, _, _, _⟩ := β
    have happ : app₁ = app₂ := by
      funext ⟨⟨T⟩⟩
      exact congrArg CategoryTheory.Cat.Hom.ofFunctor
        (CategoryTheory.Functor.ext (fun x => hobj T x)
          (fun X Y f => hthin _ _ _ _ _))
    subst happ
    congr 1
    funext f
    ext x
    exact hthin _ _ _ _ _
  have hunit : ∀ (T : Scheme.{u}) (φ : T ⟶ N.left),
      liftZ T ((pZ.app ⟨op T⟩).toFunctor.obj ⟨⟨φ⟩⟩) = φ := by
    intro T φ
    apply (cancel_mono z).mp
    rw [hliftZ, hpZ_obj]
  have hcompInv : pZ.vcomp pZInv =
      Pseudofunctor.StrongTrans.id (schemeStack N.left).toSchPseudofunctor := by
    apply stExtSch _ _ thinZ
    intro T x
    obtain ⟨⟨φ⟩⟩ := x
    exact ULift.ext (Discrete.ext (hunit T φ))
  have hcompFwd : pZInv.vcomp pZ =
      Pseudofunctor.StrongTrans.id W.toStack.toSchPseudofunctor := by
    apply stExtSch _ _ hW_thin
    intro T w
    apply CategoryTheory.ObjectProperty.FullSubcategory.ext
    show ((pZ.app ⟨op T⟩).toFunctor.obj
      ((pZInv.app ⟨op T⟩).toFunctor.obj w)).obj = w.obj
    have h1 : ((pZ.app ⟨op T⟩).toFunctor.obj
        ((pZInv.app ⟨op T⟩).toFunctor.obj w)).obj = ⟨⟨liftZ T w ≫ z⟩⟩ :=
      hpZ_obj T (liftZ T w)
    rw [h1, hliftZ]
    rfl
  have hpZ_incl : pZ.vcomp (W.inclusionOver S).left = schemeStackMap z := by
    apply stExtSch _ _ (thinSch T.left)
    intro T x
    obtain ⟨⟨φ⟩⟩ := x
    rfl
  have hpZ_fiberwise : pZ.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    exact (CategoryTheory.Equivalence.mk
      ((pZ.app ⟨op T⟩).toFunctor) ((pZInv.app ⟨op T⟩).toFunctor)
      (NatIso.ofComponents (fun φ => eqToIso
        (ULift.ext (Discrete.ext (hunit T φ.down.as).symm))) (fun _ => thinZ _ _ _ _ _))
      (NatIso.ofComponents (fun w => eqToIso
        (CategoryTheory.ObjectProperty.FullSubcategory.ext
          (ULift.ext (Discrete.ext (by
            show liftZ T w ≫ z = w.obj.down.as
            exact hliftZ T w)))))
        (fun _ => hW_thin _ _ _ _ _))).isEquivalence_functor
  have hpZ_rep : ∀ (P : ∀ {U V : Scheme.{u}}, (U ⟶ V) → Prop),
      (∀ (T : Scheme.{u}), P (𝟙 T)) →
      IsRepresentableWith (HoldsViaSome @P) pZ := by
    intro P hP
    refine ⟨(schemeStack N.left).isGroupoid, W.toStack.isGroupoid, ?_⟩
    intro T t
    have thinPB : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (k l : x ⟶ y), k = l := by
      intro b x y k l
      apply Limits.CategoricalPullback.hom_ext
      · exact thinZ b _ _ k.fst l.fst
      · exact thinSch T b _ _ k.snd l.snd
    let F (b : Scheme.{u}ᵒᵖ) :
        (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun φ =>
          { fst := (pZInv.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj φ)
            snd := φ
            iso := eqToIso (CategoryTheory.ObjectProperty.FullSubcategory.ext
              (ULift.ext (Discrete.ext (hliftZ b.unop _)))) }
        map := fun {φ₁ φ₂} α => by
          have hφ : φ₁ = φ₂ := ULift.ext (Discrete.ext (Discrete.eq_of_hom α))
          subst hφ
          exact 𝟙 _
        map_id := fun _ => thinPB b _ _ _ _
        map_comp := fun _ _ => thinPB b _ _ _ _ }
    let G (b : Scheme.{u}ᵒᵖ) :
        Limits.CategoricalPullback (pZ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      { obj := fun x => x.snd
        map := fun α => α.snd
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    have hFeq : ∀ b : Scheme.{u}ᵒᵖ, (F b).IsEquivalence := fun b =>
      (CategoryTheory.Equivalence.mk (F b) (G b)
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => thinSch T b _ _ _ _))
        (NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso
          (eqToIso (ULift.ext (Discrete.ext (by
            apply (cancel_mono z).mp
            have h1 := hW_eq b _ _ x.iso.hom
            have h2 : x.fst.down.as ≫ z =
                ((t.app ⟨b⟩).toFunctor.obj x.snd).obj.down.as :=
              congrArg (fun w => w.obj.down.as) h1
            exact (hliftZ b.unop _).trans h2.symm))))
          (Iso.refl _) (hW_thin b _ _ _ _))
          (fun _ => thinPB b _ _ _ _))).isEquivalence_functor
    let RT : SpaceRep pZ t :=
      { space := yoneda.obj T
        isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj T
        equiv := F
        isEquivalence := hFeq
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun φ => Limits.CategoricalPullback.mkIso
              (eqToIso (ULift.ext (Discrete.ext (by
                apply (cancel_mono z).mp
                have ht_nat := hW_eq b' _ _
                  ((Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.app φ)
                have h1 : liftZ b'.unop ((t.app ⟨b'⟩).toFunctor.obj
                    (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj φ)) ≫ z =
                    (((t.app ⟨b'⟩).toFunctor.obj
                      (((schemeStack T).toSchPseudofunctor.map
                        u.toLoc).toFunctor.obj φ))).obj.down.as :=
                  hliftZ b'.unop _
                have h2 : (u.unop ≫ liftZ b.unop
                    ((t.app ⟨b⟩).toFunctor.obj φ)) ≫ z =
                    u.unop ≫ ((t.app ⟨b⟩).toFunctor.obj φ).obj.down.as := by
                  rw [Category.assoc, hliftZ]
                exact h1.trans ((congrArg (fun w => w.obj.down.as) ht_nat).trans h2.symm)))))
              (Iso.refl _) (hW_thin b' _ _ _ _))
            (fun _ => thinPB b' _ _ _ _) }
    let π : EtalePresentation RT.space :=
      { U := T
        a := 𝟙 (yoneda.obj T)
        isEtaleAtlas := EtaleAtlas.of_isIso (𝟙 (yoneda.obj T)) }
    refine ⟨RT, π, ?_⟩
    have hpre : yoneda.preimage (π.a ≫ RT.toBase) = 𝟙 T := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      ext b φ
      rfl
    rw [hpre]
    exact hP T
  have hpZ_et : IsRepresentableWith (HoldsViaSome @Etale) pZ :=
    hpZ_rep _ (fun _ => inferInstance)
  have hpZ_surj : IsRepresentableWith (HoldsViaSome @Surjective) pZ :=
    hpZ_rep _ (fun _ => inferInstance)
  have hrepPost : ∀ {P : BaseHomProperty.{u}} {U : Scheme.{u}}
      (q : StackInGroupoids.Hom (schemeStack U) W.toStack),
      IsRepresentableWith P q → IsRepresentableWith P (q.vcomp pZInv) := by
    intro P U q hq
    refine ⟨(schemeStack U).isGroupoid, (schemeStack N.left).isGroupoid, fun T t => ?_⟩
    obtain ⟨R, hπ⟩ := hq.2.2 T (t.vcomp pZ)
    have thinPB1 : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : Limits.CategoricalPullback
          ((q.vcomp pZInv).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (k l : x ⟶ y), k = l := by
      intro b x y k l
      apply Limits.CategoricalPullback.hom_ext
      · exact thinSch U b _ _ k.fst l.fst
      · exact thinSch T b _ _ k.snd l.snd
    have thinPB2 : ∀ (b : Scheme.{u}ᵒᵖ)
        (x y : Limits.CategoricalPullback
          (q.app ⟨b⟩).toFunctor ((t.vcomp pZ).app ⟨b⟩).toFunctor)
        (k l : x ⟶ y), k = l := by
      intro b x y k l
      apply Limits.CategoricalPullback.hom_ext
      · exact thinSch U b _ _ k.fst l.fst
      · exact thinSch T b _ _ k.snd l.snd
    let Fq (b : Scheme.{u}ᵒᵖ) :
        Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor
            ((t.vcomp pZ).app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback ((q.vcomp pZInv).app ⟨b⟩).toFunctor
            (t.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          { fst := x.fst
            snd := x.snd
            iso := eqToIso (ULift.ext (Discrete.ext (by
              apply (cancel_mono z).mp
              have h1 := hW_eq b _ _ x.iso.hom
              have h2 : ((q.app ⟨b⟩).toFunctor.obj x.fst).obj.down.as =
                  ((t.app ⟨b⟩).toFunctor.obj x.snd).down.as ≫ z :=
                congrArg (fun w => w.obj.down.as) h1
              exact (hliftZ b.unop _).trans h2))) }
        map := fun α => { fst := α.fst, snd := α.snd, w := thinZ b _ _ _ _ }
        map_id := fun _ => thinPB1 b _ _ _ _
        map_comp := fun _ _ => thinPB1 b _ _ _ _ }
    let Gq (b : Scheme.{u}ᵒᵖ) :
        Limits.CategoricalPullback ((q.vcomp pZInv).app ⟨b⟩).toFunctor
            (t.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (q.app ⟨b⟩).toFunctor
            ((t.vcomp pZ).app ⟨b⟩).toFunctor :=
      { obj := fun y =>
          { fst := y.fst
            snd := y.snd
            iso := eqToIso (CategoryTheory.ObjectProperty.FullSubcategory.ext
              (ULift.ext (Discrete.ext (by
                have h1 := Discrete.eq_of_hom y.iso.hom
                show ((q.app ⟨b⟩).toFunctor.obj y.fst).obj.down.as =
                  ((t.app ⟨b⟩).toFunctor.obj y.snd).down.as ≫ z
                rw [← hliftZ b.unop ((q.app ⟨b⟩).toFunctor.obj y.fst)]
                exact congrArg (· ≫ z) h1)))) }
        map := fun α => { fst := α.fst, snd := α.snd, w := hW_thin b _ _ _ _ }
        map_id := fun _ => thinPB2 b _ _ _ _
        map_comp := fun _ _ => thinPB2 b _ _ _ _ }
    have hFG : ∀ b : Scheme.{u}ᵒᵖ, ((Fq b).IsEquivalence) := fun b =>
      (CategoryTheory.Equivalence.mk (Fq b) (Gq b)
        (NatIso.ofComponents (fun _ =>
          Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
            (hW_thin b _ _ _ _)) (fun _ => thinPB2 b _ _ _ _))
        (NatIso.ofComponents (fun _ =>
          Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _)
            (thinZ b _ _ _ _)) (fun _ => thinPB1 b _ _ _ _))).isEquivalence_functor
    let R' : SpaceRep (q.vcomp pZInv) t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => (R.equiv b) ⋙ (Fq b)
        isEquivalence := fun b => by
          have := R.isEquivalence b
          have := hFG b
          infer_instance
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun x => Limits.CategoricalPullback.mkIso
              (eqToIso (ULift.ext (Discrete.ext
                (Discrete.eq_of_hom ((R.naturality u).hom.app x).fst))))
              (eqToIso (ULift.ext (Discrete.ext
                (Discrete.eq_of_hom ((R.naturality u).hom.app x).snd))))
              (thinZ b' _ _ _ _))
            (fun _ => thinPB1 b' _ _ _ _) }
    refine ⟨R', ?_⟩
    have hbase : R'.toBase = R.toBase := by
      ext b x
      rfl
    rw [hbase]
    exact hπ
  have hW_atlas_invariants : ∀ (U : Scheme.{u})
      (p : StackInGroupoids.Hom (schemeStack U) W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
      IsReduced U ∧ topologicalKrullDim U = topologicalKrullDim N.left := by
    intro U p hpE hpS
    exact schemeWholeSubstack_etaleAtlasInvariants U (p.vcomp pZInv)
      (hrepPost p hpE) (hrepPost p hpS)
  have hpZ_surj_pts : Function.Surjective (StackPoints.ofScheme pZ) :=
    stackPoints_ofScheme_surjective_of_isFiberwiseEquiv pZ hpZ_fiberwise
  have hW_irr : letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W.toStack
      IrreducibleSpace (dmFiniteTypeProperStacks.points W.toStack) := by
    obtain ⟨f, hfcont, hf⟩ := points_map_continuous_native pZ
    have hsurj : Function.Surjective f := by
      intro y
      obtain ⟨s, hs⟩ := hpZ_surj_pts y
      refine ⟨StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack N.left).toSchPseudofunctor) s, ?_⟩
      rw [hf]
      exact hs
    haveI : IrreducibleSpace (StackPoints (schemeStack N.left)) :=
      schemeWholeSubstack_pointsIrreducible
    have hirr : IsIrreducible (Set.univ : Set (StackPoints W.toStack)) := by
      have h := IsIrreducible.image (IrreducibleSpace.isIrreducible_univ _) f hfcont.continuousOn
      rwa [Set.image_univ, hsurj.range_eq] at h
    have hgoal : @IrreducibleSpace (StackPoints W.toStack)
        (StackPoints.instTopologicalSpace W.toStack) := by
      rw [irreducibleSpace_def]
      exact hirr
    exact hgoal
  let Dint : IntegralSubstack.IntegralClosedSubstack S :=
    { isSeparated := hS.2.1
      isFiniteType := hS.2.2
      isDeligneMumford := hS.1
      W := W
      irreducible := hW_irr
      etaleAtlas_exists := ⟨N.left, pZ, hpZ_et, hpZ_surj⟩
      etaleAtlases_reduced := fun U p hpE hpS => (hW_atlas_invariants U p hpE hpS).1
      dimension := topologicalKrullDim N.left
      dimension_eq_atlas := fun U p hpE hpS => (hW_atlas_invariants U p hpE hpS).2 }
  let e : (Dint.W.toStackOver S).toOver ≅
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).toOver :=
    { hom := Over.homMk pZInv (by
        apply strongTrans_eq_of_pt
        intro T' x
        show liftZ T' x ≫ N.hom = x.obj.down.as ≫ T.hom
        exact (congrArg (liftZ T' x ≫ ·) hzOver.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ T.hom) (hliftZ T' x))))
      inv := Over.homMk pZ (by
        apply strongTrans_eq_of_pt
        intro T' x
        obtain ⟨⟨φ⟩⟩ := x
        show (φ ≫ z) ≫ T.hom = φ ≫ N.hom
        exact (Category.assoc φ z T.hom).trans (congrArg (φ ≫ ·) hzOver))
      hom_inv_id := by
        ext
        exact hcompFwd
      inv_hom_id := by
        ext
        exact hcompInv }
  refine ⟨hS, ⟨Dint, hNdim, hm⟩, e, ?_, ?_⟩
  · show pZ.vcomp (W.inclusionOver S).left = zS.left
    rw [hzS]
    exact hpZ_incl
  · intro U q hqE hqS
    exact belowRankTranslationZeroSection_closureClause N T hpZ_surj_pts hpZ_incl η hη U q hqE hqS
end HodgeAtoms.Stack

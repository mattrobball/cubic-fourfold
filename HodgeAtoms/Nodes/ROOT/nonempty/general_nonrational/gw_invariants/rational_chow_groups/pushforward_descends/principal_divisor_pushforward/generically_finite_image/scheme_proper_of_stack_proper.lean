module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed.spaceRep_fibFactor
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Properness of a morphism between schemes can be read on the induced morphism of their
associated Deligne–Mumford stacks. -/
@[blueprint "scheme_proper_of_stack_proper"]
theorem schemeProper_of_stackProper {B S T : Scheme.{u}} [S.Over B] [T.Over B]
    (f : S ⟶ T)
    (hS : IsDeligneMumford (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))))
    (hT : IsDeligneMumford (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map (T ↘ B)))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (T ↘ B)))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (T ↘ B)))))
    (fStack : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B))))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (T ↘ B)))))
    (hf_eq : fStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))
    (hf : IsProperMorphismDMStacks hS hT fStack) :
    IsProper f := by
  let _ : ∀ {C : Type u} [Category.{u, u} C], Category.{u, u + 1} (ULift.{u + 1, u} C) :=
    fun {C} _ => CategoryTheory.uliftCategory C
  obtain ⟨_hQC, hAtlas, hDiag, hClosed⟩ := hf
  let F := (schemeStack S).toSchPseudofunctor
  let G := (schemeStack T).toSchPseudofunctor
  let fS : F ⟶ G :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)
  have hfS : fStack.left = fS := hf_eq
  -- Helpers for discrete-valued fibres.
  have subDisc : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩} (p q : x ⟶ y), p = q := by
    intro P b x y p q
    rcases p with ⟨hp⟩
    rcases q with ⟨hq⟩
    rfl
  have eqOfDiscHom : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩}, (x ⟶ y) → x = y := by
    intro P b x y p
    rcases x with ⟨⟨x⟩⟩
    rcases y with ⟨⟨y⟩⟩
    obtain rfl : x = y := Discrete.eq_of_hom p
    rfl
  -- Part 1: Separatedness of `f`, from properness of the relative diagonal `δ`.
  have hSep : IsSeparated f := by
    obtain ⟨δ, eA, eB, _, hδ⟩ := hDiag
    change IsRepresentableWith IsProperHom δ at hδ
    let W : Scheme.{u} := Limits.pullback f f
    let p₁ : (schemeStack W).toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X.toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Limits.pullback.fst f f))
    let p₂ : (schemeStack W).toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ B)))).X.toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Limits.pullback.snd f f))
    let hcomp_iso : p₁ ≫ fStack.left ≅ p₂ ≫ fStack.left :=
      Pseudofunctor.StrongTrans.isoMk
        (fun c => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x => eqToIso (by
            rcases x with ⟨⟨x⟩⟩
            have h1 : (((Pseudofunctor.StrongTrans.toOplax p₁).toOplax.app c).toFunctor ⋙
                ((Pseudofunctor.StrongTrans.toOplax fStack.left).toOplax.app c).toFunctor).obj ⟨⟨x⟩⟩ =
                (⟨⟨(x ≫ Limits.pullback.fst f f) ≫ f⟩⟩ :
                  ULift.{u + 1} (Discrete (c.as.unop ⟶ T))) := by
              change (fStack.left.app c).toFunctor.obj ⟨⟨x ≫ Limits.pullback.fst f f⟩⟩ = _
              rw [hfS]
              rfl
            have h2 : (((Pseudofunctor.StrongTrans.toOplax p₂).toOplax.app c).toFunctor ⋙
                ((Pseudofunctor.StrongTrans.toOplax fStack.left).toOplax.app c).toFunctor).obj ⟨⟨x⟩⟩ =
                (⟨⟨(x ≫ Limits.pullback.snd f f) ≫ f⟩⟩ :
                  ULift.{u + 1} (Discrete (c.as.unop ⟶ T))) := by
              change (fStack.left.app c).toFunctor.obj ⟨⟨x ≫ Limits.pullback.snd f f⟩⟩ = _
              rw [hfS]
              rfl
            exact h1.trans ((by
              rw [Category.assoc, Category.assoc, Limits.pullback.condition] :
              (⟨⟨(x ≫ Limits.pullback.fst f f) ≫ f⟩⟩ : ULift.{u + 1} (Discrete (c.as.unop ⟶ T))) =
                ⟨⟨(x ≫ Limits.pullback.snd f f) ≫ f⟩⟩).trans h2.symm)))
          (fun _ => subDisc _ _)))
        (by
          intro a b k
          ext x
          exact subDisc _ _)
    obtain ⟨t, ht₁, ht₂, _⟩ :=
      (twoFibreProduct_universal.{u, u + 1} fStack.left fStack.left
        (schemeStack W).toSchPseudofunctor).1 p₁ p₂ hcomp_iso
    obtain ⟨R, hR⟩ := hδ.2.2 W t
    have subPB : ∀ {b : Scheme.{u}ᵒᵖ}
        {p q : Limits.CategoricalPullback (fStack.left.app ⟨b⟩).toFunctor
          (fStack.left.app ⟨b⟩).toFunctor} (m n : p ⟶ q), m = n := by
      intro b p q m n
      ext
      · exact subDisc _ _
      · exact subDisc _ _
    have mkIsoPB : ∀ {b : Scheme.{u}ᵒᵖ}
        (p q : Limits.CategoricalPullback (fStack.left.app ⟨b⟩).toFunctor
          (fStack.left.app ⟨b⟩).toFunctor),
        p.fst = q.fst → p.snd = q.snd → (p ≅ q) := by
      intro b p q h1 h2
      exact Limits.CategoricalPullback.mkIso (eqToIso h1) (eqToIso h2) (subDisc _ _)
    have hδ_fst : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ S),
        ((δ.app ⟨b⟩).toFunctor.obj (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S)))).fst =
          ⟨⟨x⟩⟩ := by
      intro b x
      exact eqOfDiscHom ((eA.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩)
    have hδ_snd : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ S),
        ((δ.app ⟨b⟩).toFunctor.obj (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S)))).snd =
          ⟨⟨x⟩⟩ := by
      intro b x
      exact eqOfDiscHom ((eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨x⟩⟩)
    have ht_fst : ∀ (b : Scheme.{u}ᵒᵖ) (y : b.unop ⟶ W),
        ((t.app ⟨b⟩).toFunctor.obj (⟨⟨y⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).fst =
          ⟨⟨y ≫ Limits.pullback.fst f f⟩⟩ := by
      intro b y
      exact eqOfDiscHom ((ht₁.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨y⟩⟩)
    have ht_snd : ∀ (b : Scheme.{u}ᵒᵖ) (y : b.unop ⟶ W),
        ((t.app ⟨b⟩).toFunctor.obj (⟨⟨y⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).snd =
          ⟨⟨y ≫ Limits.pullback.snd f f⟩⟩ := by
      intro b y
      exact eqOfDiscHom ((ht₂.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨y⟩⟩)
    let equivS (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S)).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (δ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          { fst := x
            snd := ⟨⟨x.down.as ≫ Limits.pullback.diagonal f⟩⟩
            iso := mkIsoPB _ _
              (by
                rcases x with ⟨⟨x⟩⟩
                exact (hδ_fst b x).trans (by
                  rw [ht_fst b (x ≫ Limits.pullback.diagonal f), Category.assoc,
                    Limits.pullback.diagonal_fst, Category.comp_id]))
              (by
                rcases x with ⟨⟨x⟩⟩
                exact (hδ_snd b x).trans (by
                  rw [ht_snd b (x ≫ Limits.pullback.diagonal f), Category.assoc,
                    Limits.pullback.diagonal_snd, Category.comp_id])) }
        map := fun {x y} m => by
          obtain rfl := eqOfDiscHom m
          exact 𝟙 _
        map_id := fun x => rfl
        map_comp := fun {x y z} m n => by
          obtain rfl := eqOfDiscHom m
          obtain rfl := eqOfDiscHom n
          simp }
    have hequivS : ∀ b, (equivS b).IsEquivalence := fun b =>
      { faithful := ⟨fun {x y} m n _ => subDisc m n⟩
        full := ⟨fun {x y} k => by
          obtain rfl := eqOfDiscHom k.fst
          refine ⟨𝟙 _, ?_⟩
          ext
          · exact subDisc _ _
          · exact subDisc _ _⟩
        essSurj := ⟨fun p => by
          rcases p with ⟨⟨⟨x⟩⟩, ⟨⟨y⟩⟩, e⟩
          have h1 : x = y ≫ Limits.pullback.fst f f := by
            have hfst : ((δ.app ⟨b⟩).toFunctor.obj
                (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S)))).fst =
                ((t.app ⟨b⟩).toFunctor.obj
                (⟨⟨y⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).fst :=
              eqOfDiscHom e.hom.fst
            have hfst' : (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S))) =
                ⟨⟨y ≫ Limits.pullback.fst f f⟩⟩ :=
              (hδ_fst b x).symm.trans (hfst.trans (ht_fst b y))
            exact congrArg (fun z => z.down.as) hfst'
          have h2 : x = y ≫ Limits.pullback.snd f f := by
            have hsnd : ((δ.app ⟨b⟩).toFunctor.obj
                (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S)))).snd =
                ((t.app ⟨b⟩).toFunctor.obj
                (⟨⟨y⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))).snd :=
              eqOfDiscHom e.hom.snd
            have hsnd' : (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S))) =
                ⟨⟨y ≫ Limits.pullback.snd f f⟩⟩ :=
              (hδ_snd b x).symm.trans (hsnd.trans (ht_snd b y))
            exact congrArg (fun z => z.down.as) hsnd'
          have hy : (x : b.unop ⟶ S) ≫ Limits.pullback.diagonal f = (y : b.unop ⟶ W) := by
            let x' : b.unop ⟶ S := x
            let y' : b.unop ⟶ W := y
            apply Limits.pullback.hom_ext
            · exact (Category.assoc x' (Limits.pullback.diagonal f) (Limits.pullback.fst f f)).trans
                ((congrArg (x' ≫ ·) (Limits.pullback.diagonal_fst f)).trans
                  ((Category.comp_id x').trans h1))
            · exact (Category.assoc x' (Limits.pullback.diagonal f) (Limits.pullback.snd f f)).trans
                ((congrArg (x' ≫ ·) (Limits.pullback.diagonal_snd f)).trans
                  ((Category.comp_id x').trans h2))
          refine ⟨⟨⟨x⟩⟩, ⟨Limits.CategoricalPullback.mkIso (Iso.refl _)
            (eqToIso (by dsimp only [equivS]; exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ W)))) hy))
            (subPB _ _)⟩⟩⟩ }
    let R_S : SpaceRep δ t :=
      { space := yoneda.obj S
        isAlgebraicSpace := (AlgSpace.ofScheme.obj S).2
        equiv := equivS
        isEquivalence := hequivS
        naturality := fun {b b'} u => NatIso.ofComponents
          (fun x => Limits.CategoricalPullback.mkIso
            (Iso.refl _)
            (eqToIso (by
              change (⟨⟨(u.unop ≫ x.down.as) ≫ Limits.pullback.diagonal f⟩⟩ :
                ULift.{u + 1} (Discrete (b'.unop ⟶ W))) =
                ⟨⟨u.unop ≫ x.down.as ≫ Limits.pullback.diagonal f⟩⟩
              rw [Category.assoc]))
            (subPB _ _))
          (fun {x y} m => by
            ext
            · exact subDisc _ _
            · exact subDisc _ _) }
    have hRS_toBase : R_S.toBase = yoneda.map (Limits.pullback.diagonal f) := by
      ext b x
      rfl
    have hProperHom : IsProperHom (yoneda.map (Limits.pullback.diagonal f)) := by
      rw [← hRS_toBase]
      exact (representation_invariance (P := IsProperHom)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) R R_S).mp hR
    have hProperDiag : IsProper (Limits.pullback.diagonal f) :=
      (scheme_agreement (Limits.pullback.diagonal f)).2.2.2.2.2.2.2.2.mp hProperHom
    have hUCDiag : UniversallyClosed (Limits.pullback.diagonal f) :=
      (isProper_iff (Limits.pullback.diagonal f)).mp hProperDiag |>.2.1
    have hClosedMapDiag : IsClosedMap (Limits.pullback.diagonal f) :=
      (universallyClosed_iff (Limits.pullback.diagonal f)).mp hUCDiag
        (𝟙 S) (𝟙 W) (Limits.pullback.diagonal f) (IsPullback.of_id_snd)
    have hImmDiag : IsImmersion (Limits.pullback.diagonal f) := inferInstance
    have hPreDiag : IsPreimmersion (Limits.pullback.diagonal f) := hImmDiag.toIsPreimmersion
    have hSurjDiag : SurjectiveOnStalks (Limits.pullback.diagonal f) := hPreDiag.toSurjectiveOnStalks
    have hClosedImmDiag : IsClosedImmersion (Limits.pullback.diagonal f) := by
      rw [isClosedImmersion_iff]
      exact ⟨hSurjDiag, ⟨hPreDiag.isEmbedding, hClosedMapDiag.isClosed_range⟩⟩
    exact ⟨hClosedImmDiag⟩
  -- Part 2: Universal closedness of `f`, from `hClosed` and `spaceRep_fibFactor`.
  have hUC : UniversallyClosed f := by
    rw [universallyClosed_iff]
    intro X' Y' i₁ i₂ f' hpb
    let t : (schemeStack Y').toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (T ↘ B)))).toOver.left.toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₂)
    have subPB : ∀ {b : Scheme.{u}ᵒᵖ}
        {p q : Limits.CategoricalPullback (fStack.left.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
        (m n : p ⟶ q), m = n := by
      intro b p q m n
      ext
      · exact subDisc _ _
      · exact subDisc _ _
    let equivX (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X')).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback (fStack.left.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { obj := fun x =>
          { fst := ⟨⟨x.down.as ≫ i₁⟩⟩
            snd := ⟨⟨x.down.as ≫ f'⟩⟩
            iso := eqToIso (by
              have h1 : (fStack.left.app ⟨b⟩).toFunctor.obj ⟨⟨x.down.as ≫ i₁⟩⟩ =
                  (⟨⟨(x.down.as ≫ i₁) ≫ f⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T))) := by
                rw [hfS]
                rfl
              rw [h1]
              change (⟨⟨(x.down.as ≫ i₁) ≫ f⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T))) =
                ⟨⟨(x.down.as ≫ f') ≫ i₂⟩⟩
              rw [Category.assoc, Category.assoc, hpb.w]) }
        map := fun {x y} m => by
          obtain rfl := eqOfDiscHom m
          exact 𝟙 _
        map_id := fun x => rfl
        map_comp := fun {x y z} m n => by
          obtain rfl := eqOfDiscHom m
          obtain rfl := eqOfDiscHom n
          simp }
    have hequivX : ∀ b, (equivX b).IsEquivalence := fun b =>
      { faithful := ⟨fun {x y} m n _ => subDisc m n⟩
        full := ⟨fun {x y} k => by
          have h1 : x.down.as ≫ i₁ = y.down.as ≫ i₁ :=
            congrArg (fun z => z.down.as) (eqOfDiscHom k.fst)
          have h2 : x.down.as ≫ f' = y.down.as ≫ f' :=
            congrArg (fun z => z.down.as) (eqOfDiscHom k.snd)
          have hxy : x = y := by
            rcases x with ⟨⟨x⟩⟩
            rcases y with ⟨⟨y⟩⟩
            have : x = y := hpb.hom_ext h2 h1
            subst this
            rfl
          subst hxy
          exact ⟨𝟙 _, subPB _ _⟩⟩
        essSurj := ⟨fun p => by
          rcases p with ⟨⟨⟨a⟩⟩, ⟨⟨c⟩⟩, e⟩
          have h1 : (fStack.left.app ⟨b⟩).toFunctor.obj ⟨⟨a⟩⟩ =
              (⟨⟨a ≫ f⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T))) := by
            rw [hfS]
            rfl
          have heq : (⟨⟨a ≫ f⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ T))) = ⟨⟨c ≫ i₂⟩⟩ :=
            h1.symm.trans (eqOfDiscHom e.hom)
          have hcomm : c ≫ i₂ = a ≫ f :=
            (congrArg (fun z => z.down.as) heq).symm
          let x : b.unop ⟶ X' := hpb.lift c a hcomm
          refine ⟨⟨⟨x⟩⟩, ⟨Limits.CategoricalPullback.mkIso
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ S))))
              (hpb.lift_snd c a hcomm)))
            (eqToIso (congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (b.unop ⟶ Y'))))
              (hpb.lift_fst c a hcomm)))
            (subDisc _ _)⟩⟩⟩ }
    let R : SpaceRep fStack.left t :=
      { space := yoneda.obj X'
        isAlgebraicSpace := (AlgSpace.ofScheme.obj X').2
        equiv := equivX
        isEquivalence := hequivX
        naturality := fun {b b'} u => NatIso.ofComponents
          (fun x => Limits.CategoricalPullback.mkIso
            (eqToIso (by
              change (⟨⟨(u.unop ≫ x.down.as) ≫ i₁⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ S))) =
                ⟨⟨u.unop ≫ x.down.as ≫ i₁⟩⟩
              rw [Category.assoc]))
            (eqToIso (by
              change (⟨⟨(u.unop ≫ x.down.as) ≫ f'⟩⟩ : ULift.{u + 1} (Discrete (b'.unop ⟶ Y'))) =
                ⟨⟨u.unop ≫ x.down.as ≫ f'⟩⟩
              rw [Category.assoc]))
            (subDisc _ _))
          (fun {x y} m => subPB _ _) }
    have hR_toBase : R.toBase = yoneda.map f' := by
      ext b x
      rfl
    obtain ⟨ψ, eY, hfac⟩ :=
      spaceRep_fibFactor fStack.left Y' t R X' (Iso.refl _) f' (by simp [hR_toBase])
    have hcl := hClosed Y' t
    change IsClosedMap (Classical.choose (points_map_continuous
      (X := twoFibreProductStack fStack.left t) (Y := schemeStack Y')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fStack.left t)) :
        StackPoints (twoFibreProductStack fStack.left t) → StackPoints (schemeStack Y')) at hcl
    rw [hfac] at hcl
    have hcomp : (f' : X' → Y') = eY.symm ∘ (eY ∘ f' ∘ ψ.symm) ∘ ψ := by
      ext x
      simp
    change IsClosedMap (f' : X' → Y')
    rw [hcomp]
    exact eY.symm.isClosedMap.comp (hcl.comp ψ.isClosedMap)
  -- Part 3: Local finite type of `f`, from `hAtlas` at the identity test.
  have hLFT : LocallyOfFiniteType f := by
    let idG : G ⟶ G := 𝟙 (schemeStack T)
    obtain ⟨L, eA, eB, -⟩ :=
      (twoFibreProduct_universal.{u, u + 1} fS idG F).1 (𝟙 F) fS
        (Bicategory.leftUnitor fS ≪≫ (Bicategory.rightUnitor fS).symm)
    let idF : F ⟶ F := 𝟙 F
    have hfst (b : Scheme.{u}ᵒᵖ) :
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fS idG).app ⟨b⟩).toFunctor.IsEquivalence := by
      have : ((idG.app ⟨b⟩).toFunctor).IsEquivalence := inferInstanceAs (𝟭 _).IsEquivalence
      exact isEquivalence_catPullback_fst ((fS.app ⟨b⟩).toFunctor) ((idG.app ⟨b⟩).toFunctor)
    have hLeq (b : Scheme.{u}ᵒᵖ) : ((L.app ⟨b⟩).toFunctor).IsEquivalence := by
      have : ((idF.app ⟨b⟩).toFunctor).IsEquivalence := inferInstanceAs (𝟭 _).IsEquivalence
      exact isEquivalence_app_of_comp_iso L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fS idG) idF eA ⟨b⟩
    rw [hfS] at hAtlas
    have hGP : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} fS idG) :=
      fun T₀ => twoFibreProduct_isGroupoid.{u, u + 1, u, u + 1} fS idG
        (schemeStack S).isGroupoid (schemeStack T).isGroupoid T₀
    have hBoth {T₀ : Scheme.{u}}
        (t₀ : (schemeStack T₀).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} fS idG)) :
        ∃ R : SpaceRep L t₀,
          HoldsViaSome @Smooth R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
      let P := fun b : Scheme.{u}ᵒᵖ =>
        CategoryTheory.Limits.CategoricalPullback.π₂ (L.app ⟨b⟩).toFunctor (t₀.app ⟨b⟩).toFunctor
      have hP : ∀ b, (P b).IsEquivalence := fun b => by
        have := hLeq b
        exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₂ _ _
      let R : SpaceRep L t₀ :=
        { space := yoneda.obj T₀
          isAlgebraicSpace := (AlgSpace.ofScheme.obj T₀).2
          equiv := fun b => (P b).inv
          isEquivalence := fun b => (P b).asEquivalence.isEquivalence_inverse
          naturality := fun {b b'} u => NatIso.ofComponents
            (fun x => (P b').preimageIso ((P b').asEquivalence.counitIso.app _ ≪≫
              (((schemeStack T₀).toSchPseudofunctor.map u.toLoc).toFunctor.mapIso
                ((P b).asEquivalence.counitIso.app x)).symm))
            (by
              rintro ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ k
              obtain rfl : x = y := Discrete.eq_of_hom k
              obtain rfl : k = 𝟙 _ :=
                Subsingleton.elim (α := (Discrete.mk x ⟶ Discrete.mk x)) _ _
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]) }
      refine ⟨R, ?_, ?_⟩
      · have hb : R.toBase = 𝟙 (yoneda.obj T₀) := by
          ext b x
          exact hom_eq (yoneda.obj T₀) ((P b).asEquivalence.counitIso.hom.app ⟨⟨x⟩⟩)
        rw [hb]
        exact (scheme_agreement (𝟙 T₀)).1.mpr inferInstance
      · have hb : R.toBase = 𝟙 (yoneda.obj T₀) := by
          ext b x
          exact hom_eq (yoneda.obj T₀) ((P b).asEquivalence.counitIso.hom.app ⟨⟨x⟩⟩)
        rw [hb]
        exact (scheme_agreement (𝟙 T₀)).2.1.mpr inferInstance
    have hSm : IsRepresentableWith (HoldsViaSome @Smooth) L :=
      ⟨(schemeStack S).isGroupoid, hGP, fun T₀ t₀ =>
        let ⟨R, hR⟩ := hBoth t₀
        ⟨R, hR.1⟩⟩
    have hSu : IsRepresentableWith (HoldsViaSome @Surjective) L :=
      ⟨(schemeStack S).isGroupoid, hGP, fun T₀ t₀ =>
        let ⟨R, hR⟩ := hBoth t₀
        ⟨R, hR.2⟩⟩
    let A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} fS idG) :=
      { U := S, map := L, isSmooth := hSm, isSurjective := hSu }
    have happ := hAtlas T (𝟙 (schemeStack T)) A
    dsimp [A] at happ
    have hhom : homOfStrongTrans (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fS (𝟙 (schemeStack T)))) =
        homOfStrongTrans fS :=
      (homOfStrongTrans_functorial (C := Scheme.{u})).2.2 eB
    have hhomf : homOfStrongTrans fS = yoneda.map f := by
      ext c x
      rfl
    have hcomp : yoneda.preimage
        (homOfStrongTrans (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} fS (𝟙 (schemeStack T))))) = f := by
      rw [hhom, hhomf, yoneda.preimage_map]
    rw [← hcomp]
    exact happ
  rw [isProper_iff]
  exact ⟨hSep, hUC, hLFT⟩

end HodgeAtoms.Stack

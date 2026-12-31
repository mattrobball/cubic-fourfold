module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the structure morphism of an algebraic space is locally of finite type on some étale
presentation, then every smooth atlas of its associated stack is locally of finite type over the
base. -/
@[blueprint "lft_atlas_of_alg_space"]
theorem locally_finite_type_atlas_of_alg_space {S : Scheme.{u}}
    (M : Over (AlgSpace.ofScheme.obj S))
    (_hMLft : HoldsViaSome @LocallyOfFiniteType M.hom.hom)
    (A : SmoothAtlas (StackOver.ofAlgSpace M).X.toSchPseudofunctor) :
    LocallyOfFiniteType ((StackOver.ofAlgSpace M).atlasStr A) := by
  have hAlg : IsAlgebraicStack (StackOver.ofAlgSpace M).X :=
    (algebraic_space_agreement_dm M _hMLft).1.isAlgebraicStack
  have hStackLft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (StackOver.ofAlgSpace M) := by
    classical
    refine ⟨hAlg, ?_⟩
    have mkSpaceRep : ∀ {U Y : AlgSpace.{u}}
        (m : StackInGroupoids.Hom (ofAlgSpace U) (ofAlgSpace Y))
        {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor.StrongTrans
          (ofAlgSpace Y).toSchPseudofunctor)
        {P : SchemePresheaf.{u}} (hP : IsAlgebraicSpace P)
        {p₁ : P ⟶ U.obj} {p₂ : P ⟶ yoneda.obj T}
        (_ : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans t)),
        ∃ R : SpaceRep m t, ∃ e : R.space = P, R.toBase = eqToHom e ≫ p₂ := by
      intro U Y m T t P hP p₁ p₂ hp
      let φ : U.obj ⟶ Y.obj := homOfStrongTrans m
      let ψ : yoneda.obj T ⟶ Y.obj := homOfStrongTrans t
      have sub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          (M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S)))
          (a b : M ⟶ N), a = b :=
        fun _ _ _ _ a b => Subsingleton.elim a b
      let isoEq : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
          {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj (.mk (op S))},
          pt F M = pt F N → (M ≅ N) :=
        fun F S _ _ h => ⟨homOfEq F h, homOfEq F h.symm, sub F S _ _ _ _, sub F S _ _ _ _⟩
      have hb := fun b => (Types.isPullback_iff _ _ _ _).1 (hp.app b)
      have hc : ∀ (b : Scheme.{u}ᵒᵖ) (z : P.obj b),
          φ.app b (p₁.app b z) = ψ.app b (p₂.app b z) :=
        fun b z => ConcreteCategory.congr_hom (hb b).1 z
      have cpsub : ∀ {b : Scheme.{u}ᵒᵖ}
          {x y : CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
          (a b' : x ⟶ y), a = b' := fun {b} {_ _} _ _ =>
        CategoricalPullback.hom_ext (sub U.obj b.unop _ _ _ _) (sub (yoneda.obj T) b.unop _ _ _ _)
      let mk : ∀ {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, F.obj b →
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩ :=
        fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
      let E : ∀ b : Scheme.{u}ᵒᵖ,
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ⥤
            CategoricalPullback (m.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
        { obj := fun z => ⟨mk (p₁.app b (pt _ (T := b.unop) z)),
            mk (p₂.app b (pt _ (T := b.unop) z)),
            isoEq Y.obj b.unop (hc b (pt _ (T := b.unop) z))⟩
          map := fun {z z'} k =>
            { fst := homOfEq U.obj (T := b.unop) (congrArg (p₁.app b) (hom_eq _ k))
              snd := homOfEq (yoneda.obj T) (T := b.unop) (congrArg (p₂.app b) (hom_eq _ k))
              w := sub Y.obj b.unop _ _ _ _ }
          map_id := fun _ => cpsub _ _
          map_comp := fun _ _ => cpsub _ _ }
      let R : SpaceRep m t :=
        { space := P
          isAlgebraicSpace := hP
          equiv := E
          isEquivalence := fun b =>
            { faithful := ⟨fun _ => sub _ b.unop _ _ _ _⟩
              full := ⟨fun k => ⟨homOfEq _ (T := b.unop)
                ((hb b).2.1 _ _ ⟨hom_eq U.obj k.fst, hom_eq (yoneda.obj T) k.snd⟩), cpsub _ _⟩⟩
              essSurj := ⟨fun c => by
                obtain ⟨x, hx₁, hx₂⟩ := (hb b).2.2 (pt U.obj (T := b.unop) c.fst)
                  (pt (yoneda.obj T) (T := b.unop) c.snd) (hom_eq Y.obj c.iso.hom)
                exact ⟨mk x, ⟨CategoricalPullback.mkIso (isoEq U.obj b.unop hx₁)
                  (isoEq (yoneda.obj T) b.unop hx₂) (sub Y.obj b.unop _ _ _ _)⟩⟩⟩ }
          naturality := fun {b b'} u => NatIso.ofComponents
            (fun z => CategoricalPullback.mkIso
              (isoEq U.obj b'.unop (NatTrans.naturality_apply p₁ u (pt _ (T := b.unop) z)))
              (isoEq (yoneda.obj T) b'.unop
                (NatTrans.naturality_apply p₂ u (pt _ (T := b.unop) z)))
              (sub Y.obj b'.unop _ _ _ _))
            (fun _ => cpsub _ _) }
      refine ⟨R, rfl, ?_⟩
      rw [eqToHom_refl, Category.id_comp]
      ext b x
      rfl
    obtain ⟨π, hπ⟩ := _hMLft
    let atlasOfEtale (π : EtalePresentation M.left.obj) :
        SmoothAtlas (ofAlgSpace M.left).toSchPseudofunctor := by
      let p : StackInGroupoids.Hom (schemeStack π.U) (ofAlgSpace M.left) :=
        CategoryTheory.Pseudofunctor.ofPresheafMap π.a
      have hp_hom : homOfStrongTrans p = π.a := by ext b x; rfl
      have hrep : ∀ (T : Scheme.{u})
          (t : (schemeStack T).toSchPseudofunctor.StrongTrans
            (ofAlgSpace M.left).toSchPseudofunctor),
          ∃ R : SpaceRep p t, HoldsViaSome @Smooth R.toBase ∧
            HoldsViaSome @Surjective R.toBase := by
        intro T t
        let g : yoneda.obj T ⟶ M.left.obj := homOfStrongTrans t
        obtain ⟨W, w, fst, hpb⟩ := π.isEtaleAtlas.etale.1 g
        have hpb' : IsPullback fst (yoneda.map w) (homOfStrongTrans p) g := by
          simpa [hp_hom] using hpb
        obtain ⟨R, e, hR⟩ := mkSpaceRep (U := AlgSpace.ofScheme.obj π.U)
          (Y := M.left) p t (IsAlgebraicSpace.yoneda_obj W) hpb'
        let R' : SpaceRep p t := R
        have e' : R'.space = yoneda.obj W := e
        have hR' : R'.toBase = eqToHom e' ≫ yoneda.map w := hR
        let πW : EtalePresentation R'.space :=
          ⟨W, eqToHom e'.symm, EtaleAtlas.of_isIso _⟩
        have hcomp : yoneda.preimage (πW.a ≫ R'.toBase) = w := by simp [πW, hR']
        have hwEt : Etale w := π.isEtaleAtlas.etale.2 g fst w hpb
        have hwSurj : Surjective w := π.isEtaleAtlas.surjective.2 g fst w hpb
        refine ⟨R', ⟨πW, ?_⟩, ⟨πW, ?_⟩⟩
        · rw [hcomp]
          infer_instance
        · rw [hcomp]
          exact hwSurj
      exact
        { U := π.U
          map := p
          isSmooth := ⟨fun T => isGroupoid (yoneda.obj π.U) T,
            fun T => isGroupoid M.left.obj T,
            fun T t => let ⟨R, hS, _⟩ := hrep T t; ⟨R, hS⟩⟩
          isSurjective := ⟨fun T => isGroupoid (yoneda.obj π.U) T,
            fun T => isGroupoid M.left.obj T,
            fun T t => let ⟨R, _, hSu⟩ := hrep T t; ⟨R, hSu⟩⟩ }
    have hatlasStr :
        (StackOver.ofAlgSpace M).str (((atlasOfEtale π).map.app
          (.mk (op (atlasOfEtale π).U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete ((atlasOfEtale π).U ⟶ (atlasOfEtale π).U))
            from ⟨⟨𝟙 _⟩⟩)) = yoneda.preimage (π.a ≫ M.hom.hom) := by
      apply Functor.map_injective yoneda
      rw [yoneda.map_preimage]
      ext S f
      change f ≫ (π.a ≫ M.hom.hom).app (op π.U) (𝟙 π.U) =
        (π.a ≫ M.hom.hom).app S f
      have hnat := NatTrans.naturality_apply (π.a ≫ M.hom.hom) f.op (𝟙 π.U)
      have hid : (yoneda.obj π.U).map f.op (𝟙 π.U) = f := Category.comp_id f
      rw [hid] at hnat
      exact hnat.symm
    refine ⟨atlasOfEtale π, ?_⟩
    change LocallyOfFiniteType ((StackOver.ofAlgSpace M).str _)
    rw [hatlasStr]
    exact hπ
  exact (finite_type_atlas_criterion (StackOver.ofAlgSpace M) hAlg).1.2 hStackLft A

end HodgeAtoms.Stack

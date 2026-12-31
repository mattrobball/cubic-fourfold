module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBaseRestrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.composite_representation_of_representable

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Surjectivity is stable under composition of representable maps. This is
the atlas argument of compositionRepresentableSurjective with the general
representation of the composite in place of its étale specialization. -/
theorem compositionSurjectiveRepresentable {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hfS : IsRepresentableWith (HoldsViaSome @Surjective) f)
    (hgS : IsRepresentableWith (HoldsViaSome @Surjective) g) :
    IsRepresentableWith (HoldsViaSome @Surjective) (f.vcomp g) := by
  classical
  refine ⟨hfS.1, hgS.2.1, fun T t => ?_⟩
  obtain ⟨R, π, hπ⟩ := hgS.2.2 T t
  have hf : IsRepresentableWith (fun _ _ _ => True) f :=
    ⟨hfS.1, hfS.2.1, fun _ _ => ⟨(hfS.2.2 _ _).choose, trivial⟩⟩
  obtain ⟨Q⟩ := compositeRepresentation_of_representable f g hf T t R
  refine ⟨Q, ?_⟩
  let pU : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hpU_surj : Surjective pU := hπ
  have hpU_eq : yoneda.map pU = π.a ≫ R.toBase := yoneda.map_preimage _
  let x₀ : R.space.obj (Opposite.op π.U) := yonedaEquiv π.a
  let c₀ := R.objOf x₀
  obtain ⟨S, σ, hσ⟩ := hfS.2.2 π.U (pointTrans B π.U c₀.fst)
  let pV : σ.U ⟶ π.U := yoneda.preimage (σ.a ≫ S.toBase)
  have hpV_surj : Surjective pV := hσ
  have hpV_eq : yoneda.map pV = σ.a ≫ S.toBase := yoneda.map_preimage _
  have hzs : ∀ (b : Scheme.{u}ᵒᵖ) (s : b.unop ⟶ π.U),
      π.a.app b (show (yoneda.obj π.U).obj b from s) =
        R.space.map (show Opposite.op π.U ⟶ b from s.op) x₀ := fun b s => by
    have h := NatTrans.naturality_apply π.a (show Opposite.op π.U ⟶ b from s.op)
      (show (yoneda.obj π.U).obj (Opposite.op π.U) from 𝟙 π.U)
    refine Eq.trans ?_ h
    exact congrArg (π.a.app b) (Category.comp_id s).symm
  let q : Q.space ⟶ R.space :=
    { app := fun b => TypeCat.ofHom fun y =>
        R.pointOf ((compFibreToBase f g t b).obj (Q.objOf y))
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro y
        change R.pointOf ((compFibreToBase f g t b').obj (Q.objOf (Q.space.map v y))) =
          R.space.map v (R.pointOf ((compFibreToBase f g t b).obj (Q.objOf y)))
        rw [← R.pointOf_restrict]
        refine (R.pointOf_eq_iff).2 ?_
        have e₁ := (compFibreToBase f g t b').mapIso
          ((Q.naturality v).app (show ULift.{u + 1} (Discrete (Q.space.obj b)) from ⟨⟨y⟩⟩))
        have e₂ := compFibreToBaseRestrict.{u, u + 1} f g t v (Q.objOf y)
        exact ⟨e₁ ≪≫ e₂⟩ }
  have hqBase : q ≫ R.toBase = Q.toBase := by
    ext b y
    have ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf ((compFibreToBase f g t b).obj (Q.objOf y))))
      (d := (compFibreToBase f g t b).obj (Q.objOf y))).1 (R.pointOf_objOf _)
    exact hom_eq (yoneda.obj T) e.hom.snd
  let k : S.space ⟶ Q.space :=
    { app := fun b => TypeCat.ofHom fun y =>
        Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro y
        change Q.pointOf (baseChangeToComp f g t c₀ (S.objOf (S.space.map v y))) =
          Q.space.map v (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y)))
        rw [← Q.pointOf_restrict]
        refine (Q.pointOf_eq_iff).2 ?_
        obtain ⟨e₁⟩ := baseChangeToComp_iso (f := f) (g := g) (t := t) c₀
          (show S.objOf (S.space.map v y) ≅ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f _ v).obj (S.objOf y) from
            (S.naturality v).app (show ULift.{u + 1} (Discrete (S.space.obj b)) from ⟨⟨y⟩⟩))
        obtain ⟨e₂⟩ := baseChangeToComp_restrict f g t c₀ v (S.objOf y)
        exact ⟨e₁ ≪≫ e₂⟩ }
  have hpb : IsPullback k S.toBase q π.a := by
    refine IsPullback.of_forall_isPullback_app fun b => ?_
    rw [Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro y
      change R.pointOf ((compFibreToBase f g t b).obj
          (Q.objOf (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))))) =
        π.a.app b (show (yoneda.obj π.U).obj b from pt (yoneda.obj π.U) (T := b.unop) (S.objOf y).snd)
      obtain ⟨eQ⟩ := (Q.pointOf_eq_iff
        (c := Q.objOf (Q.pointOf (baseChangeToComp f g t c₀ (S.objOf y))))
        (d := baseChangeToComp f g t c₀ (S.objOf y))).1 (Q.pointOf_objOf _)
      obtain ⟨e⟩ := compFibreToBase_baseChangeToComp (f := f) (g := g) (t := t) c₀ (S.objOf y)
      rw [hzs, (R.pointOf_eq_iff).2 ⟨(compFibreToBase f g t b).mapIso eQ ≪≫ e⟩,
        R.pointOf_restrict, R.pointOf_objOf]
    · rintro y y' ⟨h₁, h₂⟩
      obtain ⟨e⟩ := (Q.pointOf_eq_iff (c := baseChangeToComp f g t c₀ (S.objOf y))
        (d := baseChangeToComp f g t c₀ (S.objOf y'))).1 h₁
      obtain ⟨e'⟩ := baseChangeToComp_reflect R hfS.2.1 c₀ h₂ e
      have := (S.pointOf_eq_iff (c := S.objOf y) (d := S.objOf y')).2 ⟨e'⟩
      exact (S.pointOf_objOf y).symm.trans (this.trans (S.pointOf_objOf y'))
    · intro ξ s hξs
      have h₀ : R.pointOf ((compFibreToBase f g t b).obj (Q.objOf ξ)) =
          R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show Opposite.op π.U ⟶ b from Quiver.Hom.op s)).obj c₀) := by
        rw [R.pointOf_restrict, R.pointOf_objOf, ← hzs b s]
        exact hξs
      obtain ⟨e⟩ := (R.pointOf_eq_iff).1 h₀
      obtain ⟨d, hd, ⟨i⟩⟩ := exists_baseChangeToComp_iso c₀ (Q.objOf ξ) s e
      obtain ⟨j⟩ := (S.pointOf_eq_iff (c := S.objOf (S.pointOf d)) (d := d)).1 (S.pointOf_objOf _)
      refine ⟨S.pointOf d, ?_, ?_⟩
      · obtain ⟨j'⟩ := baseChangeToComp_iso (f := f) (g := g) (t := t) c₀ j
        exact ((Q.pointOf_eq_iff (c := baseChangeToComp f g t c₀ (S.objOf (S.pointOf d)))
          (d := Q.objOf ξ)).2 ⟨j' ≪≫ i⟩).trans (Q.pointOf_objOf ξ)
      · exact (hom_eq (yoneda.obj π.U) (T := b.unop) j.hom.snd).trans hd
  have hAtlas : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (σ.a ≫ k) := by
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
    have hk_et : MorphismProperty.presheaf @Etale k :=
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale).of_isPullback
        hpb.flip π.isEtaleAtlas.etale
    have hk_surj : MorphismProperty.presheaf @Surjective k :=
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective).of_isPullback
        hpb.flip π.isEtaleAtlas.surjective
    exact ⟨MorphismProperty.comp_mem _ _ _ σ.isEtaleAtlas.etale hk_et,
      MorphismProperty.comp_mem _ _ _ σ.isEtaleAtlas.surjective hk_surj⟩
  refine ⟨⟨σ.U, σ.a ≫ k, hAtlas⟩, ?_⟩
  have hcomp : (σ.a ≫ k) ≫ Q.toBase = yoneda.map (pV ≫ pU) := by
    rw [Functor.map_comp, hpV_eq, hpU_eq, ← hqBase, Category.assoc, Category.assoc,
      ← Category.assoc k q R.toBase, hpb.w, Category.assoc]
  change Surjective (yoneda.preimage ((σ.a ≫ k) ≫ Q.toBase))
  rw [hcomp, Functor.preimage_map]
  infer_instance

end HodgeAtoms.Stack

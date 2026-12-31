module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.scheme_surjective_of_isAlgClosed_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

/-- Surjectivity of the projection is read off the summands: the representing algebraic space
of the fibre over the coproduct admits an étale presentation whose composite to the test
scheme is surjective, using joint surjectivity of the summands on geometric points. -/
@[blueprint "coproduct_surj_space_rep_of_summands"]
theorem coproductSurj_spaceRep_of_summands (X : StackInGroupoids.{u}) {I : Type v}
    [Small.{u} I] (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i)))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (R : SpaceRep qσ t) (Ri : ∀ i, SpaceRep (q i) t)
    (hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (x : X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        ∃ (i : I) (a : Spec (CommRingCat.of K) ⟶ U i),
          Nonempty (((q i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ U i)) from ⟨⟨a⟩⟩) ≅ x)) :
    HoldsViaSome @Surjective R.toBase := by
  classical
  obtain ⟨U0, a0, ha0⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation R.space := ⟨U0, a0, ha0⟩
  refine ⟨π, surjective_of_forall_isAlgClosed_points _ ?_⟩
  intro K _ _ τ
  haveI : IsGroupoidValued X.toSchPseudofunctor := fun S => X.isGroupoid S
  obtain ⟨i, a, ⟨ea⟩⟩ := hSurj K ((t.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T)
      (op (Spec (CommRingCat.of K)))).symm τ))
  obtain ⟨γ⟩ := hcompat i
  have hγ : ((Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ).app
        ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨a⟩⟩ ≅
      ((q i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨a⟩⟩ :=
    asIso ((γ.hom.as.app ⟨op (Spec (CommRingCat.of K))⟩).toNatTrans.app ⟨⟨a⟩⟩)
  have hγ' : ((qσ.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (∐ U))
          (op (Spec (CommRingCat.of K)))).symm (a ≫ Limits.Sigma.ι U i))) ≅
      ((q i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨a⟩⟩ := hγ
  let isoσ := hγ' ≪≫ ea
  let c : CategoricalPullback (qσ.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      (t.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor :=
    ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (∐ U))
        (op (Spec (CommRingCat.of K)))).symm (a ≫ Limits.Sigma.ι U i),
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T)
        (op (Spec (CommRingCat.of K)))).symm τ, isoσ⟩
  have hiso : R.objOf (R.pointOf c) ≅ c := by
    haveI := R.isEquivalence (op (Spec (CommRingCat.of K)))
    exact (R.equiv (op (Spec (CommRingCat.of K)))).asEquivalence.counitIso.app c
  have hτ : R.toBase.app (op (Spec (CommRingCat.of K))) (R.pointOf c) = τ := by
    calc R.toBase.app _ (R.pointOf c)
        = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) _
            (R.objOf (R.pointOf c)).snd := R.toBase_app _ _
      _ = Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) _ c.snd :=
          Pseudofunctor.ofPresheaf.eq_of_hom hiso.hom.snd
      _ = τ := Equiv.apply_symm_apply _ _
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint K π (R.pointOf c)
  refine ⟨w, ?_⟩
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda.map_preimage]
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    yoneda_map_app, TypeCat.ofHom_apply, Category.id_comp, hw, hτ]

end HodgeAtoms.Stack

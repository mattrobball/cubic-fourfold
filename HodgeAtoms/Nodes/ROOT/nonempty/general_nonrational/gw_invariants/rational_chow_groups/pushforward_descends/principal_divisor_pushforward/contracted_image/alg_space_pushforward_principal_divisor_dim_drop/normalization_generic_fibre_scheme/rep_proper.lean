module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.rep_proper_g_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.rep_proper_g_lft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.rep_proper_g_sep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.rep_proper_g_uc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The 2-fibre product of the normalized composite with the generic point of `B` has an
algebraic-space representation whose projection to `Spec K(B)` is proper. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.rep_proper"]
theorem normalizationGenericFibre_rep_proper {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom)) :
    ∃ R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t),
      IsProperHom R.toBase := by
  have hgS : IsProperStack gStack.left := by
    rw [hg_eq]
    refine ⟨fun T => isGroupoid M₁.left.obj T, fun T => isGroupoid M₂.left.obj T,
      fun T t => ?_⟩
    obtain ⟨R, e, hR⟩ := exists_spaceRep_toBase_eq (m := HodgeAtoms.Stack.ofPresheafHom g.left.hom)
      (t := t)
      (pullback_is_algebraic_space M₁.left.property M₂.left.property g.left.hom T
        (homOfStrongTrans t))
      (p₁ := Limits.pullback.fst g.left.hom (homOfStrongTrans t))
      (p₂ := Limits.pullback.snd g.left.hom (homOfStrongTrans t))
      (IsPullback.of_hasPullback _ _)
    refine ⟨R, ?_⟩
    exact (isProperHom_iff_of_iso (eqToIso e) hR.symm).mpr
      ((isProperHom_iff _).mpr
        ⟨normalizationGenericFibre_repProper_g_sep M₁ M₂ hM₁ hM₂ g gStack hg_eq hg_proper T
            (homOfStrongTrans t),
          ⟨normalizationGenericFibre_repProper_g_qc M₁ M₂ hM₁ hM₂ g gStack hg_eq hg_proper T
              (homOfStrongTrans t),
            normalizationGenericFibre_repProper_g_lft M₁ M₂ hM₁ hM₂ g gStack hg_eq hg_proper T
              (homOfStrongTrans t)⟩,
          normalizationGenericFibre_repProper_g_uc M₁ M₂ hM₁ hM₂ g gStack hg_eq hg_proper T
            (homOfStrongTrans t)⟩)
  have hνS : IsProperStack νM₁.nu.left := by
    refine ⟨νM₁.finite.1, νM₁.finite.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := νM₁.finite.2.2 T t
    obtain ⟨U, e, hU⟩ := (finite_presheaf_iff R.toBase).mp hR
    refine ⟨R, ?_⟩
    rw [← isProperHom_iff_of_iso e (rfl : e.hom ≫ R.toBase = e.hom ≫ R.toBase),
      ← yoneda.map_preimage (e.hom ≫ R.toBase)]
    exact (scheme_agreement _).2.2.2.2.2.2.2.2.mpr (by haveI := hU; infer_instance)
  have hιS : IsProperStack
      (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left := by
    apply IsRepresentableWith.of_fiberwiseEquiv _ _ IsProperHom (fun S => isProperHom_id S)
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    refine CategoryTheory.ObjectProperty.isEquivalence_ι ?_
    exact congrFun hMW₁_top ⟨op T⟩
  have hcomp : IsProperStack (Pseudofunctor.StrongTrans.vcomp
      (Pseudofunctor.StrongTrans.vcomp νM₁.nu.left
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left)
      gStack.left) :=
    isProperStack_comp _ _ (isProperStack_comp _ _ hνS hιS) hgS
  obtain ⟨R, hR⟩ := hcomp.2.2 _ _
  exact ⟨R, hR⟩

end HodgeAtoms.Stack

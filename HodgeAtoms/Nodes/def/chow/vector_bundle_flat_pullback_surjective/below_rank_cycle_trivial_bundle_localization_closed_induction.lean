module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over

import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.atlas_descent
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.Devissage
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeDimensionOne.GenericFibre

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Restrict a surjective étale atlas to a strict closed substack. The closed immersion
on the atlas admits no section, even when the underlying point sets agree. -/
@[blueprint "closed_substack_strict_etale_atlas"]
theorem ClosedSubstack.exists_strict_etale_atlas {B : Scheme.{u}} {Y : StackOver B}
    (Z : ClosedSubstack Y.X) (hZ : Z ≠ ClosedSubstack.top Y.X)
    {V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack V) Y.X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    ∃ (U : Scheme.{u}) (j : U ⟶ V)
      (b : StackInGroupoids.Hom (schemeStack U) Z.toStack),
      AlgebraicGeometry.IsClosedImmersion j ∧ (¬ ∃ s : V ⟶ U, s ≫ j = 𝟙 V) ∧
      IsRepresentableWith (HoldsViaSome @Etale) b ∧
      IsRepresentableWith (HoldsViaSome @Surjective) b := by
  letI : Z.objects.IsClosedUnderIsomorphisms := Z.isClosedUnderIsomorphisms
  letI : Z.objects.IsClosedUnderMapObj := Z.isClosedUnderMapObj
  obtain ⟨R, hR⟩ := IsClosedImmersion.exists_spaceRep (X := Z.toStack) (Y := Y.X)
    (i := Z.objects.ι) Z.isClosedImmersion V a
  let U := hR.rep.pullback (𝟙 (yoneda.obj V))
  let j := hR.rep.snd (𝟙 (yoneda.obj V))
  have pb : IsPullback (hR.rep.fst (𝟙 (yoneda.obj V))) (yoneda.map j)
      R.toBase (𝟙 (yoneda.obj V)) := hR.rep.isPullback (𝟙 (yoneda.obj V))
  let e : yoneda.obj U ≅ R.space :=
    pb.isoIsPullback R.space (yoneda.obj V) (IsPullback.id_horiz R.toBase)
  have he : e.hom ≫ R.toBase = yoneda.map j :=
    pb.isoIsPullback_hom_snd R.space (yoneda.obj V) (IsPullback.id_horiz R.toBase)
  obtain ⟨b, _, hb⟩ := IntegralSubstack.fullSubstack_pullback_atlas (Z := Y)
    Z.objects Z.isStack a j R e.symm he
  refine ⟨U, j, b, hR.property_snd (𝟙 (yoneda.obj V)), ?_,
    hb (HoldsViaSome @Etale) ha, hb (HoldsViaSome @Surjective) hsur⟩
  rintro ⟨s, hs⟩
  have hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (t : (schemeStack V).toSchPseudofunctor.obj T),
      Z.objects.prop T ((a.app T).toFunctor.obj t) := by
    rintro ⟨⟨T⟩⟩ t
    let E := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op T)
    let u : T ⟶ V := E t
    let y := e.hom.app (op T) (u ≫ s)
    have hw : (R.objOf y).snd = t := by
      apply E.injective
      change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op T) (R.objOf y).snd = u
      rw [← R.toBase_app]
      change (e.hom ≫ R.toBase).app (op T) (u ≫ s) = u
      rw [he]
      change (u ≫ s) ≫ j = u
      rw [Category.assoc, hs, Category.comp_id]
    have _ := Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
    exact ((Z.objects.prop ⟨op T⟩).prop_iff_of_iso ((R.objOf y).iso ≪≫
      eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj hw))).mp (R.objOf y).fst.property
  apply hZ
  apply le_antisymm
  · apply ClosedSubstack.le_iff.mpr
    intro T x _
    rw [ClosedSubstack.top_objects_prop]
    trivial
  · apply ClosedSubstack.le_iff.mpr
    intro T x _
    exact ClosedSubstack.map_mem_of_etaleAtlas (G := Y.X) (Y := Y.X)
      a ha hsur (𝟙 Y.X) Z hall T x

/-- Noetherian induction on separated finite-type Deligne–Mumford stacks over a field.
At a strict closed restriction the ideal sheaf on the original Noetherian atlas grows
strictly. This detects nilpotent thickenings as well as changes of support. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.closed_induction"]
theorem vectorBundleBelowRankCycleLocalizationClosedInduction
    {K : Type u} [Field K] :
    WellFounded (fun (a b : {Y : StackOver (Spec (CommRingCat.of K)) //
        IsDeligneMumford Y.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack Y}) =>
      ∃ Z₀ : ClosedSubstack b.1.X, Z₀ ≠ ClosedSubstack.top b.1.X ∧
        a.1 = Z₀.toStackOver b.1) := by
  classical
  let M := {Y : StackOver (Spec (CommRingCat.of K)) //
    IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y}
  let R : M → M → Prop := fun a b =>
    ∃ Z : ClosedSubstack b.1.X, Z ≠ ClosedSubstack.top b.1.X ∧ a.1 = Z.toStackOver b.1
  change WellFounded R
  refine ⟨fun X => ?_⟩
  obtain ⟨A, p, hA, hft, hp, hsur⟩ := exists_affine_etale_atlas X.1 X.2.1 X.2.2.2
  haveI : IsAffine A.left := hA
  haveI : LocallyOfFiniteType A.hom := hft
  haveI : QuasiCompact A.hom := inferInstance
  haveI : AlgebraicGeometry.IsNoetherian A.left :=
    Stacks.AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType_of_quasiCompact K A.hom
  letI : WellFoundedGT A.left.IdealSheafData :=
    Stacks.AlgebraicGeometry.Scheme.IdealSheafData.wellFoundedGT_of_isNoetherian A.left
  have hacc : ∀ (I : A.left.IdealSheafData) (Y : M) (V : Scheme.{u}) (i : V ⟶ A.left),
      AlgebraicGeometry.IsClosedImmersion i → i.ker = I →
      ∀ a : StackInGroupoids.Hom (schemeStack V) Y.1.X,
        IsRepresentableWith (HoldsViaSome @Etale) a →
        IsRepresentableWith (HoldsViaSome @Surjective) a → Acc R Y := by
    intro I
    induction I using WellFoundedGT.induction with
    | ind I ih =>
      intro Y V i hi hI a ha hs
      refine Acc.intro Y ?_
      rintro ⟨W, hW⟩ ⟨Z, hZ, heq⟩
      change W = Z.toStackOver Y.1 at heq
      subst W
      obtain ⟨U, j, b, hj, hstrict, hb, hbs⟩ :=
        ClosedSubstack.exists_strict_etale_atlas (Y := Y.1) Z hZ a ha hs
      have hlt : I < (j ≫ i).ker := by
        rw [← hI]
        refine lt_of_le_not_ge (Scheme.Hom.le_ker_comp j i) fun h => hstrict ?_
        let s := AlgebraicGeometry.IsClosedImmersion.lift (j ≫ i) i h
        refine ⟨s, (cancel_mono i).mp ?_⟩
        rw [Category.assoc, Category.id_comp]
        exact AlgebraicGeometry.IsClosedImmersion.lift_fac (j ≫ i) i h
      exact ih _ hlt ⟨Z.toStackOver Y.1, hW⟩ U (j ≫ i) inferInstance rfl b hb hbs
  exact hacc _ X A.left (𝟙 A.left) inferInstance rfl p.left hp hsur

end HodgeAtoms.Stack

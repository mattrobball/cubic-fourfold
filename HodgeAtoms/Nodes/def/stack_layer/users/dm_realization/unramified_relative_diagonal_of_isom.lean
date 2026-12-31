module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_closed_in_source_isom
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_relative_diagonal_iso_equiv
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.toOver
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Unramified isomorphism spaces give an unramified relative diagonal

The second conjunct of `dm_from_finite_stabilizers`: every `Isom_T(a, b) ⟶ h_T` is
formally unramified and locally of finite type after an étale presentation. This file turns
that hypothesis into `IsRepresentableWith (HoldsViaSome @Unramified)` for the relative
diagonal of the structure morphism. Finite automorphism groups are not used.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If every isomorphism space of an algebraic stack over a scheme is formally unramified and
locally of finite type over the test scheme after an étale presentation, then the relative
diagonal of the structure morphism is representable by algebraic spaces and unramified after
an étale presentation. -/
@[blueprint "unramified_relative_diagonal_of_isom"]
theorem unramifiedRelativeDiagonal_of_unramifiedIsomToBase
    {B : Scheme.{u}} (𝒳 : StackOver B)
    (hArtin : IsAlgebraicStack 𝒳.X)
    (hIsom : ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X)
        (R : SpaceRep a b),
      ∃ π : EtalePresentation R.isomSpace,
        FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
          LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase))) :
    IsRepresentableWith (fun _ _ q => HoldsViaSome @Unramified q)
      (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) (X := 𝒳.X.toSchPseudofunctor)
        (Y := (schemeStack B).toSchPseudofunctor) 𝒳.toBase :
          StackInGroupoids.Hom 𝒳.X (twoFibreProductStack 𝒳.toBase 𝒳.toBase)) := by
  classical
  rw [isRepresentableWith_iff]
  refine ⟨fun T => 𝒳.X.isGroupoid T,
    fun T => twoFibreProduct_isGroupoid.{u, u + 1} 𝒳.toBase 𝒳.toBase
      (fun T => 𝒳.X.isGroupoid T) (fun T => 𝒳.X.isGroupoid T) T,
    fun T t => ?_⟩
  have hsep : IsSeparated (Over.mk (𝟙 B)).hom := by
    show IsSeparated (𝟙 B)
    infer_instance
  have hlftB : LocallyOfFiniteType (Over.mk (𝟙 B)).hom := by
    show LocallyOfFiniteType (𝟙 B)
    infer_instance
  have hqc : QuasiCompact (Over.mk (𝟙 B)).hom := by
    show QuasiCompact (𝟙 B)
    infer_instance
  have hYsep : dmFiniteTypeProperStacks.IsSeparatedStack
      ⟨schemeStack B, schemeStackMap (𝟙 B)⟩ :=
    (@schemeStackOver_dm_ft B (Over.mk (𝟙 B)) hsep hlftB hqc).2.1
  let p : StackOver.Hom 𝒳 ⟨schemeStack B, schemeStackMap (𝟙 B)⟩ :=
    Over.homMk 𝒳.toBase (by
      simp only [StackOver.toOver, Over.mk_hom]
      apply strongTrans_eq_of_pt
      intro S x
      have hobj :
          (((𝒳.toBase ≫ schemeStackMap (𝟙 B)) :
              𝒳.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor).app
              (.mk (op S))).toFunctor.obj x =
            ((schemeStackMap (𝟙 B)).app (.mk (op S))).toFunctor.obj
              ((𝒳.toBase.app (.mk (op S))).toFunctor.obj x) := rfl
      exact (congrArg (pt (yoneda.obj B)) hobj).trans (by
        obtain ⟨⟨f⟩⟩ := (𝒳.toBase.app (.mk (op S))).toFunctor.obj x
        exact Category.comp_id f))
  obtain ⟨eA, eB, hcompat⟩ := relativeStackDiagonal_projectionIsos p
  obtain ⟨R, S, i, -, hclose, hi⟩ :=
    relativeDiagonalTest_closedIn_sourceIsom hArtin hYsep p
      (relativeStackDiagonal.{u, u + 1} p.left) eA eB hcompat T t
  obtain ⟨π, hfu, hlft⟩ := hIsom T
    (t ≫ TauCeti.Stack.twoFiberProduct.fst p.left p.left)
    (t ≫ TauCeti.Stack.twoFiberProduct.snd p.left p.left) S
  -- A closed immersion is a monomorphism locally of finite type, hence unramified, and the
  -- étale presentation of the isomorphism space pulls back along it.
  have hVia : HoldsViaSome @Unramified (i ≫ S.isomToBase) := by
    apply (holdsViaSome_iff_exists (P := @Unramified) (q := i ≫ S.isomToBase)).mpr
    let k := hclose.rep.fst π.a
    have H := (hclose.rep.isPullback π.a).flip
    have he :=
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale).of_isPullback
        H π.isEtaleAtlas.etale
    have hsurj :=
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective).of_isPullback
        H π.isEtaleAtlas.surjective
    refine ⟨⟨hclose.rep.pullback π.a, k, he, hsurj⟩, ?_⟩
    have hci : IsClosedImmersion (hclose.rep.snd π.a) := hclose.property_snd π.a
    have hpre : IsPreimmersion (hclose.rep.snd π.a) :=
      (IsClosedImmersion.iff_isPreimmersion.mp hci).1
    have hmono : Mono (hclose.rep.snd π.a) :=
      @SurjectiveOnStalks.mono_of_injective _ _ (hclose.rep.snd π.a) hpre.toSurjectiveOnStalks
        hpre.isEmbedding.injective
    have hlftI : LocallyOfFiniteType (hclose.rep.snd π.a) :=
      @instLocallyOfFiniteTypeOfIsClosedImmersion _ _ (hclose.rep.snd π.a) hci
    have hImm : Unramified (hclose.rep.snd π.a) :=
      @Unramified.of_mono _ _ (hclose.rep.snd π.a) hmono hlftI
    have hchart : Unramified (yoneda.preimage (π.a ≫ S.isomToBase)) :=
      { toLocallyOfFiniteType := hlft, toFormallyUnramified := hfu }
    have hw : k ≫ i = yoneda.map (hclose.rep.snd π.a) ≫ π.a :=
      (hclose.rep.isPullback π.a).w
    have hmorph : k ≫ i ≫ S.isomToBase =
        yoneda.map (hclose.rep.snd π.a ≫ yoneda.preimage (π.a ≫ S.isomToBase)) :=
      calc k ≫ i ≫ S.isomToBase
          = (k ≫ i) ≫ S.isomToBase := (Category.assoc k i S.isomToBase).symm
        _ = (yoneda.map (hclose.rep.snd π.a) ≫ π.a) ≫ S.isomToBase :=
            congrArg (· ≫ S.isomToBase) hw
        _ = yoneda.map (hclose.rep.snd π.a) ≫ (π.a ≫ S.isomToBase) :=
            Category.assoc (yoneda.map (hclose.rep.snd π.a)) π.a S.isomToBase
        _ = yoneda.map (hclose.rep.snd π.a) ≫
              yoneda.map (yoneda.preimage (π.a ≫ S.isomToBase)) :=
            congrArg (yoneda.map (hclose.rep.snd π.a) ≫ ·)
              (yoneda.map_preimage (π.a ≫ S.isomToBase)).symm
        _ = yoneda.map (hclose.rep.snd π.a ≫ yoneda.preimage (π.a ≫ S.isomToBase)) :=
            (Functor.map_comp yoneda (hclose.rep.snd π.a)
              (yoneda.preimage (π.a ≫ S.isomToBase))).symm
    have hcomp : yoneda.preimage (k ≫ i ≫ S.isomToBase) =
        hclose.rep.snd π.a ≫ yoneda.preimage (π.a ≫ S.isomToBase) := by
      rw [hmorph]
      exact Functor.preimage_map
        (hclose.rep.snd π.a ≫ yoneda.preimage (π.a ≫ S.isomToBase))
    refine (congrArg Unramified hcomp).mpr ?_
    exact MorphismProperty.comp_mem @Unramified (hclose.rep.snd π.a)
      (yoneda.preimage (π.a ≫ S.isomToBase)) hImm hchart
  refine ⟨R, ?_⟩
  exact Eq.mpr
    (congrArg (fun q : R.space ⟶ yoneda.obj T => HoldsViaSome @Unramified q) hi).symm hVia

end HodgeAtoms.Stack

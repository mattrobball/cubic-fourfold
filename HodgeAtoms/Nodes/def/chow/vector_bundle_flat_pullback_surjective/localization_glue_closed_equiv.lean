module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The pulled-back total space over a closed substack `Z` is fibrewise equivalent to
the scheme-theoretic inverse image of `Z` in the total space. See the node sketch. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.glue_closed_equiv"]
theorem vectorBundleBelowRankCycleLocalizationGlueClosedEquiv
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r E)
    (Z₀ : ClosedSubstack Y.X)
    (bundle_Z : AlgebraicVectorBundleTotalSpaceZeroSection (Z₀.toStackOver Y).X
      (chowLocalizationClosedDM Y Z₀ hY.1) r
      (stackFiniteLocallyFree_pullback (Z₀.inclusionOver Y).left E))
    (φZ : StackOver.Hom ⟨bundle_Z.total, bundle_Z.proj.vcomp (Z₀.toStackOver Y).toBase⟩
      ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩)
    (sqZ : TwoCartesianSquare bundle.proj (Z₀.inclusionOver Y).left)
    (hsqZapex : sqZ.apex = bundle_Z.total.toSchPseudofunctor)
    (hsqZfst : HEq sqZ.fst φZ.left)
    (hsqZsnd : HEq sqZ.snd bundle_Z.proj) :
    ∃ e : StackOver.Hom ⟨bundle_Z.total, bundle_Z.proj.vcomp (Z₀.toStackOver Y).toBase⟩
        ((Z₀.inverseImage bundle.proj).toStackOver ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩),
      e.left.IsFiberwiseEquiv := by
  classical
  let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
  let VZ : StackOver (Spec (CommRingCat.of K)) :=
    ⟨bundle_Z.total, bundle_Z.proj.vcomp (Z₀.toStackOver Y).toBase⟩
  let f : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom V.X Y.X := bundle.proj
  let p' : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom VZ.X (Z₀.toStackOver Y).X := bundle_Z.proj
  let ecomm : @Iso (VZ.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (φZ.left ≫ f) (p' ≫ (Z₀.inclusionOver Y).left) :=
    (TwoCartesianSquareAt.mk sqZ hsqZapex hsqZfst hsqZsnd).comm
  haveI : ((Z₀.inverseImage f).objects).IsClosedUnderMapObj :=
    (Z₀.inverseImage f).isClosedUnderMapObj
  have hland : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : VZ.X.toSchPseudofunctor.obj T),
      (Z₀.inverseImage f).objects.prop T ((φZ.left.app T).toFunctor.obj w) := by
    intro T w
    haveI : (Z₀.objects.prop T).IsClosedUnderIsomorphisms :=
      Z₀.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    have hiso : (f.app T).toFunctor.obj ((φZ.left.app T).toFunctor.obj w) ≅
        ((p'.app T).toFunctor.obj w).obj :=
      (CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ecomm T)).app w
    exact (Z₀.mem_inverseImage_iff f T _).mpr
      ((Z₀.objects.prop T).prop_of_iso hiso.symm ((p'.app T).toFunctor.obj w).property)
  have hcompStrong : Pseudofunctor.StrongTrans.vcomp ((Z₀.inverseImage f).lift φZ.left hland)
      ((Z₀.inverseImage f).objects.ι) = φZ.left :=
    (Z₀.inverseImage f).lift_comp_inclusion φZ.left hland
  refine ⟨CategoryTheory.Over.homMk ((Z₀.inverseImage f).lift φZ.left hland) (by
    show (Z₀.inverseImage f).lift φZ.left hland ≫
        ((Z₀.inverseImage f).inclusionOver V).left ≫ V.toBase = VZ.toBase
    have step1 : (Z₀.inverseImage f).lift φZ.left hland ≫
          ((Z₀.inverseImage f).inclusionOver V).left ≫ V.toBase =
        ((Z₀.inverseImage f).lift φZ.left hland ≫
          ((Z₀.inverseImage f).inclusionOver V).left) ≫ V.toBase :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have step2 : ((Z₀.inverseImage f).lift φZ.left hland ≫
          ((Z₀.inverseImage f).inclusionOver V).left) ≫ V.toBase =
        φZ.left ≫ V.toBase :=
      congrArg (fun x : VZ.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor => x ≫ V.toBase) hcompStrong
    exact step1.trans (step2.trans (CategoryTheory.Over.w φZ))), ?_⟩
  rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  set b : LocallyDiscrete Scheme.{u}ᵒᵖ := LocallyDiscrete.mk (Opposite.op T) with hbdef
  haveI : (Z₀.objects.prop b).IsClosedUnderIsomorphisms :=
    Z₀.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms b
  let Φ' := ((twoFibreProductLift.{u, u + 1, u, u + 1} f (Z₀.inclusionOver Y).left φZ.left
    p' ecomm).app b).toFunctor
  haveI hΦ' : Φ'.IsEquivalence :=
    twoCartesianSquareAt_lift_app_isEquivalence sqZ φZ.left p' hsqZapex hsqZfst hsqZsnd b
  let Ψ : ((Z₀.inverseImage f).objects.prop b).FullSubcategory ⥤
      ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (Z₀.inclusionOver Y).left).obj b) :=
    { obj := fun v => ⟨v.obj,
        ⟨(f.app b).toFunctor.obj v.obj, (Z₀.mem_inverseImage_iff f b v.obj).mp v.property⟩,
        Iso.refl _⟩
      map := fun {v v'} α => ⟨α.hom,
        CategoryTheory.ObjectProperty.homMk ((f.app b).toFunctor.map α.hom), by
        show (f.app b).toFunctor.map α.hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.app b).toFunctor.map α.hom
        simp⟩
      map_id := fun v => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · rfl
        · apply (Z₀.objects.prop b).fullyFaithfulι.map_injective
          show (f.app b).toFunctor.map (𝟙 v.obj) = 𝟙 ((f.app b).toFunctor.obj v.obj)
          exact CategoryTheory.Functor.map_id _ _
      map_comp := fun {v v' v''} α β => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · rfl
        · apply (Z₀.objects.prop b).fullyFaithfulι.map_injective
          show (f.app b).toFunctor.map (α.hom ≫ β.hom) =
            (f.app b).toFunctor.map α.hom ≫ (f.app b).toFunctor.map β.hom
          exact CategoryTheory.Functor.map_comp _ _ _ }
  let Ξ : ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (Z₀.inclusionOver Y).left).obj b) ⥤
      ((Z₀.inverseImage f).objects.prop b).FullSubcategory :=
    { obj := fun pr => ⟨pr.fst, (Z₀.mem_inverseImage_iff f b pr.fst).mpr
        ((Z₀.objects.prop b).prop_of_iso pr.iso.symm pr.snd.property)⟩
      map := fun {pr pr'} φ => CategoryTheory.ObjectProperty.homMk φ.fst
      map_id := fun pr => by
        apply CategoryTheory.ObjectProperty.hom_ext
        rfl
      map_comp := fun {pr pr' pr''} φ ψ => by
        apply CategoryTheory.ObjectProperty.hom_ext
        rfl }
  let Ψequiv : ((Z₀.inverseImage f).objects.prop b).FullSubcategory ≌
      ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (Z₀.inclusionOver Y).left).obj b) :=
    { functor := Ψ
      inverse := Ξ
      unitIso := NatIso.ofComponents (fun v => Iso.refl _) (by
        intro v v' α
        apply ((Z₀.inverseImage f).objects.prop b).fullyFaithfulι.map_injective
        simp [Ψ, Ξ])
      counitIso := NatIso.ofComponents (fun pr =>
        CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _)
          ((Z₀.objects.prop b).fullyFaithfulι.preimageIso pr.iso) (by
          obtain ⟨pfst, psnd, piso⟩ := pr
          show (f.app b).toFunctor.map (𝟙 pfst) ≫ piso.hom = 𝟙 _ ≫ piso.hom
          simp)) (by
        intro pr pr' φ
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · show φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst
          simp
        · apply (Z₀.objects.prop b).fullyFaithfulι.map_injective
          show (f.app b).toFunctor.map φ.fst ≫ pr'.iso.hom =
            pr.iso.hom ≫ φ.snd.hom
          exact φ.w)
      functor_unitIso_comp := fun v => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · show 𝟙 v.obj ≫ 𝟙 v.obj = 𝟙 v.obj
          simp
        · apply (Z₀.objects.prop b).fullyFaithfulι.map_injective
          show (f.app b).toFunctor.map (𝟙 v.obj) ≫ 𝟙 _ = 𝟙 _
          simp }
  let E := Φ'.asEquivalence.trans Ψequiv.symm
  have hℓ : ((Z₀.inverseImage f).objects.prop b).lift (φZ.left.app b).toFunctor (hland b) =
      E.functor := by
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun {x y} φ => ?_)
    · congr 1 <;>
        try exact (twoFibreProductLift_app_obj_fst f (Z₀.inclusionOver Y).left φZ.left p' ecomm
          b x).symm
    · apply ((Z₀.inverseImage f).objects.prop b).fullyFaithfulι.map_injective
      show (φZ.left.app b).toFunctor.map φ =
        𝟙 _ ≫ (φZ.left.app b).toFunctor.map φ ≫ 𝟙 _
      simp
  show (((Z₀.inverseImage f).objects.prop b).lift (φZ.left.app b).toFunctor
    (hland b)).IsEquivalence
  rw [hℓ]
  infer_instance

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The pulled-back total space over the open complement of a closed substack `Z` is
fibrewise equivalent to the open complement of the scheme-theoretic inverse image of
`Z` in the total space. See the node sketch. -/
@[blueprint "vector_bundle_below_rank_cycle_trivial_bundle.localization.glue_open_equiv"]
theorem vectorBundleBelowRankCycleLocalizationGlueOpenEquiv
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (r : ℕ) (E : StackFiniteLocallyFreeModule Y.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 r E)
    (Z₀ : ClosedSubstack Y.X)
    (bundle_U : AlgebraicVectorBundleTotalSpaceZeroSection ((Z₀.openComplement Y).1).X
      (chowLocalizationOpenGood Y Z₀ hY).1 r
      (stackFiniteLocallyFree_pullback (Z₀.openComplement Y).2.left E))
    (φU : StackOver.Hom ⟨bundle_U.total, bundle_U.proj.vcomp ((Z₀.openComplement Y).1).toBase⟩
      ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩)
    (sqU : TwoCartesianSquare bundle.proj (Z₀.openComplement Y).2.left)
    (hsqUapex : sqU.apex = bundle_U.total.toSchPseudofunctor)
    (hsqUfst : HEq sqU.fst φU.left)
    (hsqUsnd : HEq sqU.snd bundle_U.proj) :
    ∃ e : StackOver.Hom ⟨bundle_U.total, bundle_U.proj.vcomp ((Z₀.openComplement Y).1).toBase⟩
        ((Z₀.inverseImage bundle.proj).openComplement
          ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩).1,
      e.left.IsFiberwiseEquiv := by
  classical
  let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
  let VU : StackOver (Spec (CommRingCat.of K)) :=
    ⟨bundle_U.total, bundle_U.proj.vcomp ((Z₀.openComplement Y).1).toBase⟩
  let f : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom V.X Y.X := bundle.proj
  let p' : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom VU.X ((Z₀.openComplement Y).1).X :=
    bundle_U.proj
  let ecomm : @Iso (VU.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (φU.left ≫ f) (p' ≫ (Z₀.openComplement Y).2.left) :=
    (TwoCartesianSquareAt.mk sqU hsqUapex hsqUfst hsqUsnd).comm
  have keyP : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : V.X.toSchPseudofunctor.obj S),
      (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop S y →
      (ClosedSubstack.openComplementObjects Y.X Z₀).prop S ((f.app S).toFunctor.obj y) := by
    intro S y hy K' _ a hfW
    haveI : (Z₀.objects.prop ⟨Opposite.op (Spec (CommRingCat.of K'))⟩).IsClosedUnderIsomorphisms :=
      Z₀.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    apply hy K' a
    rw [Z₀.mem_inverseImage_iff]
    exact (Z₀.objects.prop _).prop_of_iso
      (Pseudofunctor.StrongTrans.naturalityObjIso f a.op.toLoc y).symm hfW
  have keyQ : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : V.X.toSchPseudofunctor.obj S)
      (u : (Z₀.openComplement Y).1.X.toSchPseudofunctor.obj S),
      ((f.app S).toFunctor.obj y ≅ u.obj) →
      (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop S y := by
    intro S y u hiso K' _ a hmem
    haveI : (Z₀.objects.prop ⟨Opposite.op (Spec (CommRingCat.of K'))⟩).IsClosedUnderIsomorphisms :=
      Z₀.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    apply u.property K' a
    rw [Z₀.mem_inverseImage_iff] at hmem
    exact (Z₀.objects.prop _).prop_of_iso
      ((Pseudofunctor.StrongTrans.naturalityObjIso f a.op.toLoc y) ≪≫
        (Y.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.mapIso hiso) hmem
  have hland : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : VU.X.toSchPseudofunctor.obj T),
      (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop T
        ((φU.left.app T).toFunctor.obj w) := by
    intro T w
    have hiso : (f.app T).toFunctor.obj ((φU.left.app T).toFunctor.obj w) ≅
        ((p'.app T).toFunctor.obj w).obj :=
      (CategoryTheory.Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ecomm T)).app w
    exact keyQ T ((φU.left.app T).toFunctor.obj w) ((p'.app T).toFunctor.obj w) hiso
  have hQstack : (ClosedSubstack.openComplementObjects V.X
      (Z₀.inverseImage f)).fullsubcategory.IsStack Scheme.fppfTopology :=
    ClosedSubstack.openComplement_isStack V.X (Z₀.inverseImage f)
  have hcompGen : ∀ (P : V.X.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj]
      (hStack : P.fullsubcategory.IsStack Scheme.fppfTopology)
      (φ : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom VU.X V.X)
      (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : VU.X.toSchPseudofunctor.obj T),
        P.prop T ((φ.app T).toFunctor.obj w)),
      Pseudofunctor.StrongTrans.vcomp
        (IntegralSubstack.fullSubstackLift P hStack φ h) P.ι = φ := by
    intro P _ hStack φ h
    cases φ with | mk app nat nn ni nc =>
    simp only [IntegralSubstack.fullSubstackLift, Pseudofunctor.StrongTrans.vcomp,
      Pseudofunctor.StrongTrans.mkOfOplax, Oplax.StrongTrans.vcomp,
      Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b g
    apply Iso.ext
    ext x
    simp
    change (nat g).hom.toNatTrans.app x ≫ 𝟙 _ = (nat g).hom.toNatTrans.app x
    exact CategoryTheory.Category.comp_id _
  have hcompStrong : Pseudofunctor.StrongTrans.vcomp
      (IntegralSubstack.fullSubstackLift
        (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)) hQstack φU.left hland)
      (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).ι = φU.left :=
    hcompGen _ hQstack φU.left hland
  refine ⟨CategoryTheory.Over.homMk
    (IntegralSubstack.fullSubstackLift
      (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)) hQstack φU.left hland) (by
    show IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)) hQstack φU.left hland ≫
        ((Z₀.inverseImage f).openComplement V).2.left ≫ V.toBase = VU.toBase
    have step1 : IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)) hQstack φU.left hland ≫
          ((Z₀.inverseImage f).openComplement V).2.left ≫ V.toBase =
        (IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)) hQstack φU.left hland ≫
          ((Z₀.inverseImage f).openComplement V).2.left) ≫ V.toBase :=
      (CategoryTheory.Category.assoc _ _ _).symm
    have step2 : (IntegralSubstack.fullSubstackLift
          (ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)) hQstack φU.left hland ≫
          ((Z₀.inverseImage f).openComplement V).2.left) ≫ V.toBase =
        φU.left ≫ V.toBase :=
      congrArg (fun x : VU.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor => x ≫ V.toBase)
        hcompStrong
    exact step1.trans (step2.trans (CategoryTheory.Over.w φU))), ?_⟩
  rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  set b : LocallyDiscrete Scheme.{u}ᵒᵖ := LocallyDiscrete.mk (Opposite.op T) with hbdef
  let Φ' := ((twoFibreProductLift.{u, u + 1, u, u + 1} f (Z₀.openComplement Y).2.left φU.left
    p' ecomm).app b).toFunctor
  haveI hΦ' : Φ'.IsEquivalence :=
    twoCartesianSquareAt_lift_app_isEquivalence sqU φU.left p' hsqUapex hsqUfst hsqUsnd b
  let Ψ : (((ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop b).FullSubcategory) ⥤
      ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (Z₀.openComplement Y).2.left).obj b) :=
    { obj := fun v => ⟨v.obj,
        ⟨(f.app b).toFunctor.obj v.obj, keyP b v.obj v.property⟩, Iso.refl _⟩
      map := fun {v v'} α => ⟨α.hom,
        CategoryTheory.ObjectProperty.homMk ((f.app b).toFunctor.map α.hom), by
        show (f.app b).toFunctor.map α.hom ≫ 𝟙 _ = 𝟙 _ ≫ (f.app b).toFunctor.map α.hom
        simp⟩
      map_id := fun v => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · rfl
        · apply ((ClosedSubstack.openComplementObjects Y.X Z₀).prop b).fullyFaithfulι.map_injective
          show (f.app b).toFunctor.map (𝟙 v.obj) = 𝟙 ((f.app b).toFunctor.obj v.obj)
          exact CategoryTheory.Functor.map_id _ _
      map_comp := fun {v v' v''} α β => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · rfl
        · apply ((ClosedSubstack.openComplementObjects Y.X Z₀).prop b).fullyFaithfulι.map_injective
          show (f.app b).toFunctor.map (α.hom ≫ β.hom) =
            (f.app b).toFunctor.map α.hom ≫ (f.app b).toFunctor.map β.hom
          exact CategoryTheory.Functor.map_comp _ _ _ }
  let Ξ : ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (Z₀.openComplement Y).2.left).obj b) ⥤
      (((ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop b).FullSubcategory) :=
    { obj := fun pr => ⟨pr.fst, keyQ b pr.fst pr.snd pr.iso⟩
      map := fun {pr pr'} φ => CategoryTheory.ObjectProperty.homMk φ.fst
      map_id := fun pr => by
        apply CategoryTheory.ObjectProperty.hom_ext
        exact CategoryTheory.Limits.CategoricalPullback.id_fst pr
      map_comp := fun {pr pr' pr''} φ ψ => by
        apply CategoryTheory.ObjectProperty.hom_ext
        exact CategoryTheory.Limits.CategoricalPullback.comp_fst φ ψ }
  let Ψequiv : (((ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop b).FullSubcategory) ≌
      ↑((TauCeti.Stack.twoFiberProduct.{u + 1, u} f (Z₀.openComplement Y).2.left).obj b) :=
    { functor := Ψ
      inverse := Ξ
      unitIso := NatIso.ofComponents (fun v => Iso.refl _) (by
        intro v v' α
        apply ((ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop
          b).fullyFaithfulι.map_injective
        simp [Ψ, Ξ])
      counitIso := NatIso.ofComponents (fun pr =>
        CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _)
          (((ClosedSubstack.openComplementObjects Y.X Z₀).prop b).fullyFaithfulι.preimageIso
            pr.iso) (by
          obtain ⟨pfst, psnd, piso⟩ := pr
          show (f.app b).toFunctor.map (𝟙 pfst) ≫ piso.hom = 𝟙 _ ≫ piso.hom
          simp)) (by
        intro pr pr' φ
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · show φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst
          simp
        · apply ((ClosedSubstack.openComplementObjects Y.X Z₀).prop
            b).fullyFaithfulι.map_injective
          show (f.app b).toFunctor.map φ.fst ≫ pr'.iso.hom =
            pr.iso.hom ≫ φ.snd.hom
          exact φ.w)
      functor_unitIso_comp := fun v => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · show 𝟙 v.obj ≫ 𝟙 v.obj = 𝟙 v.obj
          simp
        · apply ((ClosedSubstack.openComplementObjects Y.X Z₀).prop
            b).fullyFaithfulι.map_injective
          show (f.app b).toFunctor.map (𝟙 v.obj) ≫ 𝟙 _ = 𝟙 _
          simp }
  let E := Φ'.asEquivalence.trans Ψequiv.symm
  have hℓ : (((ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop b).lift
      (φU.left.app b).toFunctor (hland b)) = E.functor := by
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun {x y} φ => ?_)
    · congr 1 <;>
        try exact (twoFibreProductLift_app_obj_fst f (Z₀.openComplement Y).2.left φU.left p'
          ecomm b x).symm
    · apply (((ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop
        b).fullyFaithfulι).map_injective
      show (φU.left.app b).toFunctor.map φ =
        𝟙 _ ≫ (φU.left.app b).toFunctor.map φ ≫ 𝟙 _
      simp
  show ((((ClosedSubstack.openComplementObjects V.X (Z₀.inverseImage f)).prop b).lift
    (φU.left.app b).toFunctor (hland b))).IsEquivalence
  rw [hℓ]
  infer_instance

end HodgeAtoms.Stack

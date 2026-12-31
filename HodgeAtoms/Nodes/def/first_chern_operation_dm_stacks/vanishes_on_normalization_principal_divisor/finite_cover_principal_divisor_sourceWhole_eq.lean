module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.normFieldPullback_proj
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.openImmersion_presheaf_cancel
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.normalization_stack_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.equiv_integral_substacks_and_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.equiv_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_single_eq_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u

/-- For a normalization datum `ν` of `W` with source `S` and whole substack `V`, and any
other normalization datum `a` of `V` in `S`, pushing the principal divisor on `a`'s source
of the function transported from `W` to `V` by `ν.fieldIso` forward to `S` gives the
principal divisor of the original function on `S`: both normalizations are birational over
`V` with the same function field, so the pushed principal divisor does not depend on the
chosen normalization. -/
@[blueprint "finite_cover_principal_divisor_sourceWhole_eq"]
theorem finiteCover_principalDivisor_sourceWhole_eq {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (m : ℤ)
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (f : (substackFunctionField Y W)ˣ)
    (a : IntegralSubstack.normalizationDatum ν.source ν.sourceWhole) :
    cyclePushforward
        ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
          a.sourceWhole.isFiniteType⟩
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩
        (show a.source.toOver ⟶ ν.source.toOver from
          a.nu ≫ ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W)
        (normalization_pushforward_proper ν.source ν.sourceWhole a) m
        (IntegralSubstack.principalDivisor K ν.source m ν.sourceWhole
          ((IntegralSubstack.source_dimension_eq Y W ν).trans hW) a
          (Units.map ν.fieldIso.toMonoidHom f)) =
      IntegralSubstack.principalDivisor K Y m W hW ν f := by
  classical
  -- Step 0: negative-degree case (both cycle groups have empty basis).
  by_cases hm : 0 ≤ m
  swap
  · apply Finsupp.ext
    intro i
    exact (hm i.property.2).elim
  -- Abbreviations for the whole normal stack `S = ν.source` and `V = ν.sourceWhole`.
  let S := ν.source
  let V := ν.sourceWhole
  have hVtop : V.W.objects.prop = ⊤ := ν.source_is_whole
  have hVdim : V.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥ :=
    (IntegralSubstack.source_dimension_eq Y W ν).trans hW
  let g : (substackFunctionField S V)ˣ := Units.map ν.fieldIso.toMonoidHom f
  let pA : StackOver.Hom a.source S :=
    show a.source.toOver ⟶ S.toOver from a.nu ≫ ClosedSubstack.inclusionOver S V.W
  let hA : IsDeligneMumford a.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack a.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack a.source :=
    ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
  let hS : IsDeligneMumford S.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S :=
    ⟨V.isDeligneMumford, V.isSeparated, V.isFiniteType⟩
  let hpA : IsProperMorphismDMStacks hA hS pA :=
    normalization_pushforward_proper S V a
  -- Step 1: Build the self-normalization datum `νself` of `(S, V)` with source `S`.
  let : (V.W.objects).IsClosedUnderMapObj := V.W.isClosedUnderMapObj
  have hInc : ∀ b : Scheme.{u}ᵒᵖ,
      (((ClosedSubstack.inclusionOver S V.W).left.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    have hff := (V.W.objects.prop ⟨b⟩).fullyFaithfulι
    exact { faithful := hff.faithful
            full := hff.full
            essSurj := ⟨fun y => ⟨⟨y, by rw [hVtop]; trivial⟩, ⟨Iso.refl y⟩⟩⟩ }
  let idV : StackInGroupoids.Hom S.X V.W.toStack :=
    V.W.lift (𝟙 S.X.toSchPseudofunctor) (fun _ _ => by rw [hVtop]; trivial)
  have hidV : ∀ b : Scheme.{u}ᵒᵖ, ((idV.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    have hInc' : ((V.W.objects.ι.app ⟨b⟩).toFunctor).IsEquivalence := hInc b
    let e : (idV.app ⟨b⟩).toFunctor ⋙ (V.W.objects.ι.app ⟨b⟩).toFunctor ≅ 𝟭 _ :=
      NatIso.ofComponents (fun x => Iso.refl x)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (idV.app ⟨b⟩).toFunctor
      (V.W.objects.ι.app ⟨b⟩).toFunctor hInc' (Functor.isEquivalence_of_iso e.symm)
  have hidVFib : idV.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff idV).mpr (fun T => hidV (Opposite.op T))
  have hidV_eq : idV.vcomp (ClosedSubstack.inclusionOver S V.W).left =
      Pseudofunctor.StrongTrans.id S.X.toSchPseudofunctor :=
    V.W.lift_comp_inclusion (𝟙 S.X.toSchPseudofunctor) (fun _ _ => by rw [hVtop]; trivial)
  have hobj : ∀ (T : Scheme.{u})
      (x : S.X.toSchPseudofunctor.obj (LocallyDiscrete.mk (op T))),
      ((ClosedSubstack.inclusionOver S V.W).left.app (LocallyDiscrete.mk (op T))).toFunctor.obj
        ((idV.app (LocallyDiscrete.mk (op T))).toFunctor.obj x) = x := by
    intro T x
    exact congrArg (fun F => F.obj x)
      (congrArg (fun η => (η.app (LocallyDiscrete.mk (op T))).toFunctor) hidV_eq)
  let nuSelf : StackOver.Hom S (V.W.toStackOver S) :=
    StackOver.Hom.mk' idV (fun T x => by
      show pt (yoneda.obj (Spec (CommRingCat.of K)))
        ((S.toBase.app (LocallyDiscrete.mk (op T))).toFunctor.obj
          (((ClosedSubstack.inclusionOver S V.W).left.app
            (LocallyDiscrete.mk (op T))).toFunctor.obj
            ((idV.app (LocallyDiscrete.mk (op T))).toFunctor.obj x))) = S.str x
      exact congrArg
        (fun z => pt (yoneda.obj (Spec (CommRingCat.of K)))
          ((S.toBase.app (LocallyDiscrete.mk (op T))).toFunctor.obj z))
        (hobj T x))
  have hnuSelf_left : nuSelf.left = idV := rfl
  have hFinite : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @IsFinite q) nuSelf.left := by
    rw [hnuSelf_left]
    refine IsRepresentableWith.of_fiberwiseEquiv idV hidVFib _ (fun S₀ => ?_)
    refine (IntegralSubstack.finite_presheaf_iff (𝟙 (yoneda.obj S₀))).mpr ⟨S₀, Iso.refl _, ?_⟩
    simpa using (inferInstanceAs (IsFinite (𝟙 S₀)))
  have hrep : IsRepresentableWith (fun _ _ _ => True) nuSelf.left :=
    ⟨hFinite.1, hFinite.2.1, fun T t =>
      let ⟨R, _⟩ := hFinite.2.2 T t
      ⟨R, trivial⟩⟩
  obtain ⟨Ua, pa, hPaEt, hPaSurj⟩ := V.etaleAtlas_exists
  have hbirational :
      ∃ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        ∃ (U₀ : Scheme.{u}) (ι : U₀ ⟶ U),
          IsOpenImmersion ι ∧ DenseRange ι ∧
          ∃ R : SpaceRep nuSelf.left
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p),
            IsIso R.toBase := by
    refine ⟨Ua, pa, hPaEt, hPaSurj, Ua, 𝟙 Ua, inferInstance,
      Function.Surjective.denseRange (fun x => ⟨x, rfl⟩), ?_⟩
    obtain ⟨R, hSpace, hEq⟩ :=
      (fiberwiseEquiv_spaceRep_and_flatZero (fun T => S.X.isGroupoid T)
        (fun T => V.W.toStack.isGroupoid T) nuSelf.left (by rw [hnuSelf_left]; exact hidV)).1 Ua
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 Ua))).vcomp pa)
    refine ⟨R, ?_⟩
    have : IsIso (eqToHom hSpace.symm) := inferInstance
    have hcomp : eqToHom hSpace.symm ≫ R.toBase = 𝟙 (yoneda.obj Ua) := hEq
    have : IsIso (eqToHom hSpace.symm ≫ R.toBase) := by rw [hcomp]; infer_instance
    exact IsIso.of_isIso_comp_left (eqToHom hSpace.symm) R.toBase
  obtain ⟨bO, bMap, hbImm, hbDense, hbProj, fieldIsoSelf, hFieldSelf⟩ :=
    normalization_from_coarse_affine_birational S V S V hVtop nuSelf hrep hbirational
  have hdense :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points bO.X) :=
        dmFiniteTypeProperStacks.pointsTopology bO.X
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V.W.toStack
      DenseRange (Classical.choose (points_map_continuous (Y := V.W.toStack) bMap.left)) := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points bO.X) :=
      dmFiniteTypeProperStacks.pointsTopology bO.X
    let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    obtain ⟨fPt, _, hf_scheme, hf_dense⟩ := hbDense
    have hfeq : fPt = Classical.choose (points_map_continuous (Y := V.W.toStack) bMap.left) :=
      points_map_unique (Y := V.W.toStack) bMap.left hf_scheme
        (Classical.choose_spec (points_map_continuous (Y := V.W.toStack) bMap.left)).2
    rwa [← hfeq]
  have hbProjFib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack nuSelf.left bMap.left) (Y := bO.X)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuSelf.left bMap.left) :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (fun T => hbProj (Opposite.op T))
  let νself : normalizationDatum S V :=
    { source := S
      sourceWhole := V
      source_is_whole := hVtop
      nu := nuSelf
      normal := ν.normal
      finite := hFinite
      birationalOpen := bO
      birationalOpenMap := bMap
      birationalOpenImmersion := hbImm
      birationalDense := hdense
      birationalProjectionEquivalence := hbProjFib
      fieldIso := fieldIsoSelf
      fieldIso_pullback := hFieldSelf }
  -- Step 2: Prove `νself.fieldIso x = x` for all `x : κ(V)` (and extract a field point of `S`).
  let inclV : StackInGroupoids.Hom V.W.toStack S.X := (ClosedSubstack.inclusionOver S V.W).left
  have hInclIdV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (inclV.vcomp nuSelf.left) (Pseudofunctor.StrongTrans.id V.W.toStack.toSchPseudofunctor)) := by
    refine ⟨{
      app := fun T =>
        ({ app := fun x => ⟨𝟙 x.obj⟩
           naturality := fun {x y} k => by
             apply InducedCategory.hom_ext
             erw [Category.comp_id, Category.id_comp]; rfl } :
          ((inclV.vcomp nuSelf.left).app T).toFunctor ⟶
            ((Pseudofunctor.StrongTrans.id V.W.toStack.toSchPseudofunctor).app T).toFunctor).toCatHom₂
      naturality := fun {c d} u => by
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext x
        apply (V.W.objects.prop d).fullyFaithfulι.map_injective
        have h' : ∀ {ψ₁ ψ₂ : StackInGroupoids.Hom S.X S.X} (_ : ψ₁ = ψ₂),
            HEq ((ψ₁.naturality u).hom.toNatTrans.app x.obj)
              ((ψ₂.naturality u).hom.toNatTrans.app x.obj) := by
          rintro ψ₁ _ rfl; rfl
        have hcompNat : ((idV.vcomp inclV).naturality u).hom.toNatTrans.app x.obj =
            ((Pseudofunctor.StrongTrans.id S.X.toSchPseudofunctor).naturality u).hom.toNatTrans.app x.obj :=
          eq_of_heq (h' hidV_eq)
        have hL : ((idV.vcomp inclV).naturality u).hom.toNatTrans.app x.obj =
            (V.W.objects.prop d).ι.map ((idV.naturality u).hom.toNatTrans.app x.obj) ≫
              (inclV.naturality u).hom.toNatTrans.app ((idV.app c).toFunctor.obj x.obj) :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app idV inclV u x.obj
        have hinc : (inclV.naturality u).hom.toNatTrans.app ((idV.app c).toFunctor.obj x.obj) =
            𝟙 _ := rfl
        rw [hL, hinc] at hcompNat
        have hcompNat' : (V.W.objects.prop d).ι.map ((idV.naturality u).hom.toNatTrans.app x.obj) =
            ((Pseudofunctor.StrongTrans.id S.X.toSchPseudofunctor).naturality u).hom.toNatTrans.app x.obj :=
          (Category.comp_id _).symm.trans hcompNat
        have hNat : ((inclV.vcomp nuSelf.left).naturality u).hom.toNatTrans.app x =
            (idV.app d).toFunctor.map ((inclV.naturality u).hom.toNatTrans.app x) ≫
              (idV.naturality u).hom.toNatTrans.app x.obj :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app inclV idV u x
        have hNat' : ((inclV.vcomp nuSelf.left).naturality u).hom.toNatTrans.app x =
            (idV.naturality u).hom.toNatTrans.app x.obj :=
          hNat.trans ((congrArg (· ≫ _) ((idV.app d).toFunctor.map_id _)).trans (Category.id_comp _))
        change 𝟙 _ ≫ ((Pseudofunctor.StrongTrans.id S.X.toSchPseudofunctor).naturality u).hom.toNatTrans.app x.obj =
          (V.W.objects.prop d).ι.map (((inclV.vcomp nuSelf.left).naturality u).hom.toNatTrans.app x) ≫
            (S.X.toSchPseudofunctor.map u).toFunctor.map (𝟙 x.obj)
        rw [hNat']
        exact (Category.id_comp _).trans
          (hcompNat'.symm.trans
            ((Category.comp_id _).symm.trans
              (congrArg (_ ≫ ·) ((S.X.toSchPseudofunctor.map u).toFunctor.map_id x.obj).symm))) }⟩
  have hfpSelf := νself.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hfpSelf
  obtain ⟨_, _, _, _, U0, T0, a0, i0, g0, hT0, hi0Dom, hg0Dom, tProd0, _, _, tOpen0, tS0,
    _, _, hm0_open, hm0_S, hm0_W, hm0_AS, hfield0⟩ := hfpSelf
  have hSelfFieldId : ∀ x : substackFunctionField S V, νself.fieldIso x = x := by
    let AV := selectedCoarseDenseAffineOpen S V
    let : AlgebraicGeometry.IsIntegral AV.2.2.1 := (selectedCoarseDenseAffineOpen_properties S V).2.2
    let : AlgebraicGeometry.IsIntegral T0 := hT0
    let : IsDominant i0 := hi0Dom
    let : IsDominant g0 := hg0Dom
    have hProj0 := normFieldPullback_proj S V νself a0 g0 tProd0 tOpen0 tS0 hm0_open hm0_S hm0_W
    have hModGI : Nonempty (Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g0 ≫ AV.2.2.2.1))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i0 ≫ AV.2.2.2.1))) := by
      have hA1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((tS0.vcomp inclV).vcomp (nuSelf.left.vcomp AV.2.1.left))
          (tS0.vcomp ((inclV.vcomp nuSelf.left).vcomp AV.2.1.left))) :=
        nonempty_modification_trans
          ⟨(Pseudofunctor.StrongTrans.associator tS0 inclV (nuSelf.left.vcomp AV.2.1.left)).hom.as⟩
          ⟨(Pseudofunctor.StrongTrans.whiskerLeft tS0
            (Pseudofunctor.StrongTrans.associator inclV nuSelf.left AV.2.1.left).inv).as⟩
      have hA2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (tS0.vcomp ((inclV.vcomp nuSelf.left).vcomp AV.2.1.left))
          (tS0.vcomp ((Pseudofunctor.StrongTrans.id V.W.toStack.toSchPseudofunctor).vcomp AV.2.1.left))) :=
        hInclIdV.map fun Γ =>
          (Pseudofunctor.StrongTrans.whiskerLeft tS0
            (Pseudofunctor.StrongTrans.whiskerRight (⟨Γ⟩ : Pseudofunctor.StrongTrans.Hom _ _) AV.2.1.left)).as
      have hA3 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (tS0.vcomp ((Pseudofunctor.StrongTrans.id V.W.toStack.toSchPseudofunctor).vcomp AV.2.1.left))
          (tS0.vcomp AV.2.1.left)) :=
        ⟨(Pseudofunctor.StrongTrans.whiskerLeft tS0
          (Pseudofunctor.StrongTrans.leftUnitor AV.2.1.left).hom).as⟩
      exact nonempty_modification_trans (nonempty_modification_symm_stack hProj0)
        (nonempty_modification_trans hA1
          (nonempty_modification_trans hA2
            (nonempty_modification_trans hA3 hm0_AS)))
    have hEqST := strongTrans_eq_of_modification_ofAlgSpace hModGI
    have hgi : g0 = i0 := by
      apply openImmersion_presheaf_cancel AV.2.2.2.2.2.2.2.2.2.1
      ext b h
      exact congrArg (fun η => pt AV.1.left.obj ((η.app ⟨b⟩).toFunctor.obj ⟨⟨h⟩⟩)) hEqST
    have hff_congr : ∀ {U' V' : Scheme.{u}} [AlgebraicGeometry.IsIntegral U']
        [AlgebraicGeometry.IsIntegral V'] {f₁ f₂ : U' ⟶ V'} [IsDominant f₁] [IsDominant f₂],
        f₁ = f₂ → ∀ y : V'.functionField,
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁) y =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₂) y := by
      rintro U' V' _ _ f₁ _ _ _ rfl y; rfl
    intro x
    have hx := hfield0 x
    rw [hff_congr hgi x] at hx
    exact RingHom.injective (AlgebraicGeometry.Scheme.Hom.functionFieldMap i0).hom hx
  -- Step 3: Compare `principalDivisor` for `νself` (on `g`) and `ν` (on `f`).
  have hDivSelfEq :
      IntegralSubstack.principalDivisor K S m V hVdim νself g =
        IntegralSubstack.principalDivisor K Y m W hW ν f := by
    apply Finsupp.ext
    intro i
    rw [coeff_principalDivisor K S m V hVdim νself g i,
      coeff_principalDivisor K Y m W hW ν f i]
    congr 1
    have hD : i.1.dimension = if 0 ≤ m then (m.toNat : WithBot ℕ∞) else ⊥ := by
      simpa [i.2.2] using i.2.1
    -- Show the intrinsic valuations agree via `ν.fieldIso` on a common étale chart of `i.1`.
    have hvalEq : ∀ x : substackFunctionField Y W,
        (intrinsicValuation_existsUnique K S V m hVdim νself i.1 hD).choose (ν.fieldIso x) =
          (intrinsicValuation_existsUnique K Y W m hW ν i.1 hD).choose x := by
      obtain ⟨_, U, p, hEt, hSurj, Z, j, hClosed, e, hCompat, z, hGeneric, _⟩ :=
        intrinsicValuation_chart_exists K Y W m hW ν i.1 hD
      have hv_ν := (intrinsicValuation_existsUnique K Y W m hW ν i.1 hD).choose_spec.1
        U p hEt hSurj Z j hClosed e hCompat z hGeneric
      have hv_self := (intrinsicValuation_existsUnique K S V m hVdim νself i.1 hD).choose_spec.1
        U p hEt hSurj Z j hClosed e hCompat z hGeneric
      have hcrp : chartRationalPullback S V νself U p hEt hSurj (j z) =
          chartRationalPullback Y W ν U p hEt hSurj (j z) := by
        obtain ⟨pW₁, e₁, he₁, hp₁, hc₁, hρ₁⟩ :=
          chartRationalPullback_genericMap_spec S V νself U p hEt hSurj (j z)
        obtain ⟨pW₂, e₂, he₂, hp₂, hc₂, hρ₂⟩ :=
          chartRationalPullback_genericMap_spec Y W ν U p hEt hSurj (j z)
        have h1 := chartRationalPullback_representedValue S V νself U p hEt hSurj (j z)
          (chartRationalPullback S V νself U p hEt hSurj (j z)) pW₁ e₁ he₁ hp₁ hc₁ hρ₁
        have h2 := chartRationalPullback_representedValue Y W ν U p hEt hSurj (j z)
          (chartRationalPullback Y W ν U p hEt hSurj (j z)) pW₂ e₂ he₂ hp₂ hc₂ hρ₂
        exact (chartRationalPullback_existsUnique Y W ν U p hEt hSurj (j z)).unique h1 h2
      intro x
      rw [hv_self, hv_ν]
      simp only [MonoidWithZeroHom.comp_apply]
      congr 1
      change chartRationalPullback S V νself U p hEt hSurj (j z) (νself.fieldIso (ν.fieldIso x)) =
        chartRationalPullback Y W ν U p hEt hSurj (j z) (ν.fieldIso x)
      rw [hSelfFieldId (ν.fieldIso x), hcrp]
    -- Apply `divisorialOrder_eq_of_valuation_pow` with `n = 0, e = 1, ψ = id`.
    have hVdim0 : V.dimension =
        if 0 ≤ m + ((0 : ℕ) : ℤ) + 1 then ((m + ((0 : ℕ) : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥ := by
      simpa using hVdim
    have hD0 : i.1.dimension =
        if 0 ≤ m + ((0 : ℕ) : ℤ) then ((m + ((0 : ℕ) : ℤ)).toNat : WithBot ℕ∞) else ⊥ := by
      simpa using hD
    have hval_cast : ∀ (k' : ℤ) (_ : k' = m)
        (hV' : V.dimension = if 0 ≤ k' + 1 then ((k' + 1).toNat : WithBot ℕ∞) else ⊥)
        (hD' : i.1.dimension = if 0 ≤ k' then (k'.toNat : WithBot ℕ∞) else ⊥),
        (intrinsicValuation_existsUnique K S V k' hV' νself i.1 hD').choose =
          (intrinsicValuation_existsUnique K S V m hVdim νself i.1 hD).choose := by
      rintro _ rfl _ _; rfl
    have hord_cast : ∀ (k' : ℤ) (_ : k' = m)
        (hV' : V.dimension = if 0 ≤ k' + 1 then ((k' + 1).toNat : WithBot ℕ∞) else ⊥)
        (hD' : i.1.dimension = if 0 ≤ k' then (k'.toNat : WithBot ℕ∞) else ⊥)
        (u : (substackFunctionField S V)ˣ),
        divisorialOrder K S V k' hV' νself i.1 hD' (Additive.ofMul u) =
          divisorialOrder K S V m hVdim νself i.1 hD (Additive.ofMul u) := by
      rintro _ rfl _ _ _; rfl
    have hsymmId : ∀ y : substackFunctionField S V, νself.fieldIso.symm y = y := by
      intro y
      have h := hSelfFieldId (νself.fieldIso.symm y)
      rw [RingEquiv.apply_symm_apply] at h
      exact h.symm
    have hcompHom :
        ((νself.fieldIso.symm.toRingHom.comp (RingHom.id _)).comp ν.fieldIso.toRingHom).toMonoidHom =
          ν.fieldIso.toMonoidHom := by
      ext x
      exact hsymmId (ν.fieldIso x)
    have hpow := divisorialOrder_eq_of_valuation_pow K (k := m) (n := 0) (e := 1)
      W hW ν V hVdim0 νself (RingHom.id _) i.1 hD0 i.1 hD (fun x => by
        rw [hval_cast (m + ((0 : ℕ) : ℤ)) (by simp) hVdim0 hD0, pow_one]
        change (intrinsicValuation_existsUnique K S V m hVdim νself i.1 hD).choose
          (νself.fieldIso.symm (ν.fieldIso x)) = _
        rw [hsymmId (ν.fieldIso x)]
        exact hvalEq x) f
    rw [hcompHom, hord_cast (m + ((0 : ℕ) : ℤ)) (by simp) hVdim0 hD0 g] at hpow
    simpa using hpow
  -- Step 4: Compare `a` and `νself` via `normalization_stack_equiv` and push forward.
  rw [← hDivSelfEq]
  obtain ⟨Φ, Ψ, hΦΨ, hΨΦ, hΦν, hΨν⟩ := normalization_stack_equiv S V a νself
  -- Helper: every modification into a stack in groupoids is an iso in `SchPseudofunctor`.
  have hModToIso : ∀ {F : SchPseudofunctor.{u}} {G : StackInGroupoids.{u}}
      {η₁ η₂ : F.StrongTrans G.toSchPseudofunctor},
      Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂) →
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory η₁ η₂) := by
    intro F G η₁ η₂ ⟨Γ⟩
    have : ∀ c, IsGroupoid (G.toSchPseudofunctor.obj c) := fun c => G.isGroupoid c.as.unop
    exact ⟨asIso (⟨Γ⟩ : @Quiver.Hom _ Pseudofunctor.StrongTrans.homCategory.toQuiver η₁ η₂)⟩
  -- `Φ` and `Ψ` are fibrewise equivalences.
  have hΦΨIso : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (Φ.left.vcomp Ψ.left) (Pseudofunctor.StrongTrans.id _)) := hModToIso hΦΨ
  have hΦFib : Φ.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ.left).mpr fun T => by
      have : IsGroupoid (a.source.X.toSchPseudofunctor.obj ⟨op T⟩) := a.source.X.isGroupoid T
      have : IsGroupoid (S.X.toSchPseudofunctor.obj ⟨op T⟩) := S.X.isGroupoid T
      let h1 : (Φ.left.app ⟨op T⟩).toFunctor ⋙ (Ψ.left.app ⟨op T⟩).toFunctor ≅ 𝟭 _ :=
        NatIso.ofComponents
          (fun x => @asIso _ _ _ _ ((hΦΨ.some.app ⟨op T⟩).toNatTrans.app x) (IsGroupoid.all_isIso _))
          (fun k => (hΦΨ.some.app ⟨op T⟩).toNatTrans.naturality k)
      let h2 : (Ψ.left.app ⟨op T⟩).toFunctor ⋙ (Φ.left.app ⟨op T⟩).toFunctor ≅ 𝟭 _ :=
        NatIso.ofComponents
          (fun y => @asIso _ _ _ _ ((hΨΦ.some.app ⟨op T⟩).toNatTrans.app y) (IsGroupoid.all_isIso _))
          (fun k => (hΨΦ.some.app ⟨op T⟩).toNatTrans.naturality k)
      exact Functor.IsEquivalence.mk' (Ψ.left.app ⟨op T⟩).toFunctor h1.symm h2
  have hΨFib : Ψ.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff Ψ.left).mpr fun T => by
      have : IsGroupoid (a.source.X.toSchPseudofunctor.obj ⟨op T⟩) := a.source.X.isGroupoid T
      have : IsGroupoid (S.X.toSchPseudofunctor.obj ⟨op T⟩) := S.X.isGroupoid T
      let h1 : (Φ.left.app ⟨op T⟩).toFunctor ⋙ (Ψ.left.app ⟨op T⟩).toFunctor ≅ 𝟭 _ :=
        NatIso.ofComponents
          (fun x => @asIso _ _ _ _ ((hΦΨ.some.app ⟨op T⟩).toNatTrans.app x) (IsGroupoid.all_isIso _))
          (fun k => (hΦΨ.some.app ⟨op T⟩).toNatTrans.naturality k)
      let h2 : (Ψ.left.app ⟨op T⟩).toFunctor ⋙ (Φ.left.app ⟨op T⟩).toFunctor ≅ 𝟭 _ :=
        NatIso.ofComponents
          (fun y => @asIso _ _ _ _ ((hΨΦ.some.app ⟨op T⟩).toNatTrans.app y) (IsGroupoid.all_isIso _))
          (fun k => (hΨΦ.some.app ⟨op T⟩).toNatTrans.naturality k)
      exact Functor.IsEquivalence.mk' (Φ.left.app ⟨op T⟩).toFunctor h2.symm h1
  have hΨProper : IsProperMorphismDMStacks hS hA Ψ :=
    (equiv_isProper_flat_pureDimensionZero hS hA Ψ hΨFib).1
  -- `Φ.left ≅ pA.left`, so `pA.left` is a fibrewise equivalence and `pA.left ≫ Ψ.left ≅ 𝟙`.
  have hΦpA : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory Φ.left pA.left) := by
    have hMod : Nonempty (Pseudofunctor.StrongTrans.Modification Φ.left pA.left) := by
      have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          Φ.left (Φ.left.vcomp (Pseudofunctor.StrongTrans.id S.X.toSchPseudofunctor))) :=
        ⟨(Pseudofunctor.StrongTrans.rightUnitor Φ.left).inv.as⟩
      have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (Φ.left.vcomp (Pseudofunctor.StrongTrans.id S.X.toSchPseudofunctor))
          (Φ.left.vcomp (nuSelf.left.vcomp inclV))) :=
        nonempty_modification_of_eq (congrArg (Φ.left.vcomp ·) hidV_eq.symm)
      have h3 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (Φ.left.vcomp (nuSelf.left.vcomp inclV))
          ((Φ.left.vcomp nuSelf.left).vcomp inclV)) :=
        ⟨(Pseudofunctor.StrongTrans.associator Φ.left nuSelf.left inclV).inv.as⟩
      have h4 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((Φ.left.vcomp nuSelf.left).vcomp inclV)
          (a.nu.left.vcomp inclV)) :=
        hΦν.map fun Γ =>
          (Pseudofunctor.StrongTrans.whiskerRight (⟨Γ⟩ : Pseudofunctor.StrongTrans.Hom _ _) inclV).as
      exact nonempty_modification_trans h1
        (nonempty_modification_trans h2 (nonempty_modification_trans h3 h4))
    exact hModToIso hMod
  have hpAFib : pA.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff pA.left).mpr fun T => by
      have : ((Φ.left.app ⟨op T⟩).toFunctor).IsEquivalence :=
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ.left).mp hΦFib T
      have : IsGroupoid (S.X.toSchPseudofunctor.obj ⟨op T⟩) := S.X.isGroupoid T
      let hnat : (Φ.left.app ⟨op T⟩).toFunctor ≅ (pA.left.app ⟨op T⟩).toFunctor :=
        NatIso.ofComponents
          (fun x => @asIso _ _ _ _ ((hΦpA.some.hom.as.app ⟨op T⟩).toNatTrans.app x) (IsGroupoid.all_isIso _))
          (fun k => (hΦpA.some.hom.as.app ⟨op T⟩).toNatTrans.naturality k)
      exact Functor.isEquivalence_of_iso hnat
  have hpAΨIso : Nonempty (((show a.source.X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
      pA.left) ≫ (show S.X.toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor from
      Ψ.left)) ≅ 𝟙 a.source.X.toSchPseudofunctor) := by
    let : Category (Pseudofunctor.StrongTrans a.source.X.toSchPseudofunctor
        a.source.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    exact ⟨(CategoryTheory.Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        hΦpA.some.symm Ψ.left) ≪≫ hΦΨIso.some⟩
  -- Build a field point `r` of `S` from `T0` to invoke `equiv_integral_substacks_and_fiber_degree`.
  let : AlgebraicGeometry.IsIntegral T0 := hT0
  let t0 : T0 := Classical.arbitrary T0
  let F0 : Type u := T0.residueField t0
  let r0 : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F0))) S.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (T0.fromSpecResidueField t0))).vcomp
      (tS0.vcomp inclV)
  obtain ⟨e, heSpec, _⟩ :=
    equiv_integral_substacks_and_fiber_degree S m hm V a νself Φ Ψ hΦΨ hΨΦ hΦν hΨν r0
  -- Coefficients match under `e` by `equiv_principal_divisor`.
  have hcoeff : ∀ D : {D : IntegralClosedSubstack a.source //
      D.dimension = ((Int.toNat m : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ m},
      IntegralSubstack.principalDivisor K S m V hVdim a g D =
        IntegralSubstack.principalDivisor K S m V hVdim νself g (e D) :=
    fun D => equiv_principal_divisor S m hm V hVdim a νself g Φ Ψ hΦΨ hΨΦ hΦν hΨν D (e D) (heSpec D)
  -- Pushforward along `pA` sends `[D]` to `[e D]` by `cyclePushforward_single_eq_single_of_isEquivalence`.
  have hpush_single : ∀ D : {D : IntegralClosedSubstack a.source //
      D.dimension = ((Int.toNat m : ℕ∞) : WithBot ℕ∞) ∧ 0 ≤ m},
      cyclePushforward hA hS pA hpA m (Finsupp.single D (1 : ℚ)) =
        Finsupp.single (e D) (1 : ℚ) := by
    intro D
    have hMemΦD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : D.1.W.toStack.toSchPseudofunctor.obj T),
        (e D).1.W.objects.prop T (((Pseudofunctor.StrongTrans.vcomp
          (D.1.W.inclusionOver a.source).left Φ.left).app T).toFunctor.obj x) := by
      intro T x
      refine (heSpec D T ((Φ.left.app T).toFunctor.obj x.obj)).mpr ?_
      have : IsGroupoid (a.source.X.toSchPseudofunctor.obj T) := a.source.X.isGroupoid T.as.unop
      let iso := @asIso _ _ _ _ ((hΦΨ.some.app T).toNatTrans.app x.obj) (IsGroupoid.all_isIso _)
      exact @ObjectProperty.prop_of_iso _ _ (D.1.W.objects.prop T)
        (D.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T) _ _ iso.symm x.property
    have hMemΨD : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (y : (e D).1.W.toStack.toSchPseudofunctor.obj T),
        D.1.W.objects.prop T (((Pseudofunctor.StrongTrans.vcomp
          ((e D).1.W.inclusionOver S).left Ψ.left).app T).toFunctor.obj y) :=
      fun T y => (heSpec D T y.obj).mp y.property
    let rD : StackOver.Hom (D.1.W.toStackOver a.source) ((e D).1.W.toStackOver S) :=
      D.1.W.liftOver (e D).1.W Φ hMemΦD
    let sD : StackOver.Hom ((e D).1.W.toStackOver S) (D.1.W.toStackOver a.source) :=
      (e D).1.W.liftOver D.1.W Ψ hMemΨD
    have hrDsD : Nonempty (Pseudofunctor.StrongTrans.Modification
        (rD.left.vcomp sD.left) (Pseudofunctor.StrongTrans.id _)) :=
      ⟨restrictClosedSubstackModId Φ.left Ψ.left hΦΨ.some D.1.W (e D).1.W hMemΦD hMemΨD⟩
    have hsDrD : Nonempty (Pseudofunctor.StrongTrans.Modification
        (sD.left.vcomp rD.left) (Pseudofunctor.StrongTrans.id _)) :=
      ⟨restrictClosedSubstackModId Ψ.left Φ.left hΨΦ.some (e D).1.W D.1.W hMemΨD hMemΦD⟩
    have hrDFib : rD.left.IsFiberwiseEquiv :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff rD.left).mpr fun T => by
        have : IsGroupoid (D.1.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) :=
          D.1.W.toStack.isGroupoid T
        have : IsGroupoid ((e D).1.W.toStack.toSchPseudofunctor.obj ⟨op T⟩) :=
          (e D).1.W.toStack.isGroupoid T
        let h1 : (rD.left.app ⟨op T⟩).toFunctor ⋙ (sD.left.app ⟨op T⟩).toFunctor ≅ 𝟭 _ :=
          NatIso.ofComponents
            (fun x => @asIso _ _ _ _ ((hrDsD.some.app ⟨op T⟩).toNatTrans.app x) (IsGroupoid.all_isIso _))
            (fun k => (hrDsD.some.app ⟨op T⟩).toNatTrans.naturality k)
        let h2 : (sD.left.app ⟨op T⟩).toFunctor ⋙ (rD.left.app ⟨op T⟩).toFunctor ≅ 𝟭 _ :=
          NatIso.ofComponents
            (fun y => @asIso _ _ _ _ ((hsDrD.some.app ⟨op T⟩).toNatTrans.app y) (IsGroupoid.all_isIso _))
            (fun k => (hsDrD.some.app ⟨op T⟩).toNatTrans.naturality k)
        exact Functor.IsEquivalence.mk' (sD.left.app ⟨op T⟩).toFunctor h1.symm h2
    have hrDProper : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties a.source D.1)
        (closedSubstack_inherits_stack_properties S (e D).1) rD :=
      (equiv_isProper_flat_pureDimensionZero
        (closedSubstack_inherits_stack_properties a.source D.1)
        (closedSubstack_inherits_stack_properties S (e D).1) rD hrDFib).1
    have hrDiso : Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
          (e D).1.W.toStack.toSchPseudofunctor from rD.left) ≫
          (show (e D).1.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
            ((e D).1.W.inclusionOver S).left)) ≅
        ((show D.1.W.toStack.toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor from
            (D.1.W.inclusionOver a.source).left) ≫
          (show a.source.X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from pA.left))) := by
      let : Category (Pseudofunctor.StrongTrans D.1.W.toStack.toSchPseudofunctor
          S.X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
      have hlift : (show D.1.W.toStack.toSchPseudofunctor ⟶
            (e D).1.W.toStack.toSchPseudofunctor from rD.left) ≫
            (show (e D).1.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
              ((e D).1.W.inclusionOver S).left) =
          (show D.1.W.toStack.toSchPseudofunctor ⟶ a.source.X.toSchPseudofunctor from
            (D.1.W.inclusionOver a.source).left) ≫
            (show a.source.X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from Φ.left) :=
        (e D).1.W.lift_comp_inclusion _ hMemΦD
      exact ⟨eqToIso hlift ≪≫
        CategoryTheory.Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (D.1.W.inclusionOver a.source).left hΦpA.some⟩
    have hrDdense : @Dense (dmFiniteTypeProperStacks.points (e D).1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology (e D).1.W.toStack)
        {y | ∃ b : StackFieldPoint D.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points (e D).1.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField, (rD.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} := by
      let : TopologicalSpace (dmFiniteTypeProperStacks.points (e D).1.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology (e D).1.W.toStack
      rw [dense_iff_closure_eq]
      apply Set.eq_univ_of_forall
      intro q
      apply subset_closure
      induction q using Quot.ind with
      | mk b =>
        refine ⟨⟨b.S, b.isSpecOfField, (sD.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩, ?_⟩
        have : IsGroupoid ((e D).1.W.toStack.toSchPseudofunctor.obj ⟨op b.S⟩) :=
          (e D).1.W.toStack.isGroupoid b.S
        let hiso : (rD.left.app ⟨op b.S⟩).toFunctor.obj
            ((sD.left.app ⟨op b.S⟩).toFunctor.obj b.x) ≅ b.x :=
          @asIso _ _ _ _ ((hsDrD.some.app ⟨op b.S⟩).toNatTrans.app b.x) (IsGroupoid.all_isIso _)
        refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        exact ((e D).1.W.toStack.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso
          hiso.symm
    exact cyclePushforward_single_eq_single_of_isEquivalence hS hA Ψ hΨFib hΨProper
      pA hpAFib hpAΨIso hpA m D.1 D.2.1 hm (e D).1 (e D).2.1 rD hrDProper hrDiso hrDdense
  -- Assemble the pushforward on the finite sum of basis cycles.
  let c := IntegralSubstack.principalDivisor K S m V hVdim a g
  have hpush_sum : cyclePushforward hA hS pA hpA m c =
      ∑ D ∈ c.support, c D • Finsupp.single (e D) (1 : ℚ) := by
    conv_lhs => rw [← c.sum_single]
    change cyclePushforward hA hS pA hpA m (∑ D ∈ c.support, Finsupp.single D (c D)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hsmul : Finsupp.single D (c D) = c D • Finsupp.single D (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, hpush_single D]
  apply Finsupp.ext
  intro D₂
  rw [hpush_sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hmem : e.symm D₂ ∈ c.support
  · rw [Finset.sum_eq_single (e.symm D₂)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      have h0 := hcoeff (e.symm D₂)
      simpa using h0
    · intro D _ hne
      rw [ite_eq_right]
      intro heq
      exact hne (e.eq_symm_apply.mpr heq)
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · have hc0 : c (e.symm D₂) = 0 := Finsupp.notMem_support_iff.mp hmem
      have h0 := hcoeff (e.symm D₂)
      exact hc0.symm.trans (by simpa using h0)
    · intro D hD
      rw [ite_eq_right]
      intro heq
      have hDe : D = e.symm D₂ := e.eq_symm_apply.mpr heq
      exact hmem (hDe ▸ hD)

end HodgeAtoms.Stack

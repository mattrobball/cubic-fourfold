module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_nfd_independent_normalization.normalization_stack_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_birational
import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The normalization of a whole normal stack is an equivalence: when the whole
integral closed substack `W` of a normal Deligne–Mumford stack `X` over a field has a
normalization datum `ν`, the composite of `ν` with the inclusion of `W` is a fibrewise
equivalence onto `X`, with a proper inverse. Step of
`generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence.equiv`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_correspondence.equiv.whole_normal_equiv"]
theorem coarseDivisor_whole_normal_equiv {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : IntegralClosedSubstack X) (hWtop : W.W.objects.prop = ⊤)
    (ν : normalizationDatum X W)
    (hNorm : IsNormalDMStack X.X.toSchPseudofunctor) :
    ∃ ē : StackOver.Hom X ν.source,
      ē.left.IsFiberwiseEquiv ∧
      (show ν.source.toOver ⟶ X.toOver from
        ν.nu ≫ ClosedSubstack.inclusionOver X W.W).left.IsFiberwiseEquiv ∧
      Nonempty (((show X.X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from ē.left) ≫
        (show ν.source.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (show ν.source.toOver ⟶ X.toOver from
            ν.nu ≫ ClosedSubstack.inclusionOver X W.W).left)) ≅
        𝟙 X.X.toSchPseudofunctor) ∧
      IsProperMorphismDMStacks hX
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ ē := by
  classical
  letI : (W.W.objects).IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have hInc : ∀ b : Scheme.{u}ᵒᵖ,
      (((ClosedSubstack.inclusionOver X W.W).left.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    have hff := (W.W.objects.prop ⟨b⟩).fullyFaithfulι
    exact { faithful := hff.faithful
            full := hff.full
            essSurj := ⟨fun y => ⟨⟨y, by rw [hWtop]; trivial⟩, ⟨Iso.refl y⟩⟩⟩ }
  have hIncFib : (ClosedSubstack.inclusionOver X W.W).left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (fun T => hInc (Opposite.op T))
  let idW : StackInGroupoids.Hom X.X W.W.toStack :=
    W.W.lift (𝟙 X.X.toSchPseudofunctor) (fun _ _ => by rw [hWtop]; trivial)
  have hidW : ∀ b : Scheme.{u}ᵒᵖ, ((idW.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    have hInc' : ((W.W.objects.ι.app ⟨b⟩).toFunctor).IsEquivalence := hInc b
    let e : (idW.app ⟨b⟩).toFunctor ⋙ (W.W.objects.ι.app ⟨b⟩).toFunctor ≅ 𝟭 _ :=
      NatIso.ofComponents (fun x => Iso.refl x)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (idW.app ⟨b⟩).toFunctor
      (W.W.objects.ι.app ⟨b⟩).toFunctor hInc' (Functor.isEquivalence_of_iso e.symm)
  have hidWFib : idW.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff idW).mpr (fun T => hidW (Opposite.op T))
  have hidW_eq : idW.vcomp (ClosedSubstack.inclusionOver X W.W).left =
      Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor :=
    W.W.lift_comp_inclusion (𝟙 X.X.toSchPseudofunctor) (fun _ _ => by rw [hWtop]; trivial)
  have hobj : ∀ (T : Scheme.{u})
      (x : X.X.toSchPseudofunctor.obj (CategoryTheory.LocallyDiscrete.mk (Opposite.op T))),
      ((ClosedSubstack.inclusionOver X W.W).left.app
        (CategoryTheory.LocallyDiscrete.mk (Opposite.op T))).toFunctor.obj
        ((idW.app (CategoryTheory.LocallyDiscrete.mk (Opposite.op T))).toFunctor.obj x) = x := by
    intro T x
    have h2 := congrArg (fun F => F.obj x)
      (congrArg (fun η => (η.app (CategoryTheory.LocallyDiscrete.mk (Opposite.op T))).toFunctor)
        hidW_eq)
    exact h2
  let nuSelf : StackOver.Hom X (W.W.toStackOver X) :=
    StackOver.Hom.mk' idW (fun T x => by
      show pt (yoneda.obj (Spec (CommRingCat.of K)))
        ((X.toBase.app (CategoryTheory.LocallyDiscrete.mk (Opposite.op T))).toFunctor.obj
          (((ClosedSubstack.inclusionOver X W.W).left.app
            (CategoryTheory.LocallyDiscrete.mk (Opposite.op T))).toFunctor.obj
            ((idW.app (CategoryTheory.LocallyDiscrete.mk (Opposite.op T))).toFunctor.obj x))) =
        X.str x
      exact congrArg (fun z => pt (yoneda.obj (Spec (CommRingCat.of K))) ((X.toBase.app (CategoryTheory.LocallyDiscrete.mk (Opposite.op T))).toFunctor.obj z)) (hobj T x))
  have hnuSelf_left : nuSelf.left = idW := rfl
  have hFinite : IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @IsFinite q) nuSelf.left := by
    rw [hnuSelf_left]
    refine IsRepresentableWith.of_fiberwiseEquiv idW hidWFib _ (fun S => ?_)
    refine (IntegralSubstack.finite_presheaf_iff (𝟙 (yoneda.obj S))).mpr ⟨S, Iso.refl _, ?_⟩
    simpa using (inferInstanceAs (IsFinite (𝟙 S)))
  have hOpenImm : dmStackOpenImmersion (W.W.toStackOver X) X nuSelf := by
    refine ⟨(closedSubstack_inherits_stack_properties X W).1, hX.1,
      (closedSubstack_inherits_stack_properties X W).2.1, hX.2.1,
      (closedSubstack_inherits_stack_properties X W).2.2, hX.2.2, ?_⟩
    show IsRepresentableWith
      (fun Z _ q => ∃ (U : Scheme.{u}) (e : Z ≅ yoneda.obj U),
        IsOpenImmersion (yoneda.preimage (e.inv ≫ q))) nuSelf.left
    rw [hnuSelf_left]
    refine IsRepresentableWith.of_fiberwiseEquiv idW hidWFib _ (fun S => ?_)
    exact ⟨S, Iso.refl _, by simpa using (inferInstanceAs (IsOpenImmersion (𝟙 S)))⟩
  have hDensePend : DenseRange
      (Classical.choose (points_map_continuous (Y := W.W.toStack) nuSelf.left)) := by
    apply Function.Surjective.denseRange
    intro y
    induction y using Quot.ind with
    | _ a =>
      obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (idW.app ⟨op a.S⟩).toFunctor a.x
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, x⟩, ?_⟩
      refine (congrFun (pointsMaps_choose_eq nuSelf.left)
        (Quot.mk _ ⟨a.S, a.isSpecOfField, x⟩)).trans ?_
      refine ((Classical.choose_spec (stackPoints_map_continuous nuSelf.left)).2
        ⟨a.S, a.isSpecOfField, x⟩).trans ?_
      apply Quot.sound
      refine ⟨a.S, a.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (W.W.toStack.toSchPseudofunctor.map (𝟙 a.S).op.toLoc).toFunctor.mapIso e
  have hProjEquiv : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack nuSelf.left nuSelf.left) (Y := X.X)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuSelf.left nuSelf.left) := by
    rw [hnuSelf_left]
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (fun T => ?_)
    let F := (idW.app ⟨op T⟩).toFunctor
    have hF : F.IsEquivalence := hidW (Opposite.op T)
    exact { faithful := ⟨fun {c₁ c₂} k₁ k₂ hk => by
              change k₁.snd = k₂.snd at hk
              apply Limits.CategoricalPullback.hom_ext _ hk
              apply F.map_injective
              have h1 := k₁.w
              have h2 := k₂.w
              rw [hk] at h1
              exact (cancel_mono c₂.iso.hom).mp (h1.trans h2.symm)⟩
            full := ⟨fun {c₁ c₂} k => by
              haveI := hF
              let k1 := F.preimage (c₁.iso.hom ≫ F.map k ≫ c₂.iso.inv)
              have hk1 : F.map k1 = c₁.iso.hom ≫ F.map k ≫ c₂.iso.inv :=
                F.map_preimage _
              refine ⟨⟨k1, k, ?_⟩, rfl⟩
              change F.map k1 ≫ c₂.iso.hom = c₁.iso.hom ≫ F.map k
              exact (by rw [hk1]; rfl : F.map k1 ≫ c₂.iso.hom =
                  (c₁.iso.hom ≫ F.map k ≫ c₂.iso.inv) ≫ c₂.iso.hom).trans
                ((Category.assoc c₁.iso.hom (F.map k ≫ c₂.iso.inv) c₂.iso.hom).trans
                  ((congrArg (fun t => c₁.iso.hom ≫ t)
                    (Category.assoc (F.map k) c₂.iso.inv c₂.iso.hom)).trans
                    ((congrArg (fun t => c₁.iso.hom ≫ F.map k ≫ t)
                      (Iso.inv_hom_id c₂.iso)).trans
                      (congrArg (fun t => c₁.iso.hom ≫ t) (Category.comp_id (F.map k))))))⟩
            essSurj := ⟨fun x => ⟨⟨F.objPreimage (F.obj x), x,
              F.objObjPreimageIso (F.obj x)⟩, ⟨Iso.refl x⟩⟩⟩ }
  have hrep : IsRepresentableWith (fun _ _ _ => True) nuSelf.left :=
    ⟨hFinite.1, hFinite.2.1, fun T t =>
      let ⟨R, _⟩ := hFinite.2.2 T t
      ⟨R, trivial⟩⟩
  have hXgv : IsGroupoidValued X.X.toSchPseudofunctor :=
    fun T => X.X.isGroupoid T
  have hWgv : IsGroupoidValued W.W.toStack.toSchPseudofunctor :=
    fun T => W.W.toStack.isGroupoid T
  have hnuSelf_fib : ∀ b : Scheme.{u}ᵒᵖ,
      (nuSelf.left.app ⟨b⟩).toFunctor.IsEquivalence := by
    rw [hnuSelf_left]
    exact hidW
  obtain ⟨Ua, pa, hPaEt, hPaSurj⟩ := W.etaleAtlas_exists
  have hbirational :
      ∃ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor),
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
      (fiberwiseEquiv_spaceRep_and_flatZero hXgv hWgv nuSelf.left hnuSelf_fib).1 Ua
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 Ua))).vcomp pa)
    refine ⟨R, ?_⟩
    haveI : IsIso (eqToHom hSpace.symm) := inferInstance
    have hcomp : eqToHom hSpace.symm ≫ R.toBase = 𝟙 (yoneda.obj Ua) := hEq
    haveI : IsIso (eqToHom hSpace.symm ≫ R.toBase) := by rw [hcomp]; infer_instance
    exact IsIso.of_isIso_comp_left (eqToHom hSpace.symm) R.toBase
  obtain ⟨bO, bMap, hbImm, hbDense, hbProj, fieldIso, hField⟩ :=
    normalization_from_coarse_affine_birational X W X W hWtop nuSelf hrep hbirational
  have hdense : DenseRange
      (Classical.choose (points_map_continuous (Y := W.W.toStack) bMap.left)) := by
    obtain ⟨f, _, hf_scheme, hf_dense⟩ := hbDense
    have hfeq : f = Classical.choose (points_map_continuous (Y := W.W.toStack) bMap.left) :=
      points_map_unique (Y := W.W.toStack) bMap.left hf_scheme
        (Classical.choose_spec (points_map_continuous (Y := W.W.toStack)
          bMap.left)).2
    rwa [← hfeq]
  have hbProjFib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack nuSelf.left bMap.left) (Y := bO.X)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nuSelf.left bMap.left) :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr (fun T => hbProj (Opposite.op T))
  let νself : normalizationDatum X W :=
    { source := X
      sourceWhole := W
      source_is_whole := hWtop
      nu := nuSelf
      normal := hNorm
      finite := hFinite
      birationalOpen := bO
      birationalOpenMap := bMap
      birationalOpenImmersion := hbImm
      birationalDense := hdense
      birationalProjectionEquivalence := hbProjFib
      fieldIso := fieldIso
      fieldIso_pullback := hField }
  obtain ⟨Φ, Ψ, hΦΨ, hΨΦ, hΦν, hΨν⟩ := normalization_stack_equiv X W νself ν
  haveI : ∀ b : Scheme.{u}ᵒᵖ, CategoryTheory.IsGroupoid
      (X.X.toSchPseudofunctor.obj ⟨b⟩) := fun b => X.X.isGroupoid b.unop
  haveI : ∀ b : Scheme.{u}ᵒᵖ, CategoryTheory.IsGroupoid
      (ν.source.X.toSchPseudofunctor.obj ⟨b⟩) := fun b => ν.source.X.isGroupoid b.unop
  haveI : ∀ b : Scheme.{u}ᵒᵖ, CategoryTheory.IsGroupoid
      (νself.source.X.toSchPseudofunctor.obj ⟨b⟩) := fun b => X.X.isGroupoid b.unop
  have hIsoFG : ∀ b : Scheme.{u}ᵒᵖ,
      (Φ.left.app ⟨b⟩).toFunctor ⋙ (Ψ.left.app ⟨b⟩).toFunctor ≅ 𝟭 _ := by
    intro b
    let η := Classical.choice hΦΨ
    haveI : ∀ x, IsIso ((η.app ⟨b⟩).toNatTrans.app x) :=
      fun x => CategoryTheory.IsGroupoid.all_isIso _
    exact NatIso.ofComponents (fun x => @asIso _ _ _ _ ((η.app ⟨b⟩).toNatTrans.app x) (CategoryTheory.IsGroupoid.all_isIso _))
      (fun f => (η.app ⟨b⟩).toNatTrans.naturality f)
  have hIsoGF : ∀ b : Scheme.{u}ᵒᵖ,
      (Ψ.left.app ⟨b⟩).toFunctor ⋙ (Φ.left.app ⟨b⟩).toFunctor ≅ 𝟭 _ := by
    intro b
    let η := Classical.choice hΨΦ
    haveI : ∀ x, IsIso ((η.app ⟨b⟩).toNatTrans.app x) :=
      fun x => CategoryTheory.IsGroupoid.all_isIso _
    exact NatIso.ofComponents (fun x => @asIso _ _ _ _ ((η.app ⟨b⟩).toNatTrans.app x) (CategoryTheory.IsGroupoid.all_isIso _))
      (fun f => (η.app ⟨b⟩).toNatTrans.naturality f)
  have hΨeq : ∀ b : Scheme.{u}ᵒᵖ, ((Ψ.left.app ⟨b⟩).toFunctor).IsEquivalence := fun b =>
    (CategoryTheory.Equivalence.mk (Ψ.left.app ⟨b⟩).toFunctor (Φ.left.app ⟨b⟩).toFunctor
      (hIsoGF b).symm (hIsoFG b)).isEquivalence_functor
  set pM : StackOver.Hom ν.source X :=
    (show ν.source.toOver ⟶ X.toOver from
      ν.nu ≫ ClosedSubstack.inclusionOver X W.W) with hpMdef
  have hpMeq : ∀ b : Scheme.{u}ᵒᵖ, ((pM.left.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    obtain ⟨η⟩ := hΨν
    let ηHom : Pseudofunctor.StrongTrans.Hom (Ψ.left.vcomp νself.nu.left) ν.nu.left := ⟨η⟩
    let ηW := CategoryTheory.Bicategory.whiskerRight (B := SchPseudofunctor.{u}) ηHom
      (ClosedSubstack.inclusionOver X W.W).left
    haveI : ∀ x, IsIso ((ηW.as.app ⟨b⟩).toNatTrans.app x) :=
      fun x => CategoryTheory.IsGroupoid.all_isIso _
    have hcomp : ((Ψ.left.app ⟨b⟩).toFunctor ⋙ (νself.nu.left.app ⟨b⟩).toFunctor) ⋙
        ((ClosedSubstack.inclusionOver X W.W).left.app ⟨b⟩).toFunctor ≅
        (pM.left.app ⟨b⟩).toFunctor :=
      NatIso.ofComponents (fun x => @asIso _ _ _ _ ((ηW.as.app ⟨b⟩).toNatTrans.app x) (CategoryTheory.IsGroupoid.all_isIso _))
        (fun f => (ηW.as.app ⟨b⟩).toNatTrans.naturality f)
    have hfun : (νself.nu.left.app ⟨b⟩).toFunctor ⋙
        ((ClosedSubstack.inclusionOver X W.W).left.app ⟨b⟩).toFunctor = 𝟭 _ := by
      have h := congrArg (fun η => (η.app ⟨b⟩).toFunctor) hidW_eq
      exact h
    have hfunctorEq : ((Ψ.left.app ⟨b⟩).toFunctor ⋙ (νself.nu.left.app ⟨b⟩).toFunctor) ⋙
        ((ClosedSubstack.inclusionOver X W.W).left.app ⟨b⟩).toFunctor =
        (Ψ.left.app ⟨b⟩).toFunctor := by
      rw [CategoryTheory.Functor.assoc, hfun, CategoryTheory.Functor.comp_id]
    have hnatiso : (Ψ.left.app ⟨b⟩).toFunctor ≅ (pM.left.app ⟨b⟩).toFunctor :=
      (eqToIso hfunctorEq).symm ≪≫ hcomp
    haveI := hΨeq b
    exact Functor.isEquivalence_of_iso hnatiso
  have hpMFib : pM.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff pM.left).mpr (fun T => hpMeq (Opposite.op T))
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, ((pM.left.app a).toFunctor).IsEquivalence :=
    fun ⟨b⟩ => hpMeq b
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence pM.left
  let ē : StackOver.Hom X ν.source :=
    StackOver.Hom.mk' eqv.inv (fun T y => by
      rw [← pM.str_app T ((eqv.inv.app (LocallyDiscrete.mk (op T))).toFunctor.obj y)]
      have happ : eqv.inv.app (LocallyDiscrete.mk (op T)) =
          (pM.left.app (LocallyDiscrete.mk (op T))).toFunctor.inv.toCatHom :=
        Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app pM.left
          (LocallyDiscrete.mk (op T))
      have hcounit : (pM.left.app (LocallyDiscrete.mk (op T))).toFunctor.obj
          ((eqv.inv.app (LocallyDiscrete.mk (op T))).toFunctor.obj y) ⟶ y := by
        rw [happ]
        exact (pM.left.app (LocallyDiscrete.mk (op T))).toFunctor.asEquivalence.counit.app y
      exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
        ((X.toBase.app (LocallyDiscrete.mk (op T))).toFunctor.map hcounit))
  have hĒleft : ē.left = eqv.inv := rfl
  have hĒFib : ē.left.IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff ē.left).mpr (fun T => ?_)
    rw [hĒleft, Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    have := hpMeq (Opposite.op T)
    exact (pM.left.app ⟨op T⟩).toFunctor.asEquivalence.symm.isEquivalence_functor
  refine ⟨ē, hĒFib, hpMFib, ⟨eqv.counit⟩, ?_⟩
  exact (equiv_isProper_flat_pureDimensionZero hX
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩ ē hĒFib).1

end HodgeAtoms.Stack


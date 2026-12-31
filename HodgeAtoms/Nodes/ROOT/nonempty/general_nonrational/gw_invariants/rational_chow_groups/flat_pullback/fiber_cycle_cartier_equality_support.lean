module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_horizontal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_psi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_nonzero_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_substack_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.divisorial_order_proportional_eq
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Support step for `flat_pullback_normalized_divisor_fiber_cycle_cartier_equality`:
a divisor `E` over `D` on a normalization component pushes forward along the proper lift
`h_Z` only onto reduced inverse-image components of `D` along the first projection. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_support"]
theorem flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_support
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (N : ∀ Z : C, normalizationDatum X Z.1)
      (m : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (hlen : ∀ Z, HasFlatPullbackLength f W Z.1 (m Z))
      (φ : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (img : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option IW)
      (ram : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ)
      (hPull : ∀ Z : C,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φ Z))
      (hVal : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u)))
      (D : IW)
      (hFin : ∀ Z : C,
        Finite {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D})
      (hQ : IsDeligneMumford
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
      (hf' : IsFlatMorphismDMStacks
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).left)
      (hn' : IsPureRelativeDimensionDMStacks
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).left n)
      (hZ : ∀ Z : C, StackOver.Hom (N Z).source
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
        (hhZ : ∀ Z : C, IsProperMorphismDMStacks
          ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
            (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z))
        (hcompat : ∀ Z : C, Nonempty
          (((show (N Z).source.X.toSchPseudofunctor ⟶
              (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).X.toSchPseudofunctor from (hZ Z).left) ≫
            (show (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).left)) ≅
            (((show (N Z).source.X.toSchPseudofunctor ⟶
                (Z.1.W.toStackOver X).X.toSchPseudofunctor from ((N Z).nu).left) ≫
              (show (Z.1.W.toStackOver X).X.toSchPseudofunctor ⟶
                X.X.toSchPseudofunctor from (ClosedSubstack.inclusionOver X Z.1.W).left)) ≫
              (𝟙 X.X.toSchPseudofunctor)))),
        ∀ (T : {T : IntegralClosedSubstack
            (StackOver.twoFibreProduct
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
              f) //
            T.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
          ¬ IsInverseImageComponent
            (StackOver.twoFibreProductFst
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
              f) D.1 T.1 →
          ∀ (Z : C)
            (E : {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D}),
            (cyclePushforward
              ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
                (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z)
              (k + (n : ℤ)) (Finsupp.single E.1 1)) T = 0 := by
  classical
  intro C IW N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn' hZ hhZ hcompat
  set hS : IsDeligneMumford ν.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩ with hhS
  let pY : StackOver.Hom ν.source Y :=
    (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
  let fst' : StackOver.Hom (StackOver.twoFibreProduct pY f) ν.source :=
    StackOver.twoFibreProductFst pY f
  let snd' : StackOver.Hom (StackOver.twoFibreProduct pY f) X :=
    StackOver.twoFibreProductSnd pY f
  let hZ' : ∀ Z : C, StackOver.Hom (N Z).source (StackOver.twoFibreProduct pY f) := hZ
  intro T hT Z E
  by_contra hne
  obtain ⟨V, r, d, _hrp, hriso, hdense, _hdeg, hdimcase, hnodim⟩ :=
    cyclePushforward_single_spec
      ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
        (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z) (k + (n : ℤ)) E.1
  by_cases hVdim : V.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧
      0 ≤ k + (n : ℤ)
  swap
  · exact hne (by simp [hnodim hVdim])
  have hVT : (⟨V, hVdim⟩ :
      {T : IntegralClosedSubstack (StackOver.twoFibreProduct
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f) //
        T.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧
          0 ≤ k + (n : ℤ)}) = T := by
    by_contra hne2
    apply hne
    rw [hdimcase hVdim, Finsupp.single_apply, if_neg hne2]
  have hVeq : V = T.1 := congrArg Subtype.val hVT
  subst hVeq
  obtain ⟨fZ, hmodZ, hpullZ⟩ := hPull Z
  rw [substackFunctionFieldPullback_def] at hpullZ
  obtain ⟨c, U, i, j, hcmod, hceq, hopen, hdenseU, hintU, hdomi, hdomj, hEq⟩ := hpullZ
  have hchart :
      let AW := selectedCoarseDenseAffineOpen Y W
      let AZ := selectedCoarseDenseAffineOpen X Z.1
      letI : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
      letI : AlgebraicGeometry.IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z.1).2.2
      ∃ (fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
        (c : AZ.1 ⟶ AW.1)
        (U : Scheme.{u}) (i : U ⟶ AZ.2.2.1) (j : U ⟶ AW.2.2.1),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
          ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (AZ.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
          (fZ.left.vcomp AW.2.1.left)) ∧
        yoneda.map i ≫ AZ.2.2.2.1 ≫ c.left.hom = yoneda.map j ≫ AW.2.2.2.1 ∧
        IsOpenImmersion i ∧ DenseRange i ∧ AlgebraicGeometry.IsIntegral U ∧ IsDominant i ∧ IsDominant j ∧
        ∀ [AlgebraicGeometry.IsIntegral U] [IsDominant i] [IsDominant j] (x : substackFunctionField Y W),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (φ Z x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x :=
    ⟨fZ, c, U, i, j, hmodZ, hcmod, hceq, hopen, hdenseU, hintU, hdomi, hdomj, hEq⟩
  let φmap : (N Z).source.X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp (hZ' Z).left fst'.left
  have hφmem : ∀ (Ttest : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (N Z).source.X.toSchPseudofunctor.obj Ttest),
      ν.sourceWhole.W.objects.prop Ttest ((φmap.app Ttest).toFunctor.obj w) := by
    intro Ttest w
    rw [ν.source_is_whole]
    trivial
  letI : (ν.sourceWhole.W.objects :
      ν.source.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    ν.sourceWhole.W.isClosedUnderMapObj
  let gStrong : (N Z).source.X.toSchPseudofunctor ⟶
      ν.sourceWhole.W.toStack.toSchPseudofunctor :=
    ν.sourceWhole.W.lift φmap hφmem
  have hgι : gStrong ≫ Pseudofunctor.ObjectProperty.ι ν.sourceWhole.W.objects = φmap :=
    ClosedSubstack.lift_comp_inclusion ν.sourceWhole.W φmap hφmem
  have hgι' : gStrong ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left =
      φmap := hgι
  let g : StackOver.Hom (N Z).source (ν.sourceWhole.W.toStackOver ν.source) :=
    CategoryTheory.Over.homMk gStrong (by
      have key : ∀ {a b c d e : StackInGroupoids.{u}} (f : a ⟶ b) (g : b ⟶ c)
          (l : a ⟶ e) (m : e ⟶ c) (t : c ⟶ d) (s : e ⟶ d),
          f ≫ g = l ≫ m → m ≫ t = s → f ≫ g ≫ t = l ≫ s := by
        intro a b c d e f g l m t s h1 h2
        rw [← Category.assoc, h1, Category.assoc, h2]
      have h1 := key gStrong (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
        (𝟙 (N Z).source.X) φmap ν.source.toBase (N Z).source.toBase
        (hgι'.trans (Category.id_comp
          (show (N Z).source.X ⟶ ν.source.X from φmap)).symm)
        (CategoryTheory.Over.w ((hZ' Z) ≫ fst'))
      rw [Category.id_comp] at h1
      exact h1)
  have hgcomp : g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left =
      φmap := hgι'
  have hg : Nonempty ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
        ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
        (N Z).source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
      (N Z).nu.left ≫ (ClosedSubstack.inclusionOver X Z.1.W).left ≫ f.left) := by
    have isoOfMod : ∀ {F : SchPseudofunctor.{u}} {η θ : F ⟶ Y.X.toSchPseudofunctor},
        Pseudofunctor.StrongTrans.Modification η θ →
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory η θ) := by
      intro F η θ Γ
      have hG : ∀ a, IsGroupoid ((Y.X.toSchPseudofunctor).obj a) :=
        fun a => inferInstance
      have := hG
      let Γ' : η ⟶ θ := ⟨Γ⟩
      exact ⟨asIso Γ'⟩
    have eTau : Pseudofunctor.StrongTrans.Modification (fst'.left ≫ pY.left)
        (snd'.left ≫ f.left) := by
      have h1 : fst'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pY.left f.left :=
        rfl
      have h2 : snd'.left = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pY.left f.left :=
        rfl
      rw [h1, h2]
      exact (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} pY.left f.left).hom.as
    let m1 := (Pseudofunctor.StrongTrans.whiskerLeft (hZ' Z).left
      (Pseudofunctor.StrongTrans.Hom.of eTau)).as
    let eSnd := Classical.choice (hcompat Z)
    let mSnd := eSnd.hom.as
    let m2 := (Pseudofunctor.StrongTrans.whiskerRight
      (Pseudofunctor.StrongTrans.Hom.of mSnd) f.left).as
    let m3 := (Pseudofunctor.StrongTrans.whiskerRight
      (Pseudofunctor.StrongTrans.Hom.of
        (Pseudofunctor.StrongTrans.rightUnitor
          ((N Z).nu.left ≫ (ClosedSubstack.inclusionOver X Z.1.W).left)).hom.as) f.left).as
    have step0 : Pseudofunctor.StrongTrans.Modification
        (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)
        ((hZ' Z).left ≫ (fst'.left ≫ pY.left)) := by
      have ha0 := (Pseudofunctor.StrongTrans.associator g.left
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
        (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)).symm.hom.as
      have ha1a : Pseudofunctor.StrongTrans.Modification
          ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
            (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left))
          (φmap ≫ (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)) :=
        (Pseudofunctor.StrongTrans.whiskerRight (CategoryTheory.eqToHom hgcomp)
          (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left)).as
      have ha1b : Pseudofunctor.StrongTrans.Modification
          (φmap ≫ (ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left))
          ((hZ' Z).left ≫ (fst'.left ≫ pY.left)) :=
        (Pseudofunctor.StrongTrans.associator (hZ' Z).left fst'.left pY.left).hom.as
      exact ha0.vcomp (ha1a.vcomp ha1b)
    have ha2 := (Pseudofunctor.StrongTrans.associator (hZ' Z).left
      snd'.left f.left).symm.hom.as
    have ha3 := (Pseudofunctor.StrongTrans.associator (N Z).nu.left
      (ClosedSubstack.inclusionOver X Z.1.W).left f.left).hom.as
    exact isoOfMod (step0.vcomp (m1.vcomp (ha2.vcomp (m2.vcomp (m3.vcomp ha3)))))
  obtain ⟨ψ, hψ, hφeq⟩ :=
    flat_pullback_normalized_divisor_local_orders_lift_psi K hX hY f hf n hn k hk W hW ν
      Z.1 Z.2 (N Z) (hd Z) (φ Z) hchart g hg
  have hE1 : E.1.1.dimension =
      if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥ := by
    simpa [E.1.2.2] using E.1.2.1
  rcases flat_pullback_normalized_divisor_component_image K hX hY f hf n hn k hk W hW ν
      Z.1 Z.2 (N Z) (hd Z) g hg E.1.1 hE1 with hHoriz | ⟨D', hD'dim, hcont, hmin⟩
  · obtain ⟨u, hu⟩ := divisorialOrder_exists_ne_zero K W k hk hW ν D.1
      (by simpa [D.2.2] using D.2.1)
    obtain ⟨hram, hord⟩ := (hVal Z E.1).2 D E.2
    have hscale0 := flat_pullback_normalized_divisor_component_horizontal K hX hY f hf n hn
      k hk W hW ν Z.1 Z.2 (N Z) (hd Z) g hg ψ hψ E.1.1 hE1 hHoriz u
    have h0 : (ram Z E.1 : ℤ) * divisorialOrder K Y W k hW ν D.1
        (by simpa [D.2.2] using D.2.1) (Additive.ofMul u) = 0 :=
      (hord u).symm.trans (by rw [hφeq]; exact hscale0)
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hram) hu h0
  · obtain ⟨e, he, hscale⟩ := flat_pullback_normalized_divisor_component_vertical K hX hY
      f hf n hn k hk W hW ν Z.1 Z.2 (N Z) (hd Z) g hg ψ hψ E.1.1 hE1 D' hD'dim hcont hmin
    obtain ⟨hram, hord⟩ := (hVal Z E.1).2 D E.2
    have hscale' : ∀ u : (substackFunctionField Y W)ˣ,
        divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1.1 hE1
            (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) =
          (e : ℤ) * divisorialOrder K Y W k hW ν D' hD'dim (Additive.ofMul u) := by
      intro u
      rw [hφeq]
      exact hscale u
    have hDD' : D.1 = D' :=
      divisorialOrder_eq_of_proportional K Y W k hW ν D.1 D'
        (by simpa [D.2.2] using D.2.1) hD'dim hram he
        (fun u => (hord u).symm.trans (hscale' u))
    rw [← hDD'] at hcont
    have hmapincl : ((E.1.1.W.inclusionOver (N Z).source).left ≫ g.left ≫
        (ν.sourceWhole.W.inclusionOver ν.source).left) =
        ((E.1.1.W.inclusionOver (N Z).source).left ≫ (hZ Z).left ≫ fst'.left) := by
      congr 1
    rw [hmapincl] at hcont
    let fT : StackInGroupoids.Hom T.1.W.toStack ν.source.X :=
      Pseudofunctor.StrongTrans.vcomp
        (T.1.W.inclusionOver (StackOver.twoFibreProduct pY f)).left fst'.left
    have hfieldb : ∀ b : StackFieldPoint E.1.1.W.toStack.toSchPseudofunctor,
        D.1.W.objects.prop ⟨op b.S⟩
          ((fT.app ⟨op b.S⟩).toFunctor.obj ((r.left.app ⟨op b.S⟩).toFunctor.obj b.x)) := by
      intro b
      have hknown : D.1.W.objects.prop ⟨op b.S⟩
          ((((E.1.1.W.inclusionOver (N Z).source).left ≫ (hZ Z).left ≫ fst'.left).app
            ⟨op b.S⟩).toFunctor.obj b.x) :=
        isContainedInInverseImage_apply hcont ⟨op b.S⟩ b.x
          (by rw [ClosedSubstack.top_objects_prop]; trivial)
      obtain ⟨eiso⟩ := hriso
      let eS : (((r.left ≫ (T.1.W.inclusionOver (StackOver.twoFibreProduct pY f)).left).app
            ⟨op b.S⟩).toFunctor.obj b.x) ≅
          ((((E.1.1.W.inclusionOver (N Z).source).left ≫ (hZ Z).left).app ⟨op b.S⟩).toFunctor.obj
            b.x) :=
        { hom := (eiso.hom.as.app ⟨op b.S⟩).toNatTrans.app b.x
          inv := (eiso.inv.as.app ⟨op b.S⟩).toNatTrans.app b.x
          hom_inv_id := congrArg (fun m => (m.as.app ⟨op b.S⟩).toNatTrans.app b.x)
            eiso.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨op b.S⟩).toNatTrans.app b.x)
            eiso.inv_hom_id }
      let eSf := (fst'.left.app ⟨op b.S⟩).toFunctor.mapIso eS
      have := D.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op b.S⟩
      exact (D.1.W.objects.prop ⟨op b.S⟩).prop_of_iso eSf.symm hknown
    have hfield : ∀ a : StackFieldPoint T.1.W.toStack.toSchPseudofunctor,
        D.1.W.objects.prop ⟨op a.S⟩ ((fT.app ⟨op a.S⟩).toFunctor.obj a.x) := by
      intro a
      obtain ⟨fmap, hfmap, hfv⟩ := stackPoints_map_continuous fT
      let : TopologicalSpace (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology T.1.W.toStack
      let : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
        dmFiniteTypeProperStacks.pointsTopology ν.source.X
      let Cset : Set (dmFiniteTypeProperStacks.points T.1.W.toStack) :=
        fmap ⁻¹' Set.range D.1.W.pointsMap
      have hC : IsClosed Cset := D.1.W.pointsMap_isClosed_range.preimage hfmap
      have hsub : {y | ∃ b : StackFieldPoint E.1.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points T.1.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField, (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} ⊆
          Cset := by
        rintro y ⟨b, rfl⟩
        change fmap (Quot.mk _ ⟨b.S, b.isSpecOfField,
            (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩) ∈ Set.range D.1.W.pointsMap
        rw [hfv ⟨b.S, b.isSpecOfField, (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩]
        refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField,
          ⟨(fT.app ⟨op b.S⟩).toFunctor.obj ((r.left.app ⟨op b.S⟩).toFunctor.obj b.x),
            hfieldb b⟩⟩, rfl⟩
      have hCuniv : Cset = Set.univ :=
        Set.univ_subset_iff.mp (hdense.closure_eq ▸ closure_minimal hsub hC)
      have haC : (show dmFiniteTypeProperStacks.points T.1.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ Cset := by
        rw [hCuniv]
        trivial
      change fmap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        Set.range D.1.W.pointsMap at haC
      rw [hfv a] at haC
      obtain ⟨w, hw⟩ := haC
      refine Quot.inductionOn w (fun b hb => ?_) hw
      exact D.1.W.mem_of_points_eq
        ⟨a.S, a.isSpecOfField, (fT.app ⟨op a.S⟩).toFunctor.obj a.x⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩
        hb.symm b.x.property
    have hcontT : IsContainedInInverseImage fst'.left D.1.W T.1.W := by
      apply (isContainedInInverseImage_iff fst'.left D.1.W T.1.W).mpr
      intro S z hz
      exact IntegralClosedSubstack.map_mem_of_fieldPoints T.1 fT D.1.W hfield S ⟨z, hz⟩
    have hmax : ∀ T' : IntegralClosedSubstack (StackOver.twoFibreProduct pY f),
        IsContainedInInverseImage fst'.left D.1.W T'.W → T.1.W ≤ T'.W → T'.W ≤ T.1.W := by
      intro T' hT'cont hle
      have hdimle : T'.dimension ≤ T.1.dimension := by
        rw [T.2.1]
        exact flatPullbackSubstackDimensionLe K hQ hS fst' hf' n hn' k D.1 D.2.1 D.2.2
          T' hT'cont
      have hfin : T'.dimension < ⊤ := by
        have h1 := flatPullbackSubstackDimensionLe K hQ hS fst' hf' n hn' k D.1 D.2.1 D.2.2
          T' hT'cont
        have h2 : ((Int.toNat (k + (n : ℤ)) : ℕ∞)) < ⊤ :=
          lt_top_iff_ne_top.mpr (ENat.natCast_ne_top _)
        have h3 : (WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) : WithBot ℕ∞) =
            (((Int.toNat (k + (n : ℤ)) : ℕ∞)) : WithBot ℕ∞) := by norm_cast
        refine lt_of_le_of_lt h1 ?_
        rw [h3, ← WithBot.coe_top]
        exact_mod_cast h2
      have heq := closedSubstack_eq_of_le_of_dimension_le T.1 T' hle hfin hdimle
      subst heq
      exact le_rfl
    exact hT ⟨hcontT, hmax⟩

end HodgeAtoms.Stack

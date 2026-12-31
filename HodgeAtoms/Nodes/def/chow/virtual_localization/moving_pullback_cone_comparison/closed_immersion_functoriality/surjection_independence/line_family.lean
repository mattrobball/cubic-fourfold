module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_chow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.open_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_smooth
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.chow_pushforward_square_iso
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion

/-!
# Proper pushforward along the two ends of a line family of closed immersions
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- **The two ends of a line family have the same pushforward.** Let `H : C × A¹ ⟶ V × A¹` be a map over
`A¹` which is a closed immersion over the complement `U` of a closed substack `T` of `V × A¹`, and
suppose `U` contains the fibres over the points `0` and `1`. If `H` restricts over `0` to a proper map
`e₀` and over `1` to a proper map `e₁`, then `e₀` and `e₁` have the same pushforward on rational Chow
groups. -/
theorem chowProperPushforward_eq_of_line_family {C V : StackOver S}
    (hC : IsSeparatedDMFiniteType C) (hV : IsSeparatedDMFiniteType V)
    (e₀ e₁ : StackOver.Hom C V)
    (p₀ : IsProperMorphismDMStacks hC hV e₀) (p₁ : IsProperMorphismDMStacks hC hV e₁)
    (H : StackOver.Hom (arrowHomotopyProdA1 (K := K) C) (arrowHomotopyProdA1 (K := K) V))
    (line : Nonempty ((H.left ≫ (arrowHomotopyProdSnd (K := K) V).left :
        (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor ⟶ _) ≅
      (arrowHomotopyProdSnd (K := K) C).left))
    (T : ClosedSubstack (arrowHomotopyProdA1 (K := K) V).X)
    (T' : ClosedSubstack (arrowHomotopyProdA1 (K := K) C).X)
    (h : StackOver.Hom (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1
      (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1)
    (cartesian : IsTwoCartesian (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).2.left h.left
      H.left (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left)
    (closed : HodgeAtoms.Stack.IsClosedImmersion h.left)
    -- the fibres over the two points lie in the open part
    (l₀ : ∃ g : StackOver.Hom (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) V)
        (arrowHomotopyPt0A1Stack (K := K))) (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1,
      g.left.vcomp (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left =
        (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) V)
          (arrowHomotopyPt0A1Stack (K := K))).left)
    (l₁ : ∃ g : StackOver.Hom (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) V)
        (arrowHomotopyPt1A1Stack (K := K))) (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1,
      g.left.vcomp (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left =
        (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) V)
          (arrowHomotopyPt1A1Stack (K := K))).left)
    -- the map over the two points
    (end₀ : ∀ {Q : StackOver S} (g : StackOver.Hom Q (arrowHomotopyProdA1 (K := K) C))
      (z : StackOver.Hom Q (arrowHomotopyPtStack (K := K))),
      Nonempty ((g.left ≫ (arrowHomotopyProdSnd (K := K) C).left : Q.X.toSchPseudofunctor ⟶ _) ≅
        z.left ≫ (arrowHomotopyPt0A1Stack (K := K)).left) →
      Nonempty ((g.left ≫ H.left ≫ (arrowHomotopyProdFst (K := K) V).left : Q.X.toSchPseudofunctor ⟶ _) ≅
        g.left ≫ (arrowHomotopyProdFst (K := K) C).left ≫ e₀.left))
    (end₁ : ∀ {Q : StackOver S} (g : StackOver.Hom Q (arrowHomotopyProdA1 (K := K) C))
      (z : StackOver.Hom Q (arrowHomotopyPtStack (K := K))),
      Nonempty ((g.left ≫ (arrowHomotopyProdSnd (K := K) C).left : Q.X.toSchPseudofunctor ⟶ _) ≅
        z.left ≫ (arrowHomotopyPt1A1Stack (K := K)).left) →
      Nonempty ((g.left ≫ H.left ≫ (arrowHomotopyProdFst (K := K) V).left : Q.X.toSchPseudofunctor ⟶ _) ≅
        g.left ≫ (arrowHomotopyProdFst (K := K) C).left ≫ e₁.left))
    (d : ℤ) (β : rationalChowGroup C.X d) :
    chowProperPushforward K d hC hV e₀ p₀ β = chowProperPushforward K d hC hV e₁ p₁ β := by
  have hCA1 : IsSeparatedDMFiniteType (arrowHomotopyProdA1 (K := K) C) :=
    arrowHomotopyProdA1_isSeparatedDMFiniteType C hC
  have hVA1 : IsSeparatedDMFiniteType (arrowHomotopyProdA1 (K := K) V) :=
    arrowHomotopyProdA1_isSeparatedDMFiniteType V hV
  obtain ⟨_, hUC, _, hjCflat, hjCdim, _, _⟩ :=
    chowLocalizationSequence (arrowHomotopyProdA1 (K := K) C) T' hCA1
  obtain ⟨_, hUV, _, hjVflat, hjVdim, _, _⟩ :=
    chowLocalizationSequence (arrowHomotopyProdA1 (K := K) V) T hVA1
  let jC : StackOver.Hom (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1
      (arrowHomotopyProdA1 (K := K) C) :=
    (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).2
  let jV : StackOver.Hom (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1
      (arrowHomotopyProdA1 (K := K) V) :=
    (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2
  let rC : StackOver.Hom (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1 C :=
    @CategoryStruct.comp _ _ (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.toOver
      (arrowHomotopyProdA1 (K := K) C).toOver C.toOver jC (arrowHomotopyProdFst (K := K) C)
  let rV : StackOver.Hom (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1 V :=
    @CategoryStruct.comp _ _ (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1.toOver
      (arrowHomotopyProdA1 (K := K) V).toOver V.toOver jV (arrowHomotopyProdFst (K := K) V)
  obtain ⟨flatC, pureC⟩ : IsFlatMorphismDMStacks rC.left ∧
      IsPureRelativeDimensionDMStacks rC.left 1 := by
    obtain ⟨ff, fp⟩ := lineProduct_fst_flat_pure (K := K) hC
    exact flat_and_pure_rel_dim_comp hUC hCA1 hC jC (arrowHomotopyProdFst (K := K) C)
      hjCflat ff 0 1 hjCdim fp
  obtain ⟨flatV, pureV⟩ : IsFlatMorphismDMStacks rV.left ∧
      IsPureRelativeDimensionDMStacks rV.left 1 := by
    obtain ⟨ff, fp⟩ := lineProduct_fst_flat_pure (K := K) hV
    exact flat_and_pure_rel_dim_comp hUV hVA1 hV jV (arrowHomotopyProdFst (K := K) V)
      hjVflat ff 0 1 hjVdim fp
  have hproper : IsProperMorphismDMStacks hUC hUV h :=
    isProperMorphismDMStacks_of_isClosedImmersion hUC hUV h closed
  obtain ⟨α, hα⟩ := lineProduct_open_chow_surjective hV T hUV rV rfl flatV pureV d
    (chowProperPushforward K (d + ((1 : ℕ) : ℤ)) hUC hUV h hproper
      (rationalChowFlatPullback hUC hC rC flatC 1 pureC d β))
  have key : ∀ (i : StackOver.Hom (arrowHomotopyPtStack (K := K))
        (arrowHomotopyA1Stack (K := K)))
      (_ : IsStackRegularClosedImmersionOfCodimension 1 i.left)
      (_ : ∃ g : StackOver.Hom (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) V) i)
          (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1,
        g.left.vcomp (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left =
          (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) V) i).left)
      (e : StackOver.Hom C V) (pe : IsProperMorphismDMStacks hC hV e)
      (_ : ∀ {Q : StackOver S} (g : StackOver.Hom Q (arrowHomotopyProdA1 (K := K) C))
        (z : StackOver.Hom Q (arrowHomotopyPtStack (K := K))),
        Nonempty ((g.left ≫ (arrowHomotopyProdSnd (K := K) C).left :
          Q.X.toSchPseudofunctor ⟶ _) ≅ z.left ≫ i.left) →
        Nonempty ((g.left ≫ H.left ≫ (arrowHomotopyProdFst (K := K) V).left :
          Q.X.toSchPseudofunctor ⟶ _) ≅
          g.left ≫ (arrowHomotopyProdFst (K := K) C).left ≫ e.left)),
      chowProperPushforward K d hC hV e pe β = α := by
    intro i hi li e pe ende
    have hPt : IsSeparatedDMFiniteType (arrowHomotopyPtStack (K := K)) :=
      arrowHomotopyPtStack_isSeparatedDMFiniteType (K := K)
    have hA1 : IsSeparatedDMFiniteType (arrowHomotopyA1Stack (K := K)) :=
      arrowHomotopyA1Stack_isSeparatedDMFiniteType (K := K)
    let tV : StackOver.Hom (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1
        (arrowHomotopyA1Stack (K := K)) :=
      @CategoryStruct.comp _ _ (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1.toOver
        (arrowHomotopyProdA1 (K := K) V).toOver (arrowHomotopyA1Stack (K := K)).toOver jV
        (arrowHomotopyProdSnd (K := K) V)
    have htV : Nonempty (((T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left ≫
        (arrowHomotopyProdSnd (K := K) V).left :
          (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1.X.toSchPseudofunctor ⟶ _) ≅
        tV.left) := ⟨Iso.refl _⟩
    let sV : StackOver.Hom (StackOver.twoFibreProduct tV i) V :=
      @CategoryStruct.comp _ _ (StackOver.twoFibreProduct tV i).toOver
        (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1.toOver V.toOver
        (StackOver.twoFibreProductFst tV i) rV
    have hsVeq : sV.left.IsFiberwiseEquiv :=
      openFibre_isFiberwiseEquiv T i tV htV li
    obtain ⟨hsVproper, sVflat, sVpure⟩ := equiv_isProper_flat_pureDimensionZero
      (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) hV sV hsVeq
    have gyV := lineProduct_open_gysin hV T hUV rV rfl flatV pureV i hi tV htV sV rfl
      sVflat sVpure d α
    rw [hα] at gyV
    let tC : StackOver.Hom (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1
        (arrowHomotopyA1Stack (K := K)) :=
      @CategoryStruct.comp _ _
        (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.toOver
        (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1.toOver
        (arrowHomotopyA1Stack (K := K)).toOver h tV
    have htC : Nonempty (((T'.openComplement (arrowHomotopyProdA1 (K := K) C)).2.left ≫
        (arrowHomotopyProdSnd (K := K) C).left :
          (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.X.toSchPseudofunctor ⟶ _) ≅
        tC.left) := by
      obtain ⟨θline⟩ := line
      obtain ⟨θcart⟩ := cartesian.twoCell
      refine ⟨?_⟩
      exact Bicategory.whiskerLeftIso _ θline.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso θcart _ ≪≫ Bicategory.associator _ _ _
    let sC : StackOver.Hom (StackOver.twoFibreProduct tC i) C :=
      @CategoryStruct.comp _ _ (StackOver.twoFibreProduct tC i).toOver
        (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.toOver C.toOver
        (StackOver.twoFibreProductFst tC i) rC
    have hsCeq : sC.left.IsFiberwiseEquiv := by
      obtain ⟨gV, hgV⟩ := li
      obtain ⟨θline⟩ := line
      let ψ := StackOver.twoFibreProductBaseChange (arrowHomotopyProdSnd (K := K) C)
        (arrowHomotopyProdSnd (K := K) V) i H θline
      let φ : StackOver.Hom (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) C) i)
          (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1 :=
        @CategoryStruct.comp _ _
          (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) C) i).toOver
          (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) V) i).toOver
          (T.openComplement (arrowHomotopyProdA1 (K := K) V)).1.toOver ψ gV
      have hψ := (StackOver.twoFibreProductBaseChange_isTwoCartesian
        (arrowHomotopyProdSnd (K := K) C) (arrowHomotopyProdSnd (K := K) V) i H θline).1
      obtain ⟨θψ⟩ := hψ.twoCell
      have hcompat : ((StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) C) i).left ≫
            H.left :
            (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) C) i).X.toSchPseudofunctor
              ⟶ _) ≅
          (φ.left ≫ (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left) := by
        have h3 : @Iso _ Pseudofunctor.StrongTrans.homCategory
            (ψ.left.vcomp
              (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) V) i).left)
            (ψ.left ≫ (gV.left ≫ (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left)) :=
          eqToIso (congrArg (fun x => ψ.left ≫ x) hgV.symm)
        have h4 : @Iso _ Pseudofunctor.StrongTrans.homCategory
            (ψ.left ≫ (gV.left ≫ (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left))
            (φ.left ≫ (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left) :=
          (Bicategory.associator _ _ _).symm
        exact θψ.symm ≪≫ h3 ≪≫ h4
      obtain ⟨z, ⟨η1⟩, -⟩ := HodgeAtoms.isTwoCartesian_lift_over_stack cartesian
        (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) C) i).left
        φ.left hcompat
      obtain ⟨θt⟩ := htC
      let q := StackOver.twoFibreProductBaseChange tC (arrowHomotopyProdSnd (K := K) C) i jC θt
      have hq := (StackOver.twoFibreProductBaseChange_isTwoCartesian tC
        (arrowHomotopyProdSnd (K := K) C) i jC θt).1
      obtain ⟨c⟩ := hq.twoCell
      have hO : IsTwoCartesian ((StackOver.twoFibreProductFst tC i).left.vcomp
            (Pseudofunctor.StrongTrans.id
              (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.X.toSchPseudofunctor))
          q.left jC.left (z.vcomp jC.left) :=
        isTwoCartesian_of_iso_top_bot (Iso.refl _) η1.symm
          (isTwoCartesian_vcomp_id (isTwoCartesian_swap hq))
      have hid : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ,
          ((Pseudofunctor.StrongTrans.id
            (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.X.toSchPseudofunctor).app
              b).toFunctor.Full ∧
          ((Pseudofunctor.StrongTrans.id
            (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.X.toSchPseudofunctor).app
              b).toFunctor.Faithful :=
        fun b => ⟨inferInstanceAs (𝟭 _).Full, inferInstanceAs (𝟭 _).Faithful⟩
      have hc := isTwoCartesian_cancel_full (r := Pseudofunctor.StrongTrans.id _) hid
        (openComplement_fullyFaithful (arrowHomotopyProdA1 (K := K) C) T') (Iso.refl _) hO
      have hqe : q.left.IsFiberwiseEquiv :=
        isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom (isTwoCartesian_swap hc)
          (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
      have hY := lineProduct_fibre (K := K) C i
      have hcomp : StackInGroupoids.Hom.IsFiberwiseEquiv (q.left.vcomp
          ((StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) C) i).left.vcomp
            (arrowHomotopyProdFst (K := K) C).left)) := by
        rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff] at hqe hY ⊢
        intro b
        exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (hqe b) (hY b)
      refine isFiberwiseEquiv_of_iso ?_ hcomp
      let a : (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor ⟶ _ :=
        (StackOver.twoFibreProductFst tC i).left
      let j' : (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.X.toSchPseudofunctor ⟶
          (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor := jC.left
      let f : (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor :=
        (arrowHomotopyProdFst (K := K) C).left
      let q' : (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor ⟶
          (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) C) i).X.toSchPseudofunctor :=
        q.left
      let w : (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) C) i).X.toSchPseudofunctor
          ⟶ (arrowHomotopyProdA1 (K := K) C).X.toSchPseudofunctor :=
        (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) C) i).left
      let c' : q' ≫ w ≅ a ≫ j' := c
      exact (Bicategory.associator a j' f).symm ≪≫ Bicategory.whiskerRightIso c'.symm f ≪≫
        Bicategory.associator q' w f
    obtain ⟨hsCproper, sCflat, sCpure⟩ := equiv_isProper_flat_pureDimensionZero
      (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC sC hsCeq
    have gyC := lineProduct_open_gysin hC T' hUC rC rfl flatC pureC i hi tC htC sC rfl
      sCflat sCpure d β
    obtain ⟨qmap, hqproper, hqcart, hcomm⟩ := refinedGysin_proper hPt hA1 hUV hUC i tV 1 hi h
      hproper (d + ((1 : ℕ) : ℤ))
    have hmain : chowProperPushforward K (d + ((0 : ℕ) : ℤ))
          (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC)
          (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) qmap hqproper
          (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC sC
            sCflat 0 sCpure d β) =
        rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) hV sV
          sVflat 0 sVpure d α := by
      have h1 := LinearMap.congr_fun hcomm
        (rationalChowFlatPullback hUC hC rC flatC 1 pureC d β)
      simp only [LinearMap.comp_apply] at h1
      rw [← hα] at h1
      rw [← gyC, ← gyV, chowProperPushforward_reindex, ← h1, hα]
    let φC : StackOver.Hom (StackOver.twoFibreProduct tC i)
        (arrowHomotopyProdA1 (K := K) C) :=
      @CategoryStruct.comp _ _ (StackOver.twoFibreProduct tC i).toOver
        (T'.openComplement (arrowHomotopyProdA1 (K := K) C)).1.toOver
        (arrowHomotopyProdA1 (K := K) C).toOver (StackOver.twoFibreProductFst tC i) jC
    have hprem : Nonempty ((φC.left ≫
        (arrowHomotopyProdSnd (K := K) C).left :
          (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor ⟶ _) ≅
        (StackOver.twoFibreProductSnd tC i).left ≫ i.left) := by
      obtain ⟨θt⟩ := htC
      refine ⟨?_⟩
      exact Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ θt ≪≫
        TauCeti.Stack.twoFiberProduct.iso _ _
    obtain ⟨hend⟩ := ende φC (StackOver.twoFibreProductSnd tC i) hprem
    obtain ⟨θcart⟩ := cartesian.twoCell
    obtain ⟨θq⟩ := hqcart.twoCell
    have hsquareiso : Nonempty ((sC.left ≫ e.left :
          (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor ⟶ _) ≅
        (qmap.left ≫ sV.left)) := by
      refine ⟨?_⟩
      have hend' : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          (φC.left ≫ (H.left ≫ (arrowHomotopyProdFst (K := K) V).left))
          (φC.left ≫ ((arrowHomotopyProdFst (K := K) C).left ≫ e.left)) :=
        hend
      have step1 : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          (sC.left ≫ e.left)
          (φC.left ≫ ((arrowHomotopyProdFst (K := K) C).left ≫ e.left)) :=
        Bicategory.whiskerRightIso (Bicategory.associator _ _ _).symm _ ≪≫
          Bicategory.associator _ _ _
      have s4a : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          (φC.left ≫ (H.left ≫ (arrowHomotopyProdFst (K := K) V).left))
          ((φC.left ≫ H.left) ≫ (arrowHomotopyProdFst (K := K) V).left) :=
        (Bicategory.associator _ _ _).symm
      have s4b : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          ((φC.left ≫ H.left) ≫ (arrowHomotopyProdFst (K := K) V).left)
          (((StackOver.twoFibreProductFst tC i).left ≫
              (h.left ≫ (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left)) ≫
            (arrowHomotopyProdFst (K := K) V).left) :=
        Bicategory.whiskerRightIso
          (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ θcart) _
      have s4c : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          (((StackOver.twoFibreProductFst tC i).left ≫
              (h.left ≫ (T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left)) ≫
            (arrowHomotopyProdFst (K := K) V).left)
          ((StackOver.twoFibreProductFst tC i).left ≫
            (h.left ≫ ((T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left ≫
              (arrowHomotopyProdFst (K := K) V).left))) :=
        Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _)
      have s4d : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          ((StackOver.twoFibreProductFst tC i).left ≫
            (h.left ≫ ((T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left ≫
              (arrowHomotopyProdFst (K := K) V).left)))
          (((StackOver.twoFibreProductFst tC i).left ≫ h.left) ≫
            ((T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left ≫
              (arrowHomotopyProdFst (K := K) V).left)) :=
        (Bicategory.associator _ _ _).symm
      have step4 : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          (φC.left ≫ (H.left ≫ (arrowHomotopyProdFst (K := K) V).left))
          (((StackOver.twoFibreProductFst tC i).left ≫ h.left) ≫
            ((T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left ≫
              (arrowHomotopyProdFst (K := K) V).left)) :=
        s4a ≪≫ s4b ≪≫ s4c ≪≫ s4d
      have step5 : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          (((StackOver.twoFibreProductFst tC i).left ≫ h.left) ≫
            ((T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left ≫
              (arrowHomotopyProdFst (K := K) V).left))
          ((qmap.left ≫ (StackOver.twoFibreProductFst tV i).left) ≫
            ((T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left ≫
              (arrowHomotopyProdFst (K := K) V).left)) :=
        Bicategory.whiskerRightIso θq.symm _
      have step6 : @Iso _ (Bicategory.homCategory
            (StackOver.twoFibreProduct tC i).X.toSchPseudofunctor V.X.toSchPseudofunctor)
          ((qmap.left ≫ (StackOver.twoFibreProductFst tV i).left) ≫
            ((T.openComplement (arrowHomotopyProdA1 (K := K) V)).2.left ≫
              (arrowHomotopyProdFst (K := K) V).left))
          (qmap.left ≫ sV.left) :=
        Bicategory.associator _ _ _
      exact step1 ≪≫ hend'.symm ≪≫ step4 ≪≫ step5 ≪≫ step6
    have hsquare := chowProperPushforward_square_of_iso
      (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC
      (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) hV
      sC e qmap sV hsCproper pe hqproper hsVproper hsquareiso (d + ((0 : ℕ) : ℤ))
    calc chowProperPushforward K d hC hV e pe β
        = chowProperPushforward K d hC hV e pe
            (chowProperPushforward K d (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC
              sC hsCproper (rationalChowReindex (Int.add_zero d)
                (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC sC
                  sCflat 0 sCpure d β))) := by
          rw [chowProperPushforward_flatPullback_of_equiv
            (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC sC hsCeq hsCproper sCflat
            sCpure d β]
      _ = rationalChowReindex (Int.add_zero d)
            (chowProperPushforward K (d + ((0 : ℕ) : ℤ)) hC hV e pe
              (chowProperPushforward K (d + ((0 : ℕ) : ℤ))
                (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC sC hsCproper
                (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC sC
                  sCflat 0 sCpure d β))) := by
          exact (congrArg _
            (chowProperPushforward_reindex _ hC sC hsCproper (Int.add_zero d) _)).trans
            (chowProperPushforward_reindex hC hV e pe (Int.add_zero d) _)
      _ = rationalChowReindex (Int.add_zero d)
            (chowProperPushforward K (d + ((0 : ℕ) : ℤ))
              (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) hV sV hsVproper
              (chowProperPushforward K (d + ((0 : ℕ) : ℤ))
                (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC)
                (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) qmap hqproper
                (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC sC
                  sCflat 0 sCpure d β))) := by
          have hsq := LinearMap.congr_fun hsquare
            (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hUC i tC) hC sC
              sCflat 0 sCpure d β)
          simp only [LinearMap.comp_apply] at hsq
          exact congrArg _ hsq
      _ = rationalChowReindex (Int.add_zero d)
            (chowProperPushforward K (d + ((0 : ℕ) : ℤ))
              (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) hV sV hsVproper
              (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) hV sV
                sVflat 0 sVpure d α)) := by rw [hmain]
      _ = α := by
          have h1 := chowProperPushforward_reindex (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV)
            hV sV hsVproper (Int.add_zero d)
            (rationalChowFlatPullback (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) hV sV
              sVflat 0 sVpure d α)
          have h2 := chowProperPushforward_flatPullback_of_equiv
            (twoFibreProduct_dmFiniteType hPt hA1 hUV i tV) hV sV hsVeq hsVproper sVflat
            sVpure d α
          rw [h1] at h2
          exact h2
  exact (key (arrowHomotopyPt0A1Stack (K := K)) arrowHomotopyPt0A1Stack_regular l₀ e₀ p₀
    end₀).trans (key (arrowHomotopyPt1A1Stack (K := K)) arrowHomotopyPt1A1Stack_regular l₁ e₁
    p₁ end₁).symm

end HodgeAtoms.Stack

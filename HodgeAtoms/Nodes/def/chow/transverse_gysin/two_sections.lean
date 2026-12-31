module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.refined_gysin_first_chern
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_divisors_proper
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.fundamental
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.section_injective
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.smooth_centre_stack
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.proper_functoriality
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.gysin_fundamental_push

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option autoImplicit false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

/-- The map to the base of a point where two sections meet is the point itself. -/
theorem nonempty_iso_of_two_sections {B : Type*} [Bicategory B] {W₁ W P Q : B} {q : W₁ ⟶ W} {p : W₁ ⟶ Q}
    {g : W ⟶ P} {h : W ⟶ Q} {z τ : Q ⟶ P} {f : P ⟶ Q} (sq : Nonempty (q ≫ g ≅ p ≫ z))
    (sq' : Nonempty (g ≫ 𝟙 P ≅ h ≫ τ)) (ez : Nonempty (z ≫ f ≅ 𝟙 Q)) (eτ : Nonempty (τ ≫ f ≅ 𝟙 Q)) :
    Nonempty (q ≫ h ≅ p) := by
  obtain ⟨a⟩ := sq
  obtain ⟨b⟩ := sq'
  obtain ⟨c⟩ := ez
  obtain ⟨d⟩ := eτ
  have e : g ≫ f ≅ h := Bicategory.whiskerRightIso ((ρ_ g).symm ≪≫ b) f ≪≫ α_ _ _ _ ≪≫
    Bicategory.whiskerLeftIso h d ≪≫ ρ_ h
  exact ⟨Bicategory.whiskerLeftIso q e.symm ≪≫ (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso a f ≪≫
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso p c ≪≫ ρ_ p⟩

/-- Transports of degrees that end where they start do nothing. -/
theorem rationalChowReindex_cancel {X : StackInGroupoids.{0}} {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (h₃ : c = a)
    (x : rationalChowGroup X a) :
    rationalChowReindex h₃ (rationalChowReindex h₂ (rationalChowReindex h₁ x)) = x := by
  subst h₁ h₂
  simp only [rationalChowReindex_rfl]

/-- **Two sections meet in the class of the first section.** Let `f : P ⟶ Q` be smooth of relative dimension `r`
with two closed sections `z` and `τ`, let `Q` have pure dimension `n`, and let `S` be the locus where they agree,
regularly embedded in `Q` of codimension `r`. If the pullback of a class `w` is the image of the fundamental class
of `Q` under `z`, then `w` is the image of the fundamental class of `S`. -/
theorem eq_push_of_two_sections {P Q S : StackOver S₀} (hP : IsSeparatedDMFiniteType P)
    (hQ : IsSeparatedDMFiniteType Q) (hS : IsSeparatedDMFiniteType S) (f : StackOver.Hom P Q)
    (hfs : IsRepresentableWith (HoldsViaSome @Smooth) f.left) (hfl : IsFlatMorphismDMStacks f.left) {r : ℕ}
    (hr : IsPureRelativeDimensionDMStacks f.left r) (z τ : StackOver.Hom Q P)
    (hτ : IsClosedImmersion τ.left) (ez : Cell(Q,Q; z.left.vcomp f.left, 𝟙 Q.X.toSchPseudofunctor))
    (eτ : Cell(Q,Q; τ.left.vcomp f.left, 𝟙 Q.X.toSchPseudofunctor)) (v : StackOver.Hom S Q)
    (sq : IsTwoCartesian v.left v.left z.left τ.left)
    (hv : IsStackRegularClosedImmersionOfCodimension r v.left) (n : ℤ) (hn : 0 ≤ n)
    (hdim : ∀ x : GeometricPoint Q.X, HasDimensionAt Q x n) (hz : IsProperMorphismDMStacks hQ hP z)
    (hp : IsProperMorphismDMStacks hS hQ v) (w : rationalChowGroup Q.X (n - (r : ℤ)))
    (hd : n = n - (r : ℤ) + (r : ℤ))
    (hw : rationalChowFlatPullback hP hQ f hfl r hr _ w = rationalChowReindex hd
      (chowProperPushforward ℂ n hQ hP z hz (closedSubstackFundamentalChowClass Q hQ (ClosedSubstack.top _) n))) :
    w = chowProperPushforward ℂ (n - (r : ℤ)) hS hQ v hp
      (closedSubstackFundamentalChowClass S hS (ClosedSubstack.top _) (n - (r : ℤ))) := by
  obtain ⟨eτ'⟩ := eτ
  have heq (X : StackInGroupoids.{0}) :
      StackInGroupoids.Hom.IsFiberwiseEquiv (X := X) (Y := X) (𝟙 X.toSchPseudofunctor) :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => inferInstanceAs (𝟭 _ : _ ⥤ _).IsEquivalence
  have hτr : IsStackRegularClosedImmersionOfCodimension r τ.left :=
    isStackRegularClosedImmersionOfCodimension_of_etale_over hP.2.2 hQ.1 τ.left hτ f.left hfs hr
      (isRepresentableWith_of_iso eτ'.symm (isRepresentableEtale_of_isFiberwiseEquiv _ (heq Q.X)))
  have hE : (StackOver.twoFibreProductSnd (𝟙 P.toOver) τ).left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom
      (isTwoCartesian_swap (twoFibreProduct_cartesian (𝟙 P.toOver) τ)) (heq P.X)
  have hW := twoFibreProduct_dmFiniteType hQ hP hP τ (𝟙 P.toOver)
  obtain ⟨hsp, hs, hs0⟩ := equiv_isProper_flat_pureDimensionZero hW hQ _ hE
  obtain ⟨q, hq, hqs, hqc⟩ := refinedGysin_proper hQ hP hP hQ τ (𝟙 P.toOver) r hτr z hz n
  let g₁ : StackOver.Hom Q P := cmp(z,(𝟙 P.toOver);Q,P)
  have hW₁ := twoFibreProduct_dmFiniteType hQ hP hQ τ g₁
  have hg₁ : g₁ = z := Category.comp_id _
  have hc₁ : IsTwoCartesian (StackOver.twoFibreProductFst g₁ τ).left (StackOver.twoFibreProductSnd g₁ τ).left
      z.left τ.left :=
    Eq.mp (congrArg (fun k : StackOver.Hom Q P => IsTwoCartesian (StackOver.twoFibreProductFst g₁ τ).left
      (StackOver.twoFibreProductSnd g₁ τ).left k.left τ.left) hg₁) (twoFibreProduct_cartesian g₁ τ)
  obtain ⟨ε, hε, -, ⟨j⟩⟩ := exists_equiv_over_of_isTwoCartesian v.left v
    (StackOver.twoFibreProductFst g₁ τ).left (StackOver.twoFibreProductSnd g₁ τ) sq hc₁
  obtain ⟨hεp, -, -⟩ := equiv_isProper_flat_pureDimensionZero hS hW₁ ε hε
  have hreg : IsStackRegularClosedImmersionOfCodimension r (StackOver.twoFibreProductFst g₁ τ).left := by
    let c : @Iso _ Pseudofunctor.StrongTrans.homCategory
        (ε.left.vcomp (StackOver.twoFibreProductFst g₁ τ).left) (v.left.vcomp (𝟙 Q.X.toSchPseudofunctor)) :=
      j ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v.left).symm
    exact regularClosedImmersion_of_equiv (StackOver.twoFibreProductFst g₁ τ).left v.left ε.left hε
      (𝟙 Q.X.toSchPseudofunctor) (heq Q.X) c.hom.as
      (fun U => by rw [← Pseudofunctor.StrongTrans.isoApp_hom]; infer_instance) r hv
  have hfst : IsProperMorphismDMStacks hW₁ hQ (StackOver.twoFibreProductFst g₁ τ) :=
    isProperMorphismDMStacks_of_isStackRegularClosedImmersion hW₁ hQ _ r hreg
  have hcell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (q.left.vcomp (StackOver.twoFibreProductSnd (𝟙 P.toOver) τ).left)
      (StackOver.twoFibreProductFst g₁ τ).left) :=
    nonempty_iso_of_two_sections (B := SchPseudofunctor.{0}) hqs.twoCell
      (twoFibreProduct_cartesian (𝟙 P.toOver) τ).twoCell ez ⟨eτ'⟩
  have hG := refinedGysin_fundamentalClass_of_regular hQ hP hQ τ g₁ r hτr hreg n hn hdim
  have hA := refinedGysin_section_comp_flatPullback hP hQ f hfs hfl hr τ hτ hτr eτ' hs hs0 (n - (r : ℤ))
    (by omega) w
  have hB := chowProperPushforward_flatPullback_of_equiv hW hQ (StackOver.twoFibreProductSnd (𝟙 P.toOver) τ)
    hE hsp hs hs0 (n - (r : ℤ)) w
  have hC := LinearMap.congr_fun hqc (closedSubstackFundamentalChowClass Q hQ (ClosedSubstack.top _) n)
  have hD := LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso hW₁ hW hQ q
    (StackOver.twoFibreProductSnd (𝟙 P.toOver) τ) (StackOver.twoFibreProductFst g₁ τ) hq hsp hfst hcell
    (n - (r : ℤ))) (closedSubstackFundamentalChowClass _ hW₁ (ClosedSubstack.top _) (n - (r : ℤ)))
  have hF := LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso hS hW₁ hQ ε
    (StackOver.twoFibreProductFst g₁ τ) v hεp hfst hp ⟨j⟩ (n - (r : ℤ)))
    (closedSubstackFundamentalChowClass S hS (ClosedSubstack.top _) (n - (r : ℤ)))
  have hH := chowProperPushforward_fundamental_of_equiv hS hW₁ ε hε hεp (n - (r : ℤ))
  rw [hw, refinedGysin_reindex hQ hP hP τ (𝟙 P.toOver) r hτr hd (by omega)] at hA
  have hgq : refinedGysin hQ hP hP τ (𝟙 P.toOver) r hτr n (chowProperPushforward ℂ n hQ hP z hz
        (closedSubstackFundamentalChowClass Q hQ (ClosedSubstack.top _) n)) =
      chowProperPushforward ℂ (n - (r : ℤ)) hW₁ hW q hq
        (closedSubstackFundamentalChowClass _ hW₁ (ClosedSubstack.top _) (n - (r : ℤ))) :=
    hC.trans (congrArg (chowProperPushforward ℂ (n - (r : ℤ)) hW₁ hW q hq) hG)
  rw [hgq] at hA
  rw [← hA] at hB
  refine hB.symm.trans ?_
  refine Eq.trans (congrArg _ (rationalChowReindex_cancel _ _ _ _)) ?_
  exact hD.symm.trans ((congrArg _ hH).symm.trans hF.symm)

end HodgeAtoms.Stack

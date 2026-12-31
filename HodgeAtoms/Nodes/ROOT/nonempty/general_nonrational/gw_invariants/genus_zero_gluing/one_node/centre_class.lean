module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.flat_base_change_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Iso(" A "," B ";" f "," g ")" => @Iso
  (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
  Pseudofunctor.StrongTrans.homCategory f g
/-- The map `b` followed by the identity of `S`. -/
local notation "run(" b "," W "," S ")" =>
  (@CategoryStruct.comp _ _ (StackOver.toOver W) (StackOver.toOver S) (StackOver.toOver S) b
    (𝟙 (StackOver.toOver S)) : StackOver.Hom W S)
/-- The identity of `S` as a map over the base. -/
local notation "one(" S ")" => (𝟙 (StackOver.toOver S) : StackOver.Hom S S)

/-- The centre `S ×_S N` is étale over `N`, so it is smooth of the same dimension. -/
theorem smooth_identity_centre {S N : StackOver S₀} {m : ℤ} (hS : IsSeparatedDMFiniteType S)
    (hN : IsSeparatedDMFiniteType N) (hNs : SmoothAlgebraicStackOfDimension N m) (i : StackOver.Hom N S) :
    IsRepresentableWith (HoldsViaSome @Etale) (StackOver.twoFibreProductSnd one(S) i).left ∧
      SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct one(S) i) m := by
  have h1 : IsRepresentableWith (HoldsViaSome @Etale) (one(S)).left :=
    isRepresentableEtale_of_isFiberwiseEquiv (X := S.X) (Y := S.X) _
      (StackInGroupoids.Hom.isFiberwiseEquiv_id S.X)
  have h := isRepresentableWith_fst_of_isTwoCartesian
    (isTwoCartesian_swap (twoFibreProduct_cartesian one(S) i)) h1
  exact ⟨h, smoothAlgebraicStackOfDimension_of_representableEtale _
    ⟨eqToIso (Over.w (StackOver.twoFibreProductSnd one(S) i))⟩ h
    (twoFibreProduct_dmFiniteType hN hS hS i one(S)).1.isAlgebraicStack hNs⟩

/-- **The virtual class over the centre.** Let `b : W ⟶ S` have an obstruction theory, where `S` is smooth and
Deligne–Mumford, and let `N` be a smooth regular closed substack of `S`. The refined Gysin map of `N` sends
the virtual class of `W` over `S` to the virtual class of the inverse image of `N` in `W`, over `N`. -/
theorem exists_centre_class {W S N : StackOver S₀} {s : ℤ} {c r₁ r₀ : ℕ} (hW : IsSeparatedDMFiniteType W)
    (hS : IsSeparatedDMFiniteType S) (hN : IsSeparatedDMFiniteType N)
    (hSs : SmoothAlgebraicStackOfDimension S s) (b : StackOver.Hom W S) (i : StackOver.Hom N S)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (hNs : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct one(S) i) (s - (c : ℤ)))
    (E : RelativePerfectObstructionTheory (X := W.X) (Y := S.X) b.left hW.1 hSs.1)
    (hE : BehrendFantechiConeWitness (E := E) hW hSs b r₁ r₀) :
    ∃ (p' : StackOver.Hom (StackOver.twoFibreProduct run(b,W,S) i) (StackOver.twoFibreProduct one(S) i))
      (e : Iso((StackOver.twoFibreProduct run(b,W,S) i).X, S.X;
        (StackOver.twoFibreProductFst run(b,W,S) i).left.vcomp b.left,
        p'.left.vcomp (StackOver.twoFibreProductFst one(S) i).left))
      (E' : RelativePerfectObstructionTheory (X := (StackOver.twoFibreProduct run(b,W,S) i).X)
        (Y := (StackOver.twoFibreProduct one(S) i).X) p'.left
        (twoFibreProduct_dmFiniteType hN hS hW i run(b,W,S)).1 hNs.1)
      (_ : E.IsBaseChangeCompatible E' (StackOver.twoFibreProductFst run(b,W,S) i).left
        (StackOver.twoFibreProductFst one(S) i).left e)
      (hE' : BehrendFantechiConeWitness (E := E')
        (twoFibreProduct_dmFiniteType hN hS hW i run(b,W,S)) hNs p' r₁ r₀),
      rationalChowReindex (X := (StackOver.twoFibreProduct run(b,W,S) i).X)
        (show s + (r₀ : ℤ) - r₁ - c = (s - c) + r₀ - r₁ by omega)
        (refinedGysin hN hS hW i run(b,W,S) c hi _ (behrendFantechiVirtualClass hW hSs b E hE)) =
        behrendFantechiVirtualClass (twoFibreProduct_dmFiniteType hN hS hW i run(b,W,S)) hNs p' E' hE' := by
  have hW' := twoFibreProduct_dmFiniteType hN hS hW i run(b,W,S)
  let g := StackOver.twoFibreProductFst run(b,W,S) i
  let j := StackOver.twoFibreProductFst one(S) i
  obtain ⟨p', hp', -⟩ := exists_testMap (isTwoCartesian_swap (twoFibreProduct_cartesian one(S) i))
    (isTwoCartesian_swap (twoFibreProduct_cartesian run(b,W,S) i)) b ⟨Iso.refl _⟩
  have cart : IsTwoCartesian g.left p'.left b.left j.left := isTwoCartesian_swap hp'
  obtain ⟨e, he⟩ := cart.exists_lift_isEquivalence
  have het : IsRepresentableWith (HoldsViaSome @Etale)
      (show (StackOver.twoFibreProduct run(b,W,S) i).X.toSchPseudofunctor ⟶
          (twoFibreProductStack b.left j.left).toSchPseudofunctor from
        twoFibreProductLift.{0, 1} b.left j.left g.left p'.left e) :=
    isRepresentableEtale_of_isFiberwiseEquiv (Y := twoFibreProductStack b.left j.left) _
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun T => he (Opposite.op T))
  obtain ⟨at₀⟩ : Nonempty (SmoothAtlas (StackOver.twoFibreProduct one(S) i).X.toSchPseudofunctor) := hNs.1.2
  obtain ⟨E', -, compE, ranks⟩ := E.exists_etaleBaseChange hW'.1 hNs.1 g.left j.left e het
    (.ofSmoothAtlas hW'.1 hNs.1 at₀)
  obtain ⟨hE'⟩ := relativeBehrendFantechiConePresentation hW' hNs p' E'
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hW' hNs p' E'
      (ranks r₁ r₀ hE.geometry.ranks))
  exact ⟨p', e, E', compE, hE', behrendFantechiVirtualClass_regularSpecialization hW hN hS hSs b one(S) i hi
    E hE hNs p' e (exists_square_of_lift_isEquivalence g.left p'.left b.left j.left e he) E' compE hE'⟩

end HodgeAtoms.Stack

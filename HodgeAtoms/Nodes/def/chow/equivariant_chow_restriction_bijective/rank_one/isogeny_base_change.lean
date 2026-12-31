module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.base_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.character_row
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.mixed_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_onto
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_comparison
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))
local notation "split" => Iso.symm (splitTorusOverSpecIso ℂ (ULift (Fin 1)))
local notation "χ₀" => (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))

/-- If flat pullback along the composite of `ρ` and `w` is onto and flat pullback along `ρ` is
one-to-one, then flat pullback along `w` is onto. -/
theorem flatPullback_surjective_of_comp {X Y Z : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (ρ : StackOver.Hom X Y) (w : StackOver.Hom Y Z)
    (τ : StackOver.Hom X Z)
    (i : @Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ρ.left ≫ w.left) τ.left)
    (hρ : IsFlatMorphismDMStacks ρ.left) (dρ : IsPureRelativeDimensionDMStacks ρ.left 0)
    (hw : IsFlatMorphismDMStacks w.left) {D : ℕ} (dw : IsPureRelativeDimensionDMStacks w.left D)
    (hτ : IsFlatMorphismDMStacks τ.left) (dτ : IsPureRelativeDimensionDMStacks τ.left D)
    (inj : ∀ n : ℤ, Function.Injective (rationalChowFlatPullback hX hY ρ hρ 0 dρ n))
    (surj : ∀ n : ℤ, Function.Surjective (rationalChowFlatPullback hX hZ τ hτ D dτ n)) (n : ℤ) :
    Function.Surjective (rationalChowFlatPullback hY hZ w hw D dw n) := by
  obtain ⟨hc, dc, H⟩ := rationalChowFlatPullback_comp_zero hX hY hZ ρ w hρ hw D dρ dw
  intro x
  obtain ⟨z, hz⟩ := surj n (rationalChowReindex (X := X.X) (Int.add_zero (n + (D : ℤ)))
    (rationalChowFlatPullback hX hY ρ hρ 0 dρ (n + (D : ℤ)) x))
  refine ⟨z, inj _ (rationalChowReindex_injective (Int.add_zero (n + (D : ℤ))) ?_)⟩
  rw [← H n z, ← hz]
  exact congrArg (fun f => f z) (dmFlatPullbackIsoInvariance hX hZ _ τ i hc hτ D dc dτ n)

/-- If flat pullbacks along `κ` and `h''` are one-to-one, so is flat pullback along a map
isomorphic to their composite. -/
theorem flatPullback_injective_of_comp {X Y Z : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (ρ : StackOver.Hom X Y) (w : StackOver.Hom Y Z)
    (τ : StackOver.Hom X Z)
    (i : @Iso (X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ρ.left ≫ w.left) τ.left)
    (hρ : IsFlatMorphismDMStacks ρ.left) (dρ : IsPureRelativeDimensionDMStacks ρ.left 0)
    (hw : IsFlatMorphismDMStacks w.left) {D : ℕ} (dw : IsPureRelativeDimensionDMStacks w.left D)
    (hτ : IsFlatMorphismDMStacks τ.left) (dτ : IsPureRelativeDimensionDMStacks τ.left D)
    (inj : ∀ n : ℤ, Function.Injective (rationalChowFlatPullback hX hY ρ hρ 0 dρ n)) (n : ℤ)
    (injw : Function.Injective (rationalChowFlatPullback hY hZ w hw D dw n)) :
    Function.Injective (rationalChowFlatPullback hX hZ τ hτ D dτ n) := by
  obtain ⟨hc, dc, H⟩ := rationalChowFlatPullback_comp_zero hX hY hZ ρ w hρ hw D dρ dw
  intro x y hxy
  rw [← dmFlatPullbackIsoInvariance hX hZ _ τ i hc hτ D dc dτ n] at hxy
  exact injw (inj _ (rationalChowReindex_injective _ ((H n x).symm.trans (hxy.trans (H n y)))))

/-- The line of the generating character, pulled back to a Deligne–Mumford stack over the
classifying stack of the one-dimensional torus, is invertible. -/
theorem isInvertible_characterLine_pullback {Y : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (q : StackInGroupoids.Hom Y (BT).X) :
    TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q
        (torusCharacterLine split χ₀))) :=
  etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hY _ 1
    (stackFiniteLocallyFree_pullback_rank q _ 1 fun x t => torusCharacterLine_rank χ₀ x t))

/-- Let `b` be an isogeny of the one-dimensional torus, `m` the endomorphism of the classifying
stack it induces, and `a` a standard stable pair of positive level `s + 1`. Let `h : V ⟶ M` be the
base change, along a map `qM` from `M` to the classifying stack, of the classifying map of `a`
followed by `m`. Then flat pullback along `h` is onto in every degree. It is one-to-one in degree
`n` as soon as, for every stable pair `c` of level `s + 1`, some base change of the classifying map
of `c` along `qM` has one-to-one flat pullback in degree `n`. -/
theorem isogeny_base_change_flatPullback (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (m : StackOver.Hom BT BT)
    (hm : ∀ (X : AffineEquivariantDMStack ℂ 1)
      (c : X.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj T)
        (stackActionQuotientSliceStack T X.stack X.action).val).action),
      IsTorsorQuotientCoconeEvaluationId T X.stack
        (stackActionQuotientSliceStack T X.stack X.action) X.action c (𝟙 _) →
      IsTwoCartesian (stackActionQuotientChangeGroupMap T b X.stack X.action c).left
        (stackActionQuotientForget T X.stack (X.action.restrictGroup (yonedaGrp.map b))).left
        (stackActionQuotientForget T X.stack X.action).left m.left)
    (s : ℕ) (v d v' d' : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) (hc' : d' - v' < ((s + 1 : ℕ) : ℤ))
    {M V : StackOver S} (hM : IsSeparatedDMFiniteType M) (hV : IsSeparatedDMFiniteType V)
    (qM : StackOver.Hom M BT) (h : StackOver.Hom V M) (hh : IsFlatMorphismDMStacks h.left) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    ∀ (dh : IsPureRelativeDimensionDMStacks h.left a.pair.dimension)
      (uV : StackInGroupoids.Hom V.X (schemeStack a.pair.quotient.left)),
      IsTwoCartesian uV h.left (a.classifying.left.vcomp m.left) qM.left →
      (∀ n : ℤ, Function.Surjective
        (rationalChowFlatPullback hV hM h hh a.pair.dimension dh n)) ∧
      ∀ n : ℤ, (∀ c : EdidinGrahamStablePair (K := ℂ) 1 v' d', c.codim = s + 1 →
          ∃ (V' : StackOver S) (hV' : IsSeparatedDMFiniteType V') (h' : StackOver.Hom V' M)
            (hf : IsFlatMorphismDMStacks h'.left)
            (hd : IsPureRelativeDimensionDMStacks h'.left c.pair.dimension)
            (u' : StackInGroupoids.Hom V'.X (schemeStack c.pair.quotient.left)),
            IsTwoCartesian u' h'.left c.classifying.left qM.left ∧
            Function.Injective (rationalChowFlatPullback hV' hM h' hf c.pair.dimension hd n)) →
        Function.Injective (rationalChowFlatPullback hV hM h hh a.pair.dimension dh n) := by
  intro a dh uV hsq
  obtain ⟨c, g, r, hcod, hdim, ⟨ig⟩, ⟨hgf, hgl, dg, hdg, hgr⟩, hr1, hrf, hrl, dr, hdr, hrr⟩ :=
    exists_rankOne_base_comparison b hb m hm s v d v' d' hc hc'
  refine ⟨?_, fun n hinj => ?_⟩
  · -- the exact rows over `M` and over `V`
    obtain ⟨Sec, σ, t₀, ht₀, row⟩ := exists_characterRow
    let qV : StackOver.Hom V BT :=
      Over.homMk (h.left ≫ qM.left) (by rw [Category.assoc, Over.w qM, Over.w h])
    let LM : StackFiniteLocallyFreeModule M.X :=
      stackFiniteLocallyFree_pullback qM.left (torusCharacterLine split χ₀)
    let LV : StackFiniteLocallyFreeModule V.X :=
      stackFiniteLocallyFree_pullback qV.left (torusCharacterLine split χ₀)
    have iM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale LM) := isInvertible_characterLine_pullback hM.1 qM.left
    have iV : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf V.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale LV) := isInvertible_characterLine_pullback hV.1 qV.left
    obtain ⟨UM, πM, uM, aM, hUM, hπM, dπM, sqM, ⟨jM⟩, rowM⟩ := @row M hM qM iM
    obtain ⟨UV, πV, uV', -, hUV, hπV, dπV, sqV, -, rowV⟩ := @row V hV qV iV
    obtain ⟨w₀, sqw, -⟩ := exists_isTwoCartesian_of_paste sqM (Iso.refl _) sqV
    obtain ⟨cw⟩ := sqw.twoCell
    let πh : StackOver.Hom UV M :=
      Over.homMk (πV.left ≫ h.left) (by rw [Category.assoc, Over.w h, Over.w πV])
    obtain ⟨w, rfl⟩ := exists_stackOver_hom_of_iso w₀ πM πh cw
    obtain ⟨hw, dw⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap sqw) hh dh
    -- the base change of the twisted classifying map along `UM`
    have sqUV := isTwoCartesian_paste_left hsq (isTwoCartesian_swap sqw) rfl rfl
    have sqUV' := isTwoCartesian_of_iso_bottom jM
      (isTwoCartesian_swap (isTwoCartesian_of_iso_bottom ig (isTwoCartesian_swap sqUV)))
    -- the torsors of the two pairs
    have sqa := isTwoCartesian_swap (ht₀ a.pair.torsorObject a.classifying.left a.classifies)
    have sqc := ht₀ c.pair.torsorObject c.classifying.left c.classifies
    have sqP := isTwoCartesian_swap (isTwoCartesian_paste_left sqc
      (isTwoCartesian_swap (schemePullbackIsTwoCartesian
        (IsPullback.of_hasPullback g.left c.pair.torsorObject.π.left))) rfl rfl)
    let q' : StackOver.Hom UM BT :=
      Over.homMk (πM.left ≫ qM.left) (by rw [Category.assoc, Over.w qM, Over.w πM])
    have sqW : IsTwoCartesian (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q'.left a.classifying.left)
        (a.toQuotient q').left a.classifying.left (aM.vcomp t₀) := by
      rw [EdidinGrahamStablePair.toQuotient_def]
      exact isTwoCartesian_of_iso_bottom jM (isTwoCartesian_swap
        (stackTwoFibreProductCartesianCell_isTwoCartesian q'.left a.classifying.left))
    have hro : r ≫ pullback.snd g.left c.pair.torsorObject.π.left ≫ c.pair.torsorObject.E.hom =
        a.pair.torsorObject.E.hom := by
      rw [← Over.w c.pair.torsorObject.π, ← pullback.condition_assoc, ← Category.assoc, hr1,
        Over.w g, Over.w a.pair.torsorObject.π]
    have hr : (schemeStackMap r).vcomp
        ((schemeStackMap (pullback.snd g.left c.pair.torsorObject.π.left)).vcomp
          (schemeStackMap c.pair.torsorObject.E.hom)) =
        schemeStackMap a.pair.torsorObject.E.hom :=
      (congrArg (fun z => (schemeStackMap r).vcomp z) (schemeStackMap_comp_eq _ _).symm).trans
        ((schemeStackMap_comp_eq _ _).symm.trans (congrArg schemeStackMap hro))
    obtain ⟨ρ₀, w₂, w₁, sqρ, ⟨iρ⟩⟩ :=
      exists_torsor_comparison_square sqUV' sqP sqW sqa (schemeStackMap r) (eqToIso hr)
    obtain ⟨ρ, rfl⟩ := exists_stackOver_hom_of_iso ρ₀ w (a.toQuotient q') iρ
    have hW := mixed_isSeparatedDMFiniteType hUM q' a
    obtain ⟨hρ, dρ, injρ⟩ :=
      flatPullback_injective_of_finiteLocallyFree_square hW hUV ρ r hdr hrr w₂ w₁ sqρ
    obtain ⟨hτ, dτ, surjτ, -⟩ := mixed_toQuotient_flatPullback hUM q' a hW
    have surjw := flatPullback_surjective_of_comp hW hUV hUM ρ w (a.toQuotient q') iρ hρ dρ hw dw
      hτ dτ injρ surjτ
    have reM : ∀ n : ℤ, Function.Surjective (rationalChowFlatPullback hUM hM πM hπM 1 dπM n) := by
      intro n
      obtain ⟨n, rfl⟩ : ∃ k : ℤ, n = k - 1 := ⟨n + 1, by omega⟩
      exact (rowM n).1
    exact flatPullback_surjective_of_row hM hV hUM hUV h hh a.pair.dimension dh πM hπM dπM πV hπV
      dπV w hw dw cw reM surjw
      (fun n => firstChernChowOperation M hM (stackFiniteLocallyFree_toEtale LM) n)
      (fun n => firstChernChowOperation V hV (stackFiniteLocallyFree_toEtale LV) n)
      (fun k y => (rationalChowReindex_rfl _).symm.trans
        (firstChernChowOperation_flatPullback_reindex hV hM h hh a.pair.dimension dh LM LV
          ⟨stackFiniteLocallyFree_toEtaleIso_of_carrierIso
            (stackFiniteLocallyFree_pullbackCompIso h.left qM.left _)⟩ rfl (by omega) y))
      (fun n x hx => ((rowV n).2 x).mp hx)
  · obtain ⟨V', hV', h', hf, hd, u', sq', inj'⟩ := hinj c hcod
    obtain ⟨κ₀, sqκ, ⟨iκ⟩⟩ :=
      exists_isTwoCartesian_of_paste (isTwoCartesian_swap sq') ig.symm (isTwoCartesian_swap hsq)
    obtain ⟨κ, rfl⟩ := exists_stackOver_hom_of_iso κ₀ h' h iκ
    obtain ⟨hκ, dκ, injκ⟩ := flatPullback_injective_of_finiteLocallyFree_square hV hV' κ g.left
      hdg hgr uV u' (isTwoCartesian_swap sqκ)
    have main : ∀ (D : ℕ) (e : c.pair.dimension = D)
        (dh : IsPureRelativeDimensionDMStacks h.left D),
        Function.Injective (rationalChowFlatPullback hV hM h hh D dh n) := by
      rintro _ rfl dh
      exact flatPullback_injective_of_comp hV hV' hM κ h' h iκ hκ dκ hf hd hh dh injκ n inj'
    exact main _ hdim dh

end HodgeAtoms.Stack

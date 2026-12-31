module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_divisor.first_chern_on_integral
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace_mixed_bundle
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.punctured_line_exact
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed_immersion
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_total_space_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 (Spec (CommRingCat.of ℂ))))
local notation "split" => Iso.symm (splitTorusOverSpecIso ℂ (ULift (Fin 1)))
local notation "Pt" => equivariantChowPoint (k := ℂ) 1

/-- For a map `q` from a stack `Y` to the classifying stack of the torus, the projection of the
quotient of the trivially acted-on point, pulled back along `q`, is an equivalence onto `Y`. -/
theorem isFiberwiseEquiv_mixedPoint_snd {Y : StackOver S} (q : StackOver.Hom Y BT) :
    (StackOver.twoFibreProductSnd
      (stackActionQuotientForget T (Pt).stack (Pt).action) q).left.IsFiberwiseEquiv := by
  have ha : IsAffineHom (T).X.hom := splitTorus_isAffineHom 1
  have hf : Flat (T).X.hom := splitTorus_flat 1
  have hp : LocallyOfFinitePresentation (T).X.hom := splitTorus_locallyOfFinitePresentation 1
  obtain ⟨-, hPA, -⟩ := Classical.choose_spec (equivariantChowPoint_exists (k := ℂ) 1)
  exact isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom
    (isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian
      (stackActionQuotientForget T (Pt).stack (Pt).action).left q.left))
    (stackActionQuotientForget_point_isFiberwiseEquiv T (Pt).stack (Pt).action hPA)

/-- Let `Z` be the closed image of the zero section in the quotient of the line on which the torus
acts by the character `χ`, and let `q` be a map from a stack `Y` to the classifying stack. The base
change `U` of the complement of `Z` along `q` is the complement of the zero section in the total
space `V` of the character line on `Y`. So flat pullback from `Y` to `U` is onto, and its kernel is
the image of the first Chern class of that line. -/
theorem exists_characterRow_of_zero
    (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{0} (Fin 1)))) :
    let L := equivariantChowCharacterTotSpace Pt χ
    let QL := stackActionQuotient T L.stack L.action
    let zero := (stackActionQuotientMap T (Pt).stack L.stack (Pt).action L.action
      (equivariantChowCharacterTotSpaceZero Pt χ)).left
    ∀ (Z : ClosedSubstack QL.X)
      (_ : ∀ (W : Scheme.{0}) (x : QL.X.toSchPseudofunctor.obj ⟨op W⟩),
        Z.objects.prop ⟨op W⟩ x ↔
          ∃ y : (stackActionQuotient T (Pt).stack (Pt).action).X.toSchPseudofunctor.obj ⟨op W⟩,
            Nonempty ((zero.app ⟨op W⟩).toFunctor.obj y ≅ x))
      (Y : StackOver S) (hY : IsSeparatedDMFiniteType Y) (q : StackOver.Hom Y BT)
      [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback q.left
          (torusCharacterLine split χ)))],
      ∃ (V U : StackOver S) (_ : IsSeparatedDMFiniteType V) (v : StackOver.Hom U V)
        (m : StackInGroupoids.Hom V.X QL.X) (π : StackOver.Hom U Y)
        (u : StackInGroupoids.Hom U.X (Z.openComplement QL).1.X)
        (hU : IsSeparatedDMFiniteType U) (hπ : IsFlatMorphismDMStacks π.left)
        (dπ : IsPureRelativeDimensionDMStacks π.left 1),
        Nonempty (@Iso (U.X.toSchPseudofunctor ⟶ QL.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          (u.vcomp (Z.openComplement QL).2.left) (v.left.vcomp m)) ∧
        IsTwoCartesian u π.left ((Z.openComplement QL).2.left.vcomp
          (stackActionQuotientForget T L.stack L.action).left) q.left ∧
        ∀ n : ℤ, Function.Surjective (rationalChowFlatPullback hU hY π hπ 1 dπ (n - 1)) ∧
          ∀ x : rationalChowGroup Y.X (n - 1),
            rationalChowFlatPullback hU hY π hπ 1 dπ (n - 1) x = 0 ↔
              ∃ y : rationalChowGroup Y.X n,
                firstChernChowOperation Y hY (stackFiniteLocallyFree_toEtale
                  (stackFiniteLocallyFree_pullback q.left (torusCharacterLine split χ))) n y =
                  x := by
  intro L QL zero Z hZ Y hY q hN
  have ha : IsAffineHom (T).X.hom := splitTorus_isAffineHom 1
  have hf : Flat (T).X.hom := splitTorus_flat 1
  have hp : LocallyOfFinitePresentation (T).X.hom := splitTorus_locallyOfFinitePresentation 1
  let QP := stackActionQuotient T (Pt).stack (Pt).action
  let zQ : StackOver.Hom QP QL := stackActionQuotientMap T (Pt).stack L.stack (Pt).action L.action
    (equivariantChowCharacterTotSpaceZero Pt χ)
  let fP := stackActionQuotientForget T (Pt).stack (Pt).action
  let fL := stackActionQuotientForget T L.stack L.action
  let MX := StackOver.twoFibreProduct fP q
  let ML := StackOver.twoFibreProduct fL q
  let nX : StackOver.Hom MX Y := StackOver.twoFibreProductSnd fP q
  let nL : StackOver.Hom ML Y := StackOver.twoFibreProductSnd fL q
  let gX : StackInGroupoids.Hom MX.X QP.X :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} fP.left q.left
  let gL : StackInGroupoids.Hom ML.X QL.X :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} fL.left q.left
  have hnX : nX.left.IsFiberwiseEquiv := isFiberwiseEquiv_mixedPoint_snd q
  obtain ⟨nX', hnX', -, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv nX hnX
  have hMX : IsSeparatedDMFiniteType MX := isSeparatedDMFiniteType_of_isFiberwiseEquiv nX' hnX' hY
  let mP : StackOver.Hom ML MX := stackActionMixedQuotientMapAlong T L.stack L.action q
    (Pt).stack (Pt).action (equivariantChowCharacterTotSpaceProj Pt χ)
  let mS : StackOver.Hom MX ML := stackActionMixedQuotientMapAlong T (Pt).stack (Pt).action q
    L.stack L.action (equivariantChowCharacterTotSpaceZero Pt χ)
  let E := stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst fP q).left
    (stackFiniteLocallyFree_pullback fP.left (torusCharacterLine split χ))
  have hrank : ∀ (x : MX.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank _ _ 1
      (stackFiniteLocallyFree_pullback_rank _ _ 1 (torusCharacterLine_rank χ))
  have hE : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf MX.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale E) :=
    etaleModuleHasRank_one_isInvertible _ (stackFiniteLocallyFree_toEtale_hasRank hMX.1 E 1 hrank)
  obtain ⟨bundle, φ, hφ, ⟨c₁⟩, ⟨c₂⟩⟩ := exists_mixedQuotient_characterTotSpace_bundle Pt χ q hMX.1
  let V : StackOver S := bundleTotalSpace hMX.1 bundle
  have hV : IsSeparatedDMFiniteType V := bundleTotalSpace_stackProperties MX hMX 1 E bundle
  let s : StackOver.Hom MX V := vectorBundleZeroSectionOver MX hMX.1 E bundle
  have hs : s.left = bundle.zero := vectorBundleZeroSectionOver_left MX hMX.1 E bundle
  obtain ⟨Z₀, e₀, he₀, hc₀, hZ₀⟩ := closedSubstack_of_stackClosedImmersion s
    (vectorBundleZeroSectionOver_isClosedImmersion MX hMX.1 1 E bundle)
  obtain ⟨ψ, hψ, ⟨c₃⟩, ⟨c₄⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv φ hφ
  let m : StackOver.Hom V QL := Over.homMk (ψ.left ≫ (StackOver.twoFibreProductFst fL q).left)
    (by rw [Category.assoc, Over.w (StackOver.twoFibreProductFst fL q), Over.w ψ])
  -- the zero sections of the line on `Y` and of the quotient line correspond
  have sq₁ : IsTwoCartesian gX mS.left zQ.left gL :=
    isTwoCartesian_swap (stackActionMixedQuotientMapAlong_isTwoCartesian T (Pt).stack (Pt).action q
      L.stack L.action (equivariantChowCharacterTotSpaceZero Pt χ))
  let idX : StackInGroupoids.Hom MX.X MX.X := Pseudofunctor.StrongTrans.id MX.X.toSchPseudofunctor
  have hid : idX.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro W
    exact Functor.IsEquivalence.mk' (𝟭 _) (Iso.refl _) (Iso.refl _)
  have c₅ : @Iso (MX.X.toSchPseudofunctor ⟶ ML.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (idX.vcomp mS.left) (s.left.vcomp ψ.left) := by
    rw [hs]
    exact Bicategory.leftUnitor (B := SchPseudofunctor.{0}) mS.left ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) mS.left).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) mS.left c₄.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) mS.left φ.left ψ.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₂ ψ.left
  have sq₂ : IsTwoCartesian idX s.left mS.left ψ.left :=
    isTwoCartesian_of_isFiberwiseEquiv hid hψ c₅.hom.as (fun W =>
      (congrArg (@IsIso _ _ _ _) (Pseudofunctor.StrongTrans.isoApp_hom c₅ W)).mp
        (Pseudofunctor.StrongTrans.isoApp c₅ W).isIso_hom)
  obtain ⟨mU, hmU⟩ := exists_openComplement_square s zQ m (idX.vcomp gX)
    (isTwoCartesian_paste_left sq₁ sq₂ rfl rfl) Z Z₀ hZ hZ₀
  let jV : StackOver.Hom (Z₀.openComplement V).1 V := (Z₀.openComplement V).2
  -- the exact row over the quotient of the point
  obtain ⟨hU, hπ₁, dπ₁, row⟩ := puncturedLineBundle_flatPullback_surjective_and_ker MX hMX E hrank
    bundle Z₀ ⟨e₀, he₀, ⟨eqToIso (congrArg CommaMorphism.left hc₀)⟩⟩
  obtain ⟨cX⟩ := (stackTwoFibreProductCartesianCell_isTwoCartesian fP.left q.left).twoCell
  have isoN : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback nX.left
      (stackFiniteLocallyFree_pullback q.left (torusCharacterLine split χ))) ≅
      stackFiniteLocallyFree_toEtale E) := by
    obtain ⟨i₁⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso nX.left q.left
      (nX.left.vcomp q.left) (Iso.refl _) (torusCharacterLine split χ)
    obtain ⟨i₂⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
      (StackOver.twoFibreProductFst fP q).left fP.left (nX.left.vcomp q.left) cX
      (torusCharacterLine split χ)
    exact stackFiniteLocallyFree_toEtale_nonempty_iso (i₁ ≪≫ i₂.symm)
  obtain ⟨hπ, dπ, hrow⟩ := flatPullback_row_of_equiv hU hMX hY _ hπ₁ dπ₁ nX hnX E
    (stackFiniteLocallyFree_pullback q.left (torusCharacterLine split χ)) isoN row
  -- the complement as a base change over `Y`
  let p : StackInGroupoids.Hom V.X MX.X := bundle.proj
  obtain ⟨cP⟩ : Nonempty (@Iso (V.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ψ.left.vcomp nL.left) (p.vcomp nX.left)) := by
    obtain ⟨w, hw⟩ := stackActionMixedQuotientMapAlong_snd T L.stack L.action q
      (Pt).stack (Pt).action (equivariantChowCharacterTotSpaceProj Pt χ)
    obtain ⟨cN⟩ := nonempty_iso_of_modification_isIso w hw
    exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ψ.left cN.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) ψ.left mP.left nX.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ψ.left c₁.symm ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) ψ.left φ.left p).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₃ p ≪≫
          Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p) nX.left⟩
  have sq₃ : IsTwoCartesian (jV.left.vcomp (ψ.left.vcomp nL.left)) mU.left q.left
      ((Z.openComplement QL).2.left.vcomp fL.left) :=
    isTwoCartesian_paste_left (isTwoCartesian_swap (isTwoCartesian_vcomp_fiberwiseEquiv hψ
      (stackTwoFibreProductCartesianCell_isTwoCartesian fL.left q.left)))
      (isTwoCartesian_swap hmU) rfl rfl
  have sq₄ := isTwoCartesian_of_iso_top_bot
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) jV.left cP ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) jV.left p nX.left).symm)
    (Iso.refl _) sq₃
  exact ⟨V, (Z₀.openComplement V).1, hV, jV, m.left, _, mU.left, hU, hπ, dπ, hmU.twoCell,
    isTwoCartesian_swap sq₄, hrow⟩

end HodgeAtoms.Stack

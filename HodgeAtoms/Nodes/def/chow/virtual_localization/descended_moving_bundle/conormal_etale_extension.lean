module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_compare_paths
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_etale_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.smooth_cotangent_tor
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_local_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_cover_refinement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.test_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import StacksFrontier.AlgebraicGeometry.Descent.DescentDataReindex
import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.conormal_chart_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

/-!
# Conormal surjections from étale charts
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

/-- The value pulled back along a factorisation through an étale chart is independent of the
factorisation: the two pullbacks to the chart agree. -/
theorem exists_stackConormalSurjection_of_etale_indep {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} (hX : IsDeligneMumford X) (hf : Stack.IsClosedImmersion f) (N : StackFiniteLocallyFreeModule F)
    (q : ∀ A : ClosedBaseChangeChart f, IsRepresentableWith (HoldsViaSome @Etale) A.t →
      ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (natural : ∀ (B A : ClosedBaseChangeChart f) (hB : IsRepresentableWith (HoldsViaSome @Etale) B.t) (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t) (a : B.u ⟶ A.u)
        (b : schemePointObject B.t ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b)
        (sq : IsPullback B.immersion a.base b.base A.immersion),
        (Scheme.Modules.pullback a.base).map (q A hA) ≫ conormalCartesianMap sq =
          (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
            (stackFiniteLocallyFree_trans N a)).hom ≫ q B hB) :
  ∀ (A : ClosedBaseChangeChart f) (C₁ C₂ : ClosedBaseChangeChart f)
      (h₁ : IsRepresentableWith (HoldsViaSome @Etale) C₁.t)
      (h₂ : IsRepresentableWith (HoldsViaSome @Etale) C₂.t)
      (a₁ : A.u ⟶ C₁.u) (b₁ : schemePointObject A.t ⟶ schemePointObject C₁.t)
      (e₁ : (Pseudofunctor.CoGrothendieck.map f).map a₁ ≫ C₁.arrow = A.arrow ≫ b₁)
      (sq₁ : IsPullback A.immersion a₁.base b₁.base C₁.immersion)
      (a₂ : A.u ⟶ C₂.u) (b₂ : schemePointObject A.t ⟶ schemePointObject C₂.t)
      (e₂ : (Pseudofunctor.CoGrothendieck.map f).map a₂ ≫ C₂.arrow = A.arrow ≫ b₂)
      (sq₂ : IsPullback A.immersion a₂.base b₂.base C₂.immersion),
      (dualPullbackIsoOfIso a₁.base (N.pullback C₁.u) (N.pullback A.u)
          (stackFiniteLocallyFree_trans N a₁)).inv ≫
        (Scheme.Modules.pullback a₁.base).map (q C₁ h₁) ≫ conormalCartesianMap sq₁ =
      (dualPullbackIsoOfIso a₂.base (N.pullback C₂.u) (N.pullback A.u)
          (stackFiniteLocallyFree_trans N a₂)).inv ≫
        (Scheme.Modules.pullback a₂.base).map (q C₂ h₂) ≫ conormalCartesianMap sq₂ := by
  intro A C₁ C₂ h₁ h₂ a₁ b₁ e₁ sq₁ a₂ b₂ e₂ sq₂
  obtain ⟨D, B, l, r, v, w, hd, hv, hs, el, er⟩ :=
    exists_common_etale_chart_arrows hX hf A C₁ C₂ h₁ h₂ b₁ b₂
  obtain ⟨u, eu, _⟩ := exists_chartMap_of_pointMap (B := B) (A := A) v
  obtain ⟨t, et, _⟩ := exists_chartMap_of_pointMap (B := B) (A := D) w
  obtain ⟨d, ed, _⟩ := exists_chartMap_of_pointMap (B := D) (A := C₁) l
  obtain ⟨d', ed', _⟩ := exists_chartMap_of_pointMap (B := D) (A := C₂) r
  have su := isPullback_chartMap (B := B) (A := A) eu
  have st := isPullback_chartMap (B := B) (A := D) et
  have sd := isPullback_chartMap (B := D) (A := C₁) ed
  have sd' := isPullback_chartMap (B := D) (A := C₂) ed'
  have h := (conormal_compare_paths N (B := B) (A := A) (D := D) (C := C₁)
    eu su et st e₁ sq₁ ed sd el _ _ (natural D C₁ hd h₁ d l ed sd)).trans
    (conormal_compare_paths N (B := B) (A := A) (D := D) (C := C₂)
    eu su et st e₂ sq₂ ed' sd' er _ _ (natural D C₂ hd h₂ d' r ed' sd')).symm
  haveI : Smooth v.base := inferInstance
  obtain ⟨hu, hsu⟩ := smooth_surjective_snd_of_isPullback su
  haveI : IsIso (conormalCartesianMap su) := relativeAmbientDifferenceFlatConormalIso su
  haveI : (N.pullback A.u).dual.obj.IsQuasicoherent := inferInstance
  haveI : A.immersion.conormal.obj.IsQuasicoherent := A.immersion.conormal.property
  apply pullback_map_injective_of_fpqc_singleton u.base (sieve_ofArrows_singleton_mem_fpqc_of_smooth _)
  exact (cancel_mono (conormalCartesianMap su)).mp ((cancel_epi
    (dualPullbackIsoOfIso u.base (N.pullback A.u) (N.pullback B.u)
      (stackFiniteLocallyFree_trans N u)).inv).mp h)

/-- A natural family of surjections from the dual of `N` to the conormal sheaves of a closed immersion
into a Deligne–Mumford stack, on the closed base changes along étale maps from schemes, extends to all
smooth charts. -/
theorem exists_stackConormalSurjection_of_etale {F X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) {f : StackInGroupoids.Hom F X} (hf : Stack.IsClosedImmersion f)
    (N : StackFiniteLocallyFreeModule F)
    (q : ∀ A : ClosedBaseChangeChart f, IsRepresentableWith (HoldsViaSome @Etale) A.t →
      ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (epi : ∀ A hA, Epi (q A hA))
    (natural : ∀ (B A : ClosedBaseChangeChart f) (hB : IsRepresentableWith (HoldsViaSome @Etale) B.t) (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t) (a : B.u ⟶ A.u)
        (b : schemePointObject B.t ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b)
        (sq : IsPullback B.immersion a.base b.base A.immersion),
        (Scheme.Modules.pullback a.base).map (q A hA) ≫ conormalCartesianMap sq =
          (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
            (stackFiniteLocallyFree_trans N a)).hom ≫ q B hB) :
    ∃ Q : StackConormalSurjection f N, ∀ (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A.t), Q.map A hA' = q A hA := by
  have indep := exists_stackConormalSurjection_of_etale_indep hX hf N q natural
  -- The good charts and their values.
  have hex : ∀ (A : ClosedBaseChangeChart f)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) A.t ∧
        ∃ (C : ClosedBaseChangeChart f) (hC : IsRepresentableWith (HoldsViaSome @Etale) C.t)
          (a : A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t),
          (Pseudofunctor.CoGrothendieck.map f).map a ≫ C.arrow = A.arrow ≫ b ∧
          IsPullback A.immersion a.base b.base C.immersion),
      ∃ v : (N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj,
        ∀ (C : ClosedBaseChangeChart f) (hC : IsRepresentableWith (HoldsViaSome @Etale) C.t)
          (a : A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
          (e : (Pseudofunctor.CoGrothendieck.map f).map a ≫ C.arrow = A.arrow ≫ b)
          (sq : IsPullback A.immersion a.base b.base C.immersion),
          v = (dualPullbackIsoOfIso a.base (N.pullback C.u) (N.pullback A.u)
              (stackFiniteLocallyFree_trans N a)).inv ≫
            (Scheme.Modules.pullback a.base).map (q C hC) ≫ conormalCartesianMap sq := by
    rintro A ⟨-, C, hC, a, b, e, sq⟩
    exact ⟨_, fun C' hC' a' b' e' sq' => indep A C C' hC hC' a b e sq a' b' e' sq'⟩
  have key := exists_stackConormalSurjection_of_local hf N
    (fun A => IsRepresentableWith (HoldsViaSome @Smooth) A.t ∧
      ∃ (C : ClosedBaseChangeChart f) (hC : IsRepresentableWith (HoldsViaSome @Etale) C.t)
        (a : A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t),
        (Pseudofunctor.CoGrothendieck.map f).map a ≫ C.arrow = A.arrow ≫ b ∧
        IsPullback A.immersion a.base b.base C.immersion)
    (fun A hA => hA.1) ?pull ?cover (fun A hA => Classical.choose (hex A hA)) ?epi ?nat
  case pull =>
    intro B A hA b hb
    obtain ⟨hsA, C, hC, aA, bA, eA, sqA⟩ := hA
    obtain ⟨a, ha, -⟩ := (terminal_arrow_iff C.arrow).mp C.cartesian B.u (B.arrow ≫ (b ≫ bA))
    refine ⟨?_, C, hC, a, b ≫ bA, ha, ?_⟩
    · obtain ⟨isoB⟩ := nonempty_iso_of_schemePointObject_arrow B.t A.t b b.base rfl
      haveI : Smooth b.base := hb
      have hcomp : IsRepresentableWith (HoldsViaSome @Smooth)
          ((schemeStackMap b.base).vcomp A.t) :=
        compositionRepresentableSmooth _ _ (schemeStackMap_representableSmooth b.base) hsA
      exact isRepresentableWith_of_iso isoB hcomp
    · exact (isPullback_of_terminal_arrows C.arrow C.cartesian B.arrow B.cartesian
        _ a ha.symm).flip
  case cover =>
    intro A hsA
    obtain ⟨U, p, hpE, hpS⟩ := hX.exists_etale_atlas
    obtain ⟨W, q, hqE, hqS, hlift⟩ :=
      exists_etale_test_lift p hpE hpS (schemePointObject A.t).fiber
    obtain ⟨v, ⟨isoW⟩⟩ := hlift (𝟙 W)
    obtain ⟨m, _⟩ := exists_schemeStack_arrow v (𝟙 U) v (Category.comp_id _)
    let x : X.toSchPseudofunctor.CoGrothendieck := (CoGrothendieck.map p).obj
      ⟨W, show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨v⟩⟩⟩
    rw [schemePt_eq_mk] at isoW
    let e : x ⟶ schemePointObject A.t := ⟨𝟙 W ≫ q, isoW.hom⟩
    obtain ⟨s, _, n, _, hn, _, _⟩ := exists_schemePointObject_of_point x
    obtain ⟨uB, cB, hc, ht⟩ := exists_terminal_arrow_of_isClosedImmersion hf s
    let B : ClosedBaseChangeChart f := ⟨_, s, uB, cB, hc, ht⟩
    let bB : schemePointObject B.t ⟶ schemePointObject A.t := n ≫ e
    have hb : (show W ⟶ A.T from bB.base) = q := by
      change (show W ⟶ W from n.base) ≫ 𝟙 W ≫ q = q
      change (show W ⟶ W from n.base) = 𝟙 W at hn
      rw [hn, Category.id_comp, Category.id_comp]
    obtain ⟨uE, cE, hEcl, hEterm⟩ := exists_terminal_arrow_of_isClosedImmersion hf p
    let E : ClosedBaseChangeChart f := ⟨U, p, uE, cE, hEcl, hEterm⟩
    let bBE : schemePointObject B.t ⟶ schemePointObject E.t := n ≫ (CoGrothendieck.map p).map m
    obtain ⟨aBE, haBE, _⟩ := (terminal_arrow_iff E.arrow).mp E.cartesian B.u (B.arrow ≫ bBE)
    refine ⟨B, ⟨?_, E, hpE, aBE, bBE, haBE, ?_⟩, bB, ?_, ?_⟩
    · obtain ⟨isoB⟩ := nonempty_iso_of_schemePointObject_arrow B.t A.t bB q hb
      exact isRepresentableWith_of_iso isoB (compositionRepresentableEtaleSmooth _ _
        (schemeStackMap_representableEtale q) hsA)
    · exact (isPullback_of_terminal_arrows E.arrow E.cartesian B.arrow B.cartesian
        _ aBE haBE.symm).flip
    · exact (congrArg Smooth hb).mpr inferInstance
    · exact (congrArg Surjective hb).mpr hqS
  case epi =>
    intro A hA
    obtain ⟨hsm, C, hC, a, b, e, sq⟩ := hA
    have hspec := Classical.choose_spec (hex A ⟨hsm, C, hC, a, b, e, sq⟩) C hC a b e sq
    rw [hspec]
    haveI : Epi (q C hC) := epi C hC
    haveI : Epi (conormalCartesianMap sq) := conormalCartesianMap_epi sq
    infer_instance
  case nat =>
    intro B A hB hA a b e sq
    obtain ⟨hsmA, C, hC, aA, bA, eA, sqA⟩ := hA
    have eBC : (Pseudofunctor.CoGrothendieck.map f).map (a ≫ aA) ≫ C.arrow =
        B.arrow ≫ (b ≫ bA) := by
      calc (Pseudofunctor.CoGrothendieck.map f).map (a ≫ aA) ≫ C.arrow
          = (Pseudofunctor.CoGrothendieck.map f).map a ≫
              ((Pseudofunctor.CoGrothendieck.map f).map aA ≫ C.arrow) := by
            rw [Functor.map_comp, Category.assoc]
        _ = (Pseudofunctor.CoGrothendieck.map f).map a ≫ (A.arrow ≫ bA) := by
            rw [eA]
        _ = ((Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow) ≫ bA := by
            rw [Category.assoc]
        _ = (B.arrow ≫ b) ≫ bA := by rw [e]
        _ = B.arrow ≫ (b ≫ bA) := by rw [Category.assoc]
    have sqBC : IsPullback B.immersion (a ≫ aA).base (b ≫ bA).base C.immersion :=
      (isPullback_of_terminal_arrows C.arrow C.cartesian B.arrow B.cartesian _ _ eBC.symm).flip
    have hspecA := Classical.choose_spec (hex A ⟨hsmA, C, hC, aA, bA, eA, sqA⟩) C hC aA bA eA sqA
    have hspecB := Classical.choose_spec (hex B hB) C hC (a ≫ aA) (b ≫ bA) eBC sqBC
    rw [hspecA, hspecB]
    have hcomp := dual_to_conormal_pullback_comp N a aA sqA sq (a ≫ aA) rfl
      (show (b ≫ bA).base = b.base ≫ bA.base from rfl) sqBC (q C hC)
    refine (cancel_epi (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
      (stackFiniteLocallyFree_trans N a)).inv).mp ?_
    rw [hcomp, Iso.inv_hom_id_assoc]
  obtain ⟨Q, hQ⟩ := key
  refine ⟨Q, ?_⟩
  intro A hA hA'
  have heq : (Pseudofunctor.CoGrothendieck.map f).map (𝟙 A.u) ≫ A.arrow =
      A.arrow ≫ 𝟙 (schemePointObject A.t) := by simp
  have hsq : IsPullback A.immersion
      (Pseudofunctor.CoGrothendieck.Hom.base (𝟙 A.u))
      (Pseudofunctor.CoGrothendieck.Hom.base (𝟙 (schemePointObject A.t)))
      A.immersion := by
    exact IsPullback.of_id_snd
  have hgood : IsRepresentableWith (HoldsViaSome @Smooth) A.t ∧
      ∃ (C : ClosedBaseChangeChart f) (hC : IsRepresentableWith (HoldsViaSome @Etale) C.t)
        (a : A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t),
        (Pseudofunctor.CoGrothendieck.map f).map a ≫ C.arrow = A.arrow ≫ b ∧
        IsPullback A.immersion a.base b.base C.immersion :=
    ⟨hA', A, hA, 𝟙 A.u, 𝟙 (schemePointObject A.t), heq, hsq⟩
  have hspec := Classical.choose_spec (hex A hgood) A hA (𝟙 A.u)
    (𝟙 (schemePointObject A.t)) heq hsq
  have hexpr : (dualPullbackIsoOfIso
        (Pseudofunctor.CoGrothendieck.Hom.base (𝟙 A.u)) (N.pullback A.u) (N.pullback A.u)
        (stackFiniteLocallyFree_trans N (𝟙 A.u))).inv ≫
      (Scheme.Modules.pullback (Pseudofunctor.CoGrothendieck.Hom.base (𝟙 A.u))).map
        (q A hA) ≫ conormalCartesianMap hsq = q A hA := by
    rw [natural A A hA hA (𝟙 _) (𝟙 _) heq hsq, Iso.inv_hom_id_assoc]
  calc Q.map A hA' = Classical.choose (hex A hgood) := hQ A hgood
    _ = (dualPullbackIsoOfIso (Pseudofunctor.CoGrothendieck.Hom.base (𝟙 A.u))
        (N.pullback A.u) (N.pullback A.u)
        (stackFiniteLocallyFree_trans N (𝟙 A.u))).inv ≫
      (Scheme.Modules.pullback (Pseudofunctor.CoGrothendieck.Hom.base (𝟙 A.u))).map
        (q A hA) ≫ conormalCartesianMap hsq := hspec
    _ = q A hA := hexpr

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.test_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- A property of smooth closed base change charts which pulls back along chart arrows and
descends along étale covers can be tested on affine étale targets. -/
theorem closedChart_induction {P Z : StackInGroupoids.{u}} {j : StackInGroupoids.Hom P Z}
    (hZ : IsDeligneMumford Z) (hj : Stack.IsClosedImmersion j)
    (R : ∀ A : ClosedBaseChangeChart j, IsRepresentableWith (HoldsViaSome @Smooth) A.t → Prop)
    (test : ∀ (A : ClosedBaseChangeChart j), IsAffine A.T →
      IsRepresentableWith (HoldsViaSome @Etale) A.t → ∀ hA, R A hA)
    (pull : ∀ (B A : ClosedBaseChangeChart j) (hB hA)
      (a : B.u ⟶ A.u) (b : schemePointObject B.t ⟶ schemePointObject A.t),
      (CoGrothendieck.map j).map a ≫ A.arrow = B.arrow ≫ b →
      IsPullback B.immersion a.base b.base A.immersion → R A hA → R B hB)
    (desc : ∀ (A : ClosedBaseChangeChart j) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      (∀ x : A.u.base, ∃ (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : B.u ⟶ A.u) (b : schemePointObject B.t ⟶ schemePointObject A.t),
        (CoGrothendieck.map j).map a ≫ A.arrow = B.arrow ≫ b ∧
        IsPullback B.immersion a.base b.base A.immersion ∧
        Flat a.base ∧ Flat b.base ∧ (∃ y : B.u.base, a.base y = x) ∧ R B hB) → R A hA)
    (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t) :
    R D hD := by
  have localize : ∀ (A : ClosedBaseChangeChart j) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      (∀ x : A.T, ∃ (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (b : schemePointObject B.t ⟶ schemePointObject A.t),
        Etale b.base ∧ (∃ y : B.T, b.base y = x) ∧ R B hB) → R A hA := by
    intro A hA H
    apply desc A hA
    intro x
    obtain ⟨B, hB, b, hb, ⟨y, hy⟩, h⟩ := H (A.immersion x)
    obtain ⟨a, ha, -⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian B.u (B.arrow ≫ b)
    have sq : IsPullback B.immersion a.base b.base A.immersion :=
      (isPullback_of_terminal_arrows A.arrow A.cartesian B.arrow B.cartesian b a ha.symm).flip
    obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback sq y x hy
    have hf : Flat b.base := inferInstance
    exact ⟨B, hB, a, b, ha, sq, MorphismProperty.of_isPullback (P := @Flat) sq hf, hf, ⟨z, hz⟩, h⟩
  obtain ⟨U, p, hp, hs⟩ := hZ.exists_etale_atlas
  obtain ⟨u, c, hc, ht⟩ := exists_terminal_arrow_of_isClosedImmersion hj p
  let A : ClosedBaseChangeChart j := ⟨U, p, u, c, hc, ht⟩
  have hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t := by
    refine ⟨hp.1, hp.2.1, fun T t => ?_⟩
    obtain ⟨r, π, hπ⟩ := hp.2.2 T t
    exact ⟨r, π, inferInstance⟩
  have hRA : R A hA := by
    apply localize A hA
    intro x
    obtain ⟨_, ⟨V₀, hV, rfl⟩, hx, -⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let V : U.Opens := V₀
    obtain ⟨m, hm⟩ := exists_schemeStack_arrow V.ι (𝟙 U) V.ι (Category.comp_id _)
    let z := (CoGrothendieck.map p).obj
      (⟨V.toScheme, show ULift.{u + 1} (Discrete (V.toScheme ⟶ U)) from ⟨⟨V.ι⟩⟩⟩ :
        (schemeStack U).toSchPseudofunctor.CoGrothendieck)
    obtain ⟨s, _, n, _, hn, _, _⟩ := exists_schemePointObject_of_point z
    obtain ⟨v, d, hd, hd'⟩ := exists_terminal_arrow_of_isClosedImmersion hj s
    let B : ClosedBaseChangeChart j := ⟨_, s, v, d, hd, hd'⟩
    let b : schemePointObject B.t ⟶ schemePointObject A.t := n ≫ (CoGrothendieck.map p).map m
    have hb : (show V.toScheme ⟶ U from b.base) = V.ι := by
      exact (congrArg₂ (· ≫ ·) hn hm).trans (Category.id_comp _)
    obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow B.t p b V.ι hb
    have hB := isRepresentableWith_of_iso e (compositionRepresentableEtaleSmooth _ _
      (schemeStackMap_representableEtale V.ι) hA)
    refine ⟨B, hB, b, (congrArg Etale hb).mpr inferInstance, ⟨(⟨x, hx⟩ : V.toScheme), ?_⟩,
      test B hV (isRepresentableWith_of_iso e (compositionRepresentableEtale _ _
        (schemeStackMap_representableEtale V.ι) hp)) hB⟩
    exact congrArg (fun f : V.toScheme ⟶ U => f ⟨x, hx⟩) hb
  obtain ⟨W, q, hq, hsurj, lift⟩ := exists_etale_test_lift p hp hs (schemePointObject D.t).fiber
  obtain ⟨v, ⟨isoW⟩⟩ := lift (𝟙 W)
  obtain ⟨m, _⟩ := exists_schemeStack_arrow v (𝟙 U) v (Category.comp_id _)
  let z : Z.toSchPseudofunctor.CoGrothendieck := (CoGrothendieck.map p).obj
    ⟨W, show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨v⟩⟩⟩
  rw [schemePt_eq_mk] at isoW
  let e : z ⟶ schemePointObject D.t := ⟨𝟙 W ≫ q, isoW.hom⟩
  obtain ⟨s, _, n, _, hn, _, _⟩ := exists_schemePointObject_of_point z
  obtain ⟨w, d, hd, hd'⟩ := exists_terminal_arrow_of_isClosedImmersion hj s
  let B : ClosedBaseChangeChart j := ⟨_, s, w, d, hd, hd'⟩
  let b : schemePointObject B.t ⟶ schemePointObject D.t := n ≫ e
  have hb : (show W ⟶ D.T from b.base) = q := by
    change (show W ⟶ W from n.base) ≫ 𝟙 W ≫ q = q
    change (show W ⟶ W from n.base) = 𝟙 W at hn
    rw [hn, Category.id_comp, Category.id_comp]
  obtain ⟨isoB⟩ := nonempty_iso_of_schemePointObject_arrow B.t D.t b q hb
  have hB := isRepresentableWith_of_iso isoB (compositionRepresentableEtaleSmooth _ _
    (schemeStackMap_representableEtale q) hD)
  let l : schemePointObject B.t ⟶ schemePointObject A.t := n ≫ (CoGrothendieck.map p).map m
  obtain ⟨a, ha, -⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian B.u (B.arrow ≫ l)
  have hRB := pull B A hB hA a l ha
    (isPullback_of_terminal_arrows A.arrow A.cartesian B.arrow B.cartesian l a ha.symm).flip hRA
  apply localize D hD
  intro x
  obtain ⟨y, hy⟩ := hsurj.surj x
  exact ⟨B, hB, b, (congrArg Etale hb).mpr hq, ⟨y,
    (congrArg (fun f : W ⟶ D.T => f y) hb).trans hy⟩, hRB⟩

end HodgeAtoms

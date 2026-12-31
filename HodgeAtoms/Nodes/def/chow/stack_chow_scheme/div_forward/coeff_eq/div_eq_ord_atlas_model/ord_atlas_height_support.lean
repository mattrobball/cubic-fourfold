module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.etale_scheme_height_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import StacksFrontier.Topology.Dimension.DimensionFunctionDescent
import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPointChain

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- On an étale chart of a separated finite-type Deligne-Mumford stack over a field,
the chart order at a point whose height is not one less than the height of the
generic point of the support vanishes. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.ord_atlas_height_support"]
theorem model_ordAtlas_eq_zero_of_height_ne {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (k : ℤ) (ζ : StackPoints Y.X)
    (hζ : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) ζ = m ∧
      (m : ℤ) = k + 1)
    {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) Y.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (x : U) (f : (functionField Y.X ζ)ˣ)
    (hη : ¬ ∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X))
      (StackPoints.ofScheme p x) = m ∧ (m : ℤ) = k) :
    ordAtlas p x (f : functionField Y.X ζ) = 0 := by
  classical
  refine ordAtlas_eq_zero_of_not_exists_lift p x (f : functionField Y.X ζ) ?_
  rintro ⟨z, hzx, hco⟩
  obtain ⟨N, hNζ, hNk⟩ := hζ
  let S := ordAtlasSupport ζ p
  let V := reducedClosedSubscheme S
  let i : V ⟶ U := reducedClosedSubschemeι S
  letI : Preorder (StackPoints Y.X) := specializationPreorder (StackPoints Y.X)
  letI : Preorder V := specializationPreorder V
  have himage : ∀ y : V, StackPoints.ofScheme p (i y) ∈
      closure ({ζ} : Set (StackPoints Y.X)) := by
    intro y
    have hyS : i y ∈ S := by
      change y.1 ∈ S
      exact y.2
    change i y ∈ S
    exact hyS
  have hco1 : Order.coheight z = ((0 : ℕ) : ℕ∞) + 1 := by simpa using hco
  obtain ⟨hcofin, ⟨w, hzw, hwco⟩, hwmaxle⟩ :=
    (Order.coheight_eq_coe_add_one_iff (x := z) (n := 0)).mp hco1
  have hwco0 : Order.coheight w = 0 := by simpa using hwco
  have hwIsMax : IsMax w := Order.coheight_eq_zero.mp hwco0
  have hΦw : StackPoints.ofScheme p (i w) = ζ := by
    by_contra hne
    have hle : StackPoints.ofScheme p (i w) ≤ ζ := by
      change ζ ⤳ StackPoints.ofScheme p (i w)
      exact specializes_iff_mem_closure.mpr (himage w)
    have hgen : ζ ⤳ StackPoints.ofScheme p (i w) := hle
    obtain ⟨u', hu'spec, hu'img⟩ := etaleChart_lift_generization Y hY p hp (i w) ζ hgen
    have hu'S : u' ∈ S := by
      change StackPoints.ofScheme p u' ∈ closure ({ζ} : Set (StackPoints Y.X))
      rw [hu'img]
      exact subset_closure rfl
    let w' : V := ⟨u', hu'S⟩
    have hiw' : i w' = u' := rfl
    have hspec : w' ⤳ w :=
      (i.isClosedEmbedding.isInducing).specializes_iff.mp hu'spec
    have hΦw' : StackPoints.ofScheme p (i w') = ζ := by
      rw [hiw']
      exact hu'img
    have hne' : w' ≠ w := by
      intro hcon
      apply hne
      rw [← hΦw', hcon]
    have hle' : w ≤ w' := hspec
    have hge' : w' ≤ w := hwIsMax hle'
    exact hne' (hspec.antisymm hge').eq
  have htransport : ∀ u : U, @Order.height _ (specializationPreorder U) u =
      @Order.height _ (specializationPreorder (StackPoints Y.X))
        (StackPoints.ofScheme p u) := by
    obtain ⟨T, t, he, hs⟩ := hY.1.exists_etale_atlas
    have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t :=
      ⟨he.1, he.2.1, fun S a => (he.2.2 S a).imp fun R hR => hR.imp fun π hπ => by
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        infer_instance⟩
    have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
      smoothAtlas_pointOfScheme_surjective Y.X ⟨T, t, hsmooth, hs⟩
    let sT : T ⟶ Spec (CommRingCat.of K) :=
      Y.str ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    haveI : LocallyOfFiniteType sT := chart_locallyOfFiniteType Y hY.2.2 T t he
    let sU : U ⟶ Spec (CommRingCat.of K) :=
      Y.str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
    haveI : LocallyOfFiniteType sU := chart_locallyOfFiniteType Y hY.2.2 U p hp
    letI : Preorder T := specializationPreorder T
    letI : Preorder U := specializationPreorder U
    have hcont_t : Continuous (StackPoints.ofScheme t) :=
      continuous_iSup_rng (i := T) (continuous_iSup_rng (i := t) continuous_coinduced_rng)
    have hstrict : ∀ {W : Scheme.{u}} (q : StackInGroupoids.Hom (schemeStack W) Y.X)
        (hq : IsRepresentableWith (HoldsViaSome @Etale) q),
        @StrictMono _ (StackPoints Y.X) (specializationPreorder W)
          (specializationPreorder (StackPoints Y.X)) (StackPoints.ofScheme q) := by
      intro W q hq a b hab
      have hcont : Continuous (StackPoints.ofScheme q) :=
        continuous_iSup_rng (i := W) (continuous_iSup_rng (i := q) continuous_coinduced_rng)
      have hgen : GeneralizingMap (StackPoints.ofScheme q) := by
        intro a' b' h
        exact etaleChart_lift_generization Y hY q hq a' b' h
      have hba : b ⤳ a := hab.le
      refine lt_of_le_not_ge (hba.map hcont) fun hfa => hab.not_ge ?_
      obtain ⟨c, hcb, hc⟩ := hgen hfa
      have hca := etaleChart_eq_of_specializes_of_map_eq Y hY q hq c a (hcb.trans hba) hc
      exact hca ▸ hcb
    letI : T.Over (Spec (CommRingCat.of K)) := ⟨sT⟩
    haveI : LocallyOfFiniteType (T ↘ Spec (CommRingCat.of K)) :=
      inferInstanceAs (LocallyOfFiniteType sT)
    have hheightT : ∀ a : T, Order.height a =
        ((Stacks.AlgebraicGeometry.natTrdegResidueField K T (T ↘ Spec (CommRingCat.of K)) a : ℕ) :
          ℕ∞) := by
      intro a
      have h := TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField K a
      rw [h]
      unfold Stacks.AlgebraicGeometry.natTrdegResidueField
      rw [AlgebraicGeometry.Scheme.residueFieldBaseAlgebra_eq_compHom]
    let d : Stacks.TopologicalSpace.DimensionFunction T :=
      Stacks.AlgebraicGeometry.residueFieldTrdegDimensionFunction K T (T ↘ Spec (CommRingCat.of K))
    have hd_eq : ∀ a : T, d.toFun a =
        ((Stacks.AlgebraicGeometry.natTrdegResidueField K T (T ↘ Spec (CommRingCat.of K)) a : ℕ) : ℤ) :=
      fun a => rfl
    have hconst : ∀ a b : T, StackPoints.ofScheme t a = StackPoints.ofScheme t b →
        d.toFun a = d.toFun b := by
      intro a b hab
      obtain ⟨W, α, β, w, r, ha, hb, haw, hbw, -, -⟩ :=
        pointedEtaleChartRefinement t t he he a b hab
      haveI : Etale α := ha
      haveI : Etale β := hb
      letI : Preorder W := specializationPreorder W
      haveI : LocallyOfFiniteType (α ≫ sT) := by infer_instance
      haveI : LocallyOfFiniteType (β ≫ sT) := by infer_instance
      have h1 : Order.height a = Order.height w := by
        have h := etaleScheme_height_eq (α ≫ sT) sT α rfl w
        rw [haw] at h
        exact h
      have h2 : Order.height b = Order.height w := by
        have h := etaleScheme_height_eq (β ≫ sT) sT β rfl w
        rw [hbw] at h
        exact h
      have hheq : Order.height a = Order.height b := h1.trans h2.symm
      have hn : Stacks.AlgebraicGeometry.natTrdegResidueField K T (T ↘ Spec (CommRingCat.of K)) a =
          Stacks.AlgebraicGeometry.natTrdegResidueField K T (T ↘ Spec (CommRingCat.of K)) b := by
        have hh := hheq
        rw [hheightT a, hheightT b] at hh
        exact_mod_cast hh
      rw [hd_eq a, hd_eq b, hn]
    have hsep : ∀ a b : T, a ⤳ b → StackPoints.ofScheme t a = StackPoints.ofScheme t b →
        a = b :=
      fun a b hab heq => etaleChart_eq_of_specializes_of_map_eq Y hY t he a b hab heq
    have hlift : ∀ (y x : StackPoints Y.X), x ⤳ y → ∀ (b : T),
        StackPoints.ofScheme t b = y → ∃ a : T, a ⤳ b ∧ StackPoints.ofScheme t a = x := by
      intro y x hxy b hb
      exact etaleChart_lift_generization Y hY t he b x (by rw [hb]; exact hxy)
    obtain ⟨D, hD⟩ := Stacks.TopologicalSpace.exists_dimensionFunction_of_descends
      (StackPoints.ofScheme t) d hcont_t hsurj hconst hsep hlift
    have hDnn : ∀ ξ : StackPoints Y.X, 0 ≤ D.toFun ξ := by
      intro ξ
      obtain ⟨a, ha⟩ := hsurj ξ
      rw [← ha, hD a, hd_eq a]
      exact Int.natCast_nonneg _
    have hchain : ∀ (n : ℕ) (q : LTSeries (StackPoints Y.X)), q.length = n →
        ∀ ξ : StackPoints Y.X, q.last ≤ ξ → q.length ≤ (D.toFun ξ).toNat := by
      intro n
      induction n with
      | zero =>
        intro q hq ξ _
        omega
      | succ n ih =>
        intro q hq ξ hξ
        have hne : q.length ≠ 0 := by omega
        have hrel : q.eraseLast.last < q.last := q.eraseLast_last_rel_last hne
        have hlen : q.eraseLast.length = n := by simp [hq]
        have h1 : q.eraseLast.length ≤ (D.toFun q.eraseLast.last).toNat :=
          ih q.eraseLast hlen _ le_rfl
        have hlt1 : D.toFun q.eraseLast.last < D.toFun q.last :=
          D.strictAnti_specializes hrel.le (fun h => (ne_of_lt hrel) h.symm)
        have hle2 : D.toFun q.last ≤ D.toFun ξ := by
          by_cases h : q.last = ξ
          · rw [h]
          · exact le_of_lt (D.strictAnti_specializes hξ (fun hh => h hh.symm))
        have hnn1 := hDnn q.eraseLast.last
        have hnn2 := hDnn q.last
        have hnn3 := hDnn ξ
        have h2 : (D.toFun q.eraseLast.last).toNat < (D.toFun q.last).toNat := by omega
        have h3 : (D.toFun q.last).toNat ≤ (D.toFun ξ).toNat := by omega
        omega
    have hheight_le : ∀ ξ : StackPoints Y.X,
        Order.height ξ ≤ ((D.toFun ξ).toNat : ℕ∞) := by
      intro ξ
      apply Order.height_le
      intro q hq
      exact_mod_cast hchain q.length q rfl ξ hq.le
    have hle_t : ∀ s : T, @Order.height _ (specializationPreorder (StackPoints Y.X))
        (StackPoints.ofScheme t s) ≤ @Order.height _ (specializationPreorder T) s := by
      intro s
      calc @Order.height _ (specializationPreorder (StackPoints Y.X))
            (StackPoints.ofScheme t s)
          ≤ ((D.toFun (StackPoints.ofScheme t s)).toNat : ℕ∞) := hheight_le _
        _ = ((d.toFun s).toNat : ℕ∞) := by rw [hD s]
        _ = @Order.height _ (specializationPreorder T) s := by
            rw [hd_eq s, hheightT s]
            simp
    intro u
    obtain ⟨s, hs⟩ := hsurj (StackPoints.ofScheme p u)
    obtain ⟨W, α, β, w, r, ha, hb, haw, hbw, -, -⟩ :=
      pointedEtaleChartRefinement p t hp he u s hs.symm
    haveI : Etale α := ha
    haveI : Etale β := hb
    letI : Preorder W := specializationPreorder W
    haveI : LocallyOfFiniteType (α ≫ sU) := by infer_instance
    haveI : LocallyOfFiniteType (β ≫ sT) := by infer_instance
    have hα : @Order.height _ (specializationPreorder U) u =
        @Order.height _ (specializationPreorder W) w := by
      have h := etaleScheme_height_eq (α ≫ sU) sU α rfl w
      rw [haw] at h
      exact h
    have hβ : @Order.height _ (specializationPreorder T) s =
        @Order.height _ (specializationPreorder W) w := by
      have h := etaleScheme_height_eq (β ≫ sT) sT β rfl w
      rw [hbw] at h
      exact h
    apply le_antisymm
    · exact Order.height_le_height_apply_of_strictMono _ (hstrict p hp) u
    · rw [← hs]
      exact le_trans (hle_t s) (le_of_eq (hβ.trans hα.symm))
  have hdrop : ∃ n : ℕ, @Order.height _ (specializationPreorder U) x = n ∧
      @Order.height _ (specializationPreorder U) (i w) = ((n + 1 : ℕ) : ℕ∞) := by
    let sU : U ⟶ Spec (CommRingCat.of K) :=
      Y.str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
    haveI : LocallyOfFiniteType sU := chart_locallyOfFiniteType Y hY.2.2 U p hp
    have hzx' : i z = x := hzx
    let C := cycleComponent V w
    let jC : C ⟶ V := cycleComponentι V w
    haveI : IrreducibleSpace C := inferInstance
    letI : C.Over (Spec (CommRingCat.of K)) := ⟨jC ≫ i ≫ sU⟩
    haveI : LocallyOfFiniteType (C ↘ Spec (CommRingCat.of K)) :=
      inferInstanceAs (LocallyOfFiniteType (jC ≫ i ≫ sU))
    set e := cycleComponentOrderIsoIic V w with hedef
    let zC : C := e.symm ⟨z, hzw.le⟩
    let wC : C := e.symm ⟨w, by simp⟩
    have hιz : cycleComponentι V w zC = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z, hzw.le⟩)
    have hιw : cycleComponentι V w wC = w :=
      congrArg Subtype.val (e.apply_symm_apply ⟨w, by simp⟩)
    have hheightC : Order.height zC = Order.height z := by
      have h := (cycleComponentι V w).isClosedEmbedding.height_apply_eq_height zC
      rw [hιz] at h
      exact h.symm
    have hcoC_le : Order.coheight zC ≤ 1 := by
      have h1 : Order.coheight (⟨z, hzw.le⟩ : Set.Iic w) ≤ Order.coheight z := by
        apply Order.coheight_le_coheight_apply_of_strictMono
          (f := fun y : Set.Iic w => y.1) _ ⟨z, hzw.le⟩
        intro a b hab
        exact hab
      have h2 : Order.coheight (e zC) = Order.coheight zC :=
        Order.coheight_orderIso e zC
      rw [show e zC = ⟨z, hzw.le⟩ from e.apply_symm_apply _] at h2
      rw [← h2]
      exact le_trans h1 (le_of_eq hco)
    have hcoC_ge : 1 ≤ Order.coheight zC := by
      have hlt : zC < wC := by
        rw [← e.lt_iff_lt, e.apply_symm_apply, e.apply_symm_apply]
        exact hzw
      have hnotmax : ¬ IsMax zC := fun hmax =>
        lt_irrefl wC (lt_of_le_of_lt (hmax hlt.le) hlt)
      have hpos : 0 < Order.coheight zC := Order.coheight_pos.mpr hnotmax
      exact Order.one_le_iff_pos.mpr hpos
    have hcoC : Order.coheight zC = 1 := le_antisymm hcoC_le hcoC_ge
    have hheightVz : Order.height z = Order.height x := by
      have h := i.isClosedEmbedding.height_apply_eq_height z
      rw [hzx'] at h
      exact h.symm
    have hheightVw : Order.height w = Order.height (i w) := by
      have h := i.isClosedEmbedding.height_apply_eq_height w
      exact h.symm
    have hform := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim K zC
    have hdim : topologicalKrullDim C = (Order.height w : WithBot ℕ∞) :=
      topologicalKrullDim_cycleComponent V w
    rw [hcoC, hheightC, hheightVz, hdim, hheightVw] at hform
    have hfin : Order.height (i w) ≠ ⊤ := by
      rw [htransport (i w), hΦw, hNζ]
      simp
    obtain ⟨nw, hnw⟩ := ENat.ne_top_iff_exists.mp hfin
    have hfinx : Order.height x ≠ ⊤ := by
      intro htop
      rw [htop, ← hnw] at hform
      have h9 : (1 : ℕ∞) + ⊤ = (nw : ℕ∞) := by exact_mod_cast hform
      simp at h9
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfinx
    refine ⟨n, hn.symm, ?_⟩
    rw [← hn, ← hnw] at hform
    have h9 : ((1 + n : ℕ) : ℕ∞) = (nw : ℕ∞) := by exact_mod_cast hform
    have hnw' : nw = n + 1 := by
      have h9' : 1 + n = nw := by exact_mod_cast h9
      omega
    rw [← hnw, hnw']
  obtain ⟨n, hnU, hnw⟩ := hdrop
  have hηN : @Order.height _ (specializationPreorder (StackPoints Y.X))
      (StackPoints.ofScheme p x) = n := by
    rw [← htransport x, hnU]
  have hζN' : @Order.height _ (specializationPreorder (StackPoints Y.X))
      (StackPoints.ofScheme p (i w)) = N := by
    rw [hΦw]
    exact hNζ
  have hN_eq : ((N : ℕ) : ℕ∞) = ((n + 1 : ℕ) : ℕ∞) := by
    have h := htransport (i w)
    rw [hnw, hζN'] at h
    exact h.symm
  have hNn : N = n + 1 := by exact_mod_cast hN_eq
  exact hη ⟨n, hηN, by
    have hNz : ((N : ℕ) : ℤ) = (n : ℤ) + 1 := by exact_mod_cast hNn
    omega⟩

end HodgeAtoms.Stack

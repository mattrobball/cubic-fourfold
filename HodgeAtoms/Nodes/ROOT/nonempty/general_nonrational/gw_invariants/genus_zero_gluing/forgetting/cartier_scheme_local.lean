module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_eval_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.pullback_tensor_flat_pullback
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_atlas
public import Mathlib.CategoryTheory.Comma.Arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_arrow_tests
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_away_atlas
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso

public section
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


local notation "dm" => schemeStack_isDeligneMumford
local notation "sm" => HodgeAtoms.schemeStackMap

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a contraction of stable scheme families with Cartier collision locus, the differential at a surviving marking is locally monic and vanishes on arbitrary tests exactly where the contracted extra mark equals the surviving marking. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_scheme_local"]
theorem forgettingCartier_scheme_local {S V : Scheme.{0}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hgenF : GenusZero F.curve.toBase) (hgenG : GenusZero G.curve.toBase)
    (sF : F.IsStableMap) (sG : G.IsStableMap)
    (a : F.curve.total ⟶ G.curve.total) (hr : a ≫ G.curve.toBase = F.curve.toBase)
    (hfib : IsForgottenMarkFiberContraction F G 0 a hr)
    (hm : a ≫ G.map = F.map)
    (hs : ∀ i : Fin n, F.curve.marking i.succ ≫ a = G.curve.marking i)
    (i : Fin n) (hreg : ((G.curve.marking i).ker.comap (F.curve.marking 0 ≫ a)).IsEffectiveCartier) :
      let hS := schemeStack_isDeligneMumford S
      let hF := schemeStack_isDeligneMumford F.curve.total
      let hG := schemeStack_isDeligneMumford G.curve.total
      ∀ D, DmRelativeDifferentialOnSections hS hG hS hF
        (schemeStackMap G.curve.toBase) (schemeStackMap F.curve.toBase) (schemeStackMap a) D →
      let f := (dmModulePullback (schemeStackMap (F.curve.marking i.succ)) hF hS).map D
      ∀ u : S, ∃ (W : Scheme.{0}) (b : W ⟶ S), Etale b ∧ u ∈ Set.range b.base ∧
        let φ := (dmModulePullback (schemeStackMap b) hS (schemeStack_isDeligneMumford W)).map f
        Mono φ ∧ ∀ (T : Scheme.{0}) (z : T ⟶ W),
          (dmModulePullback (schemeStackMap z) (schemeStack_isDeligneMumford W)
            (schemeStack_isDeligneMumford T)).map φ = 0 ↔
          (z ≫ b) ≫ F.curve.marking 0 ≫ a = (z ≫ b) ≫ G.curve.marking i := by
  intro hS hF hG D hD f u
  let δ := F.curve.marking 0 ≫ a
  have hδ : δ ≫ G.curve.toBase = 𝟙 S := by
    unfold δ
    rw [Category.assoc, hr, F.curve.marking_comp_toBase]
  classical
  have chart := if h : δ u = G.curve.marking i u then
      forgettingCartier_expansion_atlas F G hgenF hgenG sF sG a hr hfib hm hs
        δ hδ rfl i hreg u h
    else
      forgettingCartier_away_atlas F G hgenF hgenG sF sG a hr hfib hm hs
        δ hδ rfl i u h
  obtain ⟨A, c, b, hb, y, hu, hy, htest, U, W, t, g, e, v, r, l, h,
    ht, hg, he, hv, htq, hea, hrg, hx, hle, hlv⟩ := chart
  let B := Spec (CommRingCat.of A)
  let X := Spec (CommRingCat.of (Polynomial A))
  let p := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
  let H := Spec.map (CommRingCat.ofHom h.toRingHom)
  let qU := g ≫ p
  let qW := r ≫ qU
  have hH : H ≫ p = p := by
    have eq : h.toRingHom.comp (algebraMap A (Polynomial A)) = algebraMap A (Polynomial A) :=
      RingHom.ext fun x => h.commutes x
    unfold H p
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, eq]
  have hwp : v ≫ p = qW := by
    unfold qW qU
    rw [← Category.assoc, hrg, Category.assoc, hH]
  have hU : t ≫ G.curve.toBase = qU ≫ b := htq.trans (Category.assoc g p b).symm
  have hW : e ≫ F.curve.toBase = qW ≫ b := by
    rw [← hr, ← Category.assoc, hea, Category.assoc, hU, ← Category.assoc]
  obtain ⟨R, hR, _⟩ := dmRelativeDifferentialOnSquare (dm B) (dm U) (dm B) (dm W)
    (sm qU) (sm qW) (sm r) (sm (𝟙 B))
    (schemeStackMapCompIso r qU qW rfl ≪≫
      (schemeStackMapCompIso qW (𝟙 B) qW (Category.comp_id _)).symm)
  obtain ⟨P, hP, _⟩ := dmRelativeDifferentialOnSquare (dm B) (dm X) (dm B) (dm X)
    (sm p) (sm p) (sm H) (sm (𝟙 B))
    (schemeStackMapCompIso H p p hH ≪≫
      (schemeStackMapCompIso p (𝟙 B) p (Category.comp_id _)).symm)
  obtain ⟨E⟩ := forgettingCartier_scheme_compare F.curve.toBase G.curve.toBase qW qU
    b e t a r hW hU hr hea hD hR
  obtain ⟨V'⟩ := forgettingCartier_scheme_compare p p qW qU (𝟙 B) v g H r
    (hwp.trans (Category.comp_id _).symm) (Category.comp_id _).symm hH hrg.symm hP hR
  have mark := forgettingCartier_marked_arrow hS hF (dm B) (dm W)
    (sm (F.curve.marking i.succ)) (sm b) (sm l) (sm e)
    (schemeStackMapCompIso b _ _ hle.symm ≪≫ (schemeStackMapCompIso l e _ rfl).symm)
    D R ⟨E⟩
  have scale := (forgettingCartier_arrow_tests
    (dmModulePullbackComp (sm l) (sm v) (dm B) (dm W) (dm X) ≪≫
      etalePullbackTwoIso (dm X) (dm B) (schemeStackMapCompIso l v _ rfl)) P R ⟨V'⟩).1
  have sec : (l ≫ v) ≫ p = 𝟙 B := by
    have hc : (Polynomial.evalRingHom (0 : A)).comp (algebraMap A (Polynomial A)) = RingHom.id A :=
      RingHom.ext fun _ ↦ Polynomial.eval_C
    unfold p
    rw [hlv, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨B, b, hb, hu, ?_⟩
  have tests := forgettingCartier_scheme_tests y h hx hy (b ≫ δ) (b ≫ G.curve.marking i)
    htest (l ≫ v) sec P hP ((dmModulePullback (sm b) hS (dm B)).map f)
    ⟨scale.some ≪≫ mark.some.symm⟩
  refine ⟨tests.1, fun T z => ?_⟩
  simpa only [Category.assoc, δ] using tests.2 T z

end HodgeAtoms.Stack

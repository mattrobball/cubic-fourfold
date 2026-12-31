module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.Algebra.Field.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.etale_scheme_height_eq
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.decent_etale_points_generalizing
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_etale_fibre_specialization_eq
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.common_etale_presentation_refinement
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPointChain
import StacksFrontier.Topology.Dimension.DimensionFunctionDescent
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import Mathlib.Topology.KrullDimension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The height of an image point in the point space of a decent algebraic space is at most the
height of a point of an étale chart over it, for the specialization orders. The chart is locally
of finite type over a field. -/
@[blueprint "decent_etale_points_height_le_chart"]
theorem decentEtale_points_height_le_chart {K : Type u} [Field K]
    (M : AlgSpace.{u}) (hDecent : decentAlgebraicSpace M)
    (π : EtalePresentation M.obj) [π.U.Over (Spec (CommRingCat.of K))]
    [LocallyOfFiniteType (π.U ↘ Spec (CommRingCat.of K))] (u : π.U) :
    @Order.height _ (specializationPreorder (Points M.obj))
        (Points.map π.a (schemePoint π.U u)) ≤
      @Order.height _ (specializationPreorder π.U) u := by
  classical
  letI : Preorder π.U := specializationPreorder _
  letI : Preorder (Points M.obj) := specializationPreorder _
  have hheight_eq : ∀ a : π.U, Order.height a =
      ((Stacks.AlgebraicGeometry.natTrdegResidueField K π.U (π.U ↘ Spec (CommRingCat.of K)) a : ℕ) :
        ℕ∞) := by
    intro a
    have h := TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField K a
    rw [h]
    unfold Stacks.AlgebraicGeometry.natTrdegResidueField
    rw [AlgebraicGeometry.Scheme.residueFieldBaseAlgebra_eq_compHom]
  let d : Stacks.TopologicalSpace.DimensionFunction π.U :=
    Stacks.AlgebraicGeometry.residueFieldTrdegDimensionFunction K π.U
      (π.U ↘ Spec (CommRingCat.of K))
  have hd_eq : ∀ a : π.U, d.toFun a =
      ((Stacks.AlgebraicGeometry.natTrdegResidueField K π.U (π.U ↘ Spec (CommRingCat.of K)) a : ℕ) :
        ℤ) := fun a => rfl
  set q : π.U → Points M.obj := fun y => Points.map π.a (schemePoint π.U y) with hqdef
  show Order.height (q u) ≤ Order.height u
  have hcont : Continuous q :=
    continuous_iSup_rng (i := π.U) (continuous_iSup_rng (i := π.a) continuous_coinduced_rng)
  have hsurj : Function.Surjective q := etaleAtlas_points_surjective π.a π.isEtaleAtlas
  have haEt : MorphismProperty.presheaf @Etale π.a := π.isEtaleAtlas.etale
  have hgen : GeneralizingMap q :=
    decentEtale_points_generalizing M hDecent π.U π.a haEt
  have hconst : ∀ a b : π.U, q a = q b → d.toFun a = d.toFun b := by
    intro a b hab
    obtain ⟨W, p, qq, w, hp, hqq, hpw, hqw⟩ :=
      commonEtalePresentationRefinement π π a b hab
    haveI : Etale p := hp
    haveI : Etale qq := hqq
    have h1 : Order.height a = @Order.height _ (specializationPreorder W) w := by
      haveI : LocallyOfFiniteType (p ≫ (π.U ↘ Spec (CommRingCat.of K))) := by infer_instance
      have h := etaleScheme_height_eq (p ≫ (π.U ↘ Spec (CommRingCat.of K)))
        (π.U ↘ Spec (CommRingCat.of K)) p rfl w
      rw [hpw] at h
      exact h
    have h2 : Order.height b = @Order.height _ (specializationPreorder W) w := by
      haveI : LocallyOfFiniteType (qq ≫ (π.U ↘ Spec (CommRingCat.of K))) := by infer_instance
      have h := etaleScheme_height_eq (qq ≫ (π.U ↘ Spec (CommRingCat.of K)))
        (π.U ↘ Spec (CommRingCat.of K)) qq rfl w
      rw [hqw] at h
      exact h
    have hheq : Order.height a = Order.height b := h1.trans h2.symm
    have hn : Stacks.AlgebraicGeometry.natTrdegResidueField K π.U (π.U ↘ Spec (CommRingCat.of K)) a =
        Stacks.AlgebraicGeometry.natTrdegResidueField K π.U (π.U ↘ Spec (CommRingCat.of K)) b := by
      have hh := hheq
      rw [hheight_eq a, hheight_eq b] at hh
      exact_mod_cast hh
    rw [hd_eq a, hd_eq b, hn]
  have hsep : ∀ a b : π.U, a ⤳ b → q a = q b → a = b := by
    intro a b hab hqab
    exact decent_etale_fibre_specialization_eq M hDecent π.a haEt hqab.symm hab
  have hlift : ∀ (y x : Points M.obj), x ⤳ y → ∀ b : π.U, q b = y →
      ∃ a : π.U, a ⤳ b ∧ q a = x := by
    intro y x hxy b hb
    obtain ⟨a, ha, hqa⟩ := hgen (show x ⤳ q b from hb.symm ▸ hxy)
    exact ⟨a, ha, hqa⟩
  obtain ⟨D, hD⟩ := Stacks.TopologicalSpace.exists_dimensionFunction_of_descends q d hcont hsurj
    hconst hsep hlift
  have hDnn : ∀ ξ : Points M.obj, 0 ≤ D.toFun ξ := by
    intro ξ
    obtain ⟨a, ha⟩ := hsurj ξ
    rw [← ha, hD a, hd_eq a]
    exact Int.natCast_nonneg _
  have hchain : ∀ (n : ℕ) (p : LTSeries (Points M.obj)), p.length = n →
      ∀ ξ : Points M.obj, p.last ≤ ξ → p.length ≤ (D.toFun ξ).toNat := by
    intro n
    induction n with
    | zero =>
      intro p hp ξ _
      omega
    | succ n ih =>
      intro p hp ξ hξ
      have hne : p.length ≠ 0 := by omega
      have hrel : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hne
      have hlen : p.eraseLast.length = n := by simp [hp]
      have h1 : p.eraseLast.length ≤ (D.toFun p.eraseLast.last).toNat :=
        ih p.eraseLast hlen _ le_rfl
      have hlt1 : D.toFun p.eraseLast.last < D.toFun p.last :=
        D.strictAnti_specializes hrel.le (fun h => (ne_of_lt hrel) h.symm)
      have hle2 : D.toFun p.last ≤ D.toFun ξ := by
        by_cases h : p.last = ξ
        · rw [h]
        · exact le_of_lt (D.strictAnti_specializes hξ (fun hh => h hh.symm))
      have hnn1 := hDnn p.eraseLast.last
      have hnn2 := hDnn p.last
      have hnn3 := hDnn ξ
      have h2 : (D.toFun p.eraseLast.last).toNat < (D.toFun p.last).toNat := by
        omega
      have h3 : (D.toFun p.last).toNat ≤ (D.toFun ξ).toNat := by
        omega
      omega
  have hheight_le : ∀ ξ : Points M.obj, Order.height ξ ≤ ((D.toFun ξ).toNat : ℕ∞) := by
    intro ξ
    apply Order.height_le
    intro p hp
    exact_mod_cast hchain p.length p rfl ξ hp.le
  calc Order.height (q u) ≤ ((D.toFun (q u)).toNat : ℕ∞) := hheight_le _
    _ = ((d.toFun u).toNat : ℕ∞) := by rw [hD u]
    _ = Order.height u := by
      rw [hd_eq u, hheight_eq u]
      simp

end HodgeAtoms.Stack

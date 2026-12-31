module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import Mathlib.RingTheory.Nakayama

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace IsLocalRing
open AlgebraicGeometry.Scheme.Modules
open scoped KaehlerDifferential

namespace HodgeAtoms

universe u

/-- If the sheaf of differentials of a scheme over a field is a line bundle, then near every point
it has a basis section of the form `db`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.exact_local_generator"]
theorem exists_exact_local_generator {K : Type u} [Field K] (X : Scheme.{u})
    [X.Over (Spec (CommRingCat.of K))]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (X.relativeDifferentials K)] (y : X) :
    ∃ (V : X.Opens) (hy : y ∈ V) (b : Γ(X, V))
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅
        (X.relativeDifferentials K).over V),
      trivializationGenerator (X.relativeDifferentials K) t = (X.universalDerivation K).d b ∧
        ∀ x : Ω[X.presheaf.stalk y⁄K], ∃ a : X.presheaf.stalk y,
          x = a • KaehlerDifferential.D K (X.presheaf.stalk y) (X.presheaf.germ V y hy b) := by
  let O := X.presheaf.stalk y
  let E := X.relativeDifferentialsStalkEquiv K y
  obtain ⟨V₀, t₀, hy₀⟩ := (X.relativeDifferentials K).exists_mem_trivialization y
  let g : Ω[O⁄K] := E ((X.relativeDifferentials K).presheaf.germ V₀ y hy₀
    (trivializationGenerator _ t₀))
  have hg : ∀ x : Ω[O⁄K], ∃ a : O, a • g = x := by
    intro x
    obtain ⟨a, ha⟩ := (Submodule.span_singleton_eq_top_iff _ _).mp
      (span_germ_trivializationGenerator (X.relativeDifferentials K) y t₀ hy₀) (E.symm x)
    exact ⟨a, by rw [← E.map_smul, ha, LinearEquiv.apply_symm_apply]⟩
  -- some exact differential generates the stalk
  have hβ : ∃ β : O, ∀ x : Ω[O⁄K], ∃ a : O, a • KaehlerDifferential.D K O β = x := by
    by_contra hcon
    push_neg at hcon
    have hmem : ∀ β : O, KaehlerDifferential.D K O β ∈
        maximalIdeal O • (⊤ : Submodule O Ω[O⁄K]) := by
      intro β
      obtain ⟨a, ha⟩ := hg (KaehlerDifferential.D K O β)
      rw [← ha]
      refine Submodule.smul_mem_smul ?_ trivial
      rw [mem_maximalIdeal, mem_nonunits_iff]
      rintro ⟨v, rfl⟩
      obtain ⟨x, hx⟩ := hcon β
      obtain ⟨c, hc⟩ := hg x
      exact hx (c * ↑v⁻¹) (by rw [← ha, smul_smul, mul_assoc, Units.inv_mul, mul_one, hc])
    have hle : (⊤ : Submodule O Ω[O⁄K]) ≤ maximalIdeal O • ⊤ := by
      rw [← KaehlerDifferential.span_range_derivation K O, Submodule.span_le,
        KaehlerDifferential.span_range_derivation K O]
      rintro _ ⟨β, rfl⟩
      exact hmem β
    have hfg : (⊤ : Submodule O Ω[O⁄K]).FG :=
      ⟨{g}, by rw [Finset.coe_singleton]; exact (Submodule.span_singleton_eq_top_iff _ _).mpr hg⟩
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ hfg hle
      (IsLocalRing.maximalIdeal_le_jacobson _)
    obtain ⟨e₀⟩ := nonempty_linearEquiv_stalk_of_isInvertible (X.relativeDifferentials K) y
    have h1 : E (e₀ 1) = 0 := by
      have h : E (e₀ 1) ∈ (⊤ : Submodule O Ω[O⁄K]) := trivial
      rw [hbot] at h
      exact (Submodule.mem_bot O).mp h
    have h2 : (1 : O) = 0 := e₀.injective (E.injective (h1.trans (by rw [map_zero, map_zero])))
    exact one_ne_zero h2
  obtain ⟨β, hβ⟩ := hβ
  obtain ⟨V₁, hy₁, b₁, rfl⟩ := X.presheaf.exists_germ_eq β
  let s : Γ(X.relativeDifferentials K, V₁) := (X.universalDerivation K).d b₁
  have hs : E ((X.relativeDifferentials K).presheaf.germ V₁ y hy₁ s) =
      KaehlerDifferential.D K O (X.presheaf.germ V₁ y hy₁ b₁) :=
    X.relativeDifferentialsStalkEquiv_germ_d K y V₁ hy₁ b₁
  have hyV : y ∈ (X.relativeDifferentials K).nonvanishingLocus s := by
    refine (mem_nonvanishingLocus_iff_of_mem hy₁).mpr
      ((Submodule.span_singleton_eq_top_iff _ _).mpr fun x => ?_)
    obtain ⟨a, ha⟩ := hβ (E x)
    exact ⟨a, E.injective (by rw [E.map_smul, hs, ha])⟩
  let V : X.Opens := (X.relativeDifferentials K).nonvanishingLocus s
  let i : V ⟶ V₁ := homOfLE (nonvanishingLocus_le s)
  obtain ⟨t, ht⟩ := exists_trivialization_generator_eq (X.relativeDifferentials K)
    ((X.relativeDifferentials K).presheaf.map i.op s)
    (by rw [nonvanishingLocus_map]; exact le_inf le_rfl le_rfl)
  refine ⟨V, hyV, X.presheaf.map i.op b₁, t, ?_, fun x => ?_⟩
  · rw [ht]
    exact ((X.universalDerivation K).d_map i.op b₁).symm
  · obtain ⟨a, ha⟩ := hβ x
    exact ⟨a, by rw [TopCat.Presheaf.germ_res_apply, ha]⟩

end HodgeAtoms

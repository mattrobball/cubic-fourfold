module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.iso_twist_of_simple_poles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.differential_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.exact_local_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.order_at_branch
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `ν : N → D` be a map from a smooth curve to a nodal curve that is an open immersion over
the smooth locus. If `ω` carries a dualizing differential system, then `ν^* ω ≅ Ω_N(B)`, where `B`
is the set of points of `N` over the nodes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.iso_twist_of_system"]
theorem nonempty_pullback_iso_twist_of_system {K : Type u} [Field K] [IsAlgClosed K]
    {D N : Scheme.{u}} (ρ : D ⟶ Spec (CommRingCat.of K)) [PrestableFamily ρ]
    (ω : InvertibleSheaf D) (Φ : DualizingDifferentialSystem ρ ω.obj) (ν : N ⟶ D)
    [IsOpenImmersion ((ν ⁻¹ᵁ ρ.smoothLocus).ι ≫ ν)] [IsIntegral N] [IsNoetherian N]
    [N.Over (Spec (CommRingCat.of K))] (hN : ν ≫ ρ = N ↘ Spec (CommRingCat.of K))
    [SmoothOfRelativeDimension 1 (N ↘ Spec (CommRingCat.of K))]
    [∀ y : CodimensionOnePoint N, IsDiscreteValuationRing (N.presheaf.stalk (y : N))]
    (hcoh : ∀ y : N, Order.coheight y ≤ 1) (B : Finset (CodimensionOnePoint N))
    (hB : ∀ y : CodimensionOnePoint N, y ∈ B ↔ ν (y : N) ∉ ρ.smoothLocus)
    [Nonempty (ν ⁻¹ᵁ ρ.smoothLocus : N.Opens)] :
    Nonempty (((InvertibleSheaf.pullback ν).obj ω).obj ≅
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.relativeDifferentials K N)
        (SchemeWeilDivisor.toInvertibleSheaf hcoh (∑ x ∈ B, WeilDivisor.ofPoint x))).obj) := by
  let Us : N.Opens := ν ⁻¹ᵁ ρ.smoothLocus
  let M : InvertibleSheaf N :=
    ⟨(Scheme.Modules.pullback ν).obj ω.obj, SheafOfModules.isInvertible_pullback ν ω.obj⟩
  let Ω := InvertibleSheaf.relativeDifferentials K N
  have hωinv : SheafOfModules.isInvertible D ω.obj := ω.2
  have hMinv : SheafOfModules.isInvertible N ((Scheme.Modules.pullback ν).obj ω.obj) := M.2
  have hΩinv : SheafOfModules.isInvertible N Ω.obj := Ω.2
  have hrel : SheafOfModules.isInvertible N (N.relativeDifferentials K) :=
    isInvertible_relativeDifferentials K
  obtain ⟨e₀, he₀⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials N (ν ≫ ρ) hN
  let f : N.relativeDifferentials K ≅ Ω.obj :=
    eqToIso (InvertibleSheaf.relativeDifferentials_obj K N).symm
  let e : @Iso N.Modules _ (schemeDifferentialPair (ν ≫ ρ)).1 Ω.obj := e₀ ≪≫ f
  have hed : ∀ (V : N.Opens) (b : Γ(N, V)),
      e.hom.app V ((schemeDifferentialPair (ν ≫ ρ)).2.d b) =
        f.hom.app V ((N.universalDerivation K).d b) := by
    intro V b
    change e.hom.val.app (op V) ((schemeDifferentialPair (ν ≫ ρ)).2.d b) =
      f.hom.val.app (op V) ((N.universalDerivation K).d b)
    rw [show e.hom.val = e₀.hom.val ≫ f.hom.val from rfl, PresheafOfModules.comp_app,
      ConcreteCategory.comp_apply]
    exact congrArg (fun t => f.hom.val.app (op V) t) (he₀ (op V) b)
  have hsm : Smooth (ν ≫ ρ) := by
    rw [hN]
    exact SmoothOfRelativeDimension.smooth 1 _
  have he : ∀ x : Us.toScheme, (Us.ι ≫ ν) x ∈ ρ.smoothLocus := fun x => x.2
  obtain ⟨θ, hsmul, hmap, hsurj, hθ⟩ := exists_differential_comparison ρ Φ ν e he
  have key := nonempty_iso_twist_of_simple_poles hcoh B M Ω Us θ hsmul hmap hsurj ?_
  · obtain ⟨g⟩ := key
    exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj ν ω) ≪≫ g⟩
  intro y
  by_cases hy : ν (y : N) ∈ ρ.smoothLocus
  · -- over the smooth locus the comparison is an isomorphism
    obtain ⟨V₁, t₁, h₁⟩ := M.obj.exists_mem_trivialization (y : N)
    obtain ⟨V₂, t₂, h₂⟩ := Ω.obj.exists_mem_trivialization (y : N)
    let V : N.Opens := V₁ ⊓ V₂ ⊓ Us
    have hyV : (y : N) ∈ V := ⟨⟨h₁, h₂⟩, hy⟩
    let i₁ : V ⟶ V₁ := homOfLE (inf_le_left.trans inf_le_left)
    let i₂ : V ⟶ V₂ := homOfLE (inf_le_left.trans inf_le_right)
    have hVs : V ≤ Us := inf_le_right
    have hne : Nonempty V := ⟨⟨_, hyV⟩⟩
    obtain ⟨t, ht⟩ := exists_trivialization_generator_eq M.obj
      (M.obj.presheaf.map i₁.op (trivializationGenerator M.obj t₁)) (by
        rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
        exact le_inf le_rfl i₁.le)
    obtain ⟨tΩ, htΩ⟩ := exists_trivialization_generator_eq Ω.obj
      (Ω.obj.presheaf.map i₂.op (trivializationGenerator Ω.obj t₂)) (by
        rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
        exact le_inf le_rfl i₂.le)
    let m := M.obj.presheaf.map (𝟙 V).op (trivializationGenerator M.obj t)
    let g := Ω.obj.presheaf.map (𝟙 V).op (trivializationGenerator Ω.obj tΩ)
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator Ω.obj tΩ (𝟙 V)
      (θ V hVs m)
    obtain ⟨m', hm'⟩ := hsurj V hVs g
    obtain ⟨a, ha, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M.obj t (𝟙 V) m'
    have har : a * r = 1 := by
      refine (existsUnique_eq_smul_map_trivializationGenerator Ω.obj tΩ (𝟙 V) g).unique ?_
        (one_smul _ _).symm
      rw [mul_smul, ← hr, ← hsmul, ← ha, hm']
    have hru : IsUnit r := IsUnit.of_mul_eq_one a (by rw [mul_comm, har])
    exact ⟨V, V, hyV, hne, 𝟙 V, hVs, t, tΩ, r, hr, fun hyB => absurd hy ((hB y).mp hyB),
      fun _ => N.ord_of_isUnit hru hyV⟩
  · -- over a node there is a simple pole
    obtain ⟨U₀, t₀, hyU⟩ := ω.obj.exists_mem_trivialization (ν (y : N))
    obtain ⟨V₁, hy₁, b₁, t₁, ht₁, hb₁⟩ := exists_exact_local_generator (K := K) N (y : N)
    let V : N.Opens := V₁ ⊓ ν ⁻¹ᵁ U₀
    have hyV : (y : N) ∈ V := ⟨hy₁, hyU⟩
    have hVU : V ≤ ν ⁻¹ᵁ U₀ := inf_le_right
    let i₁ : V ⟶ V₁ := homOfLE inf_le_left
    let b : Γ(N, V) := N.presheaf.map i₁.op b₁
    let s := trivializationGenerator ω.obj t₀
    obtain ⟨t, ht⟩ := exists_trivialization_generator_eq M.obj
      (ν.pullbackSectionsLE ω.obj U₀ V hVU s) (by
        rw [Scheme.Hom.pullbackSectionsLE_apply, nonvanishingLocus_map,
          ← Stack.trivializationGenerator_pullbackTriv, nonvanishingLocus_trivializationGenerator]
        exact le_inf le_rfl hVU)
    have hdb : (N.universalDerivation K).d b = (N.relativeDifferentials K).presheaf.map i₁.op
        (trivializationGenerator _ t₁) := by
      rw [ht₁]
      exact (N.universalDerivation K).d_map i₁.op b₁
    obtain ⟨tΩ, htΩ⟩ := exists_trivialization_generator_eq Ω.obj
      (f.hom.app V ((N.universalDerivation K).d b)) (by
        rw [nonvanishingLocus_hom_app, hdb, nonvanishingLocus_map,
          nonvanishingLocus_trivializationGenerator]
        exact le_inf le_rfl i₁.le)
    let W : N.Opens := V ⊓ Us
    let i : W ⟶ V := homOfLE inf_le_left
    have hWs : W ≤ Us := inf_le_right
    have hne : Nonempty W := by
      have : Nonempty V := ⟨⟨_, hyV⟩⟩
      exact ⟨⟨genericPoint N, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V,
        TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem Us⟩⟩
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator Ω.obj tΩ i
      (θ W hWs (M.obj.presheaf.map i.op (trivializationGenerator M.obj t)))
    refine ⟨V, W, hyV, hne, i, hWs, t, tΩ, r, hr, fun _ => ?_,
      fun hyB => absurd ((hB y).mpr hy) hyB⟩
    have hdW : Ω.obj.presheaf.map i.op (trivializationGenerator Ω.obj tΩ) =
        e.hom.app W ((schemeDifferentialPair (ν ≫ ρ)).2.d (N.presheaf.map i.op b)) := by
      have hn := PresheafOfModules.naturality_apply e.hom.val i.op
        ((schemeDifferentialPair (ν ≫ ρ)).2.d b)
      have hd : (schemeDifferentialPair (ν ≫ ρ)).2.d (N.presheaf.map i.op b) =
          (schemeDifferentialPair (ν ≫ ρ)).1.val.map i.op
            ((schemeDifferentialPair (ν ≫ ρ)).2.d b) :=
        (schemeDifferentialPair (ν ≫ ρ)).2.d_map i.op b
      rw [htΩ, ← hed, hd]
      exact hn.symm
    have hsW : M.obj.presheaf.map i.op (trivializationGenerator M.obj t) =
        ν.pullbackSectionsLE ω.obj U₀ W (i.le.trans hVU) s := by
      rw [ht]
      exact Scheme.Hom.presheaf_map_pullbackSectionsLE ν ω.obj U₀ V hVU i s
    rw [hdW, hsW] at hr
    have hr' := hθ U₀ s W hWs (i.le.trans hVU) r (N.presheaf.map i.op b) hr
    refine ord_eq_neg_one_at_branch ρ Φ ν hN (y : N) hy U₀ t₀ hyU V hyV b (fun x => ?_) W i hWs
      (i.le.trans hVU) r he hr'
    obtain ⟨a, ha⟩ := hb₁ x
    exact ⟨a, by rw [ha, TopCat.Presheaf.germ_res_apply]⟩

end HodgeAtoms

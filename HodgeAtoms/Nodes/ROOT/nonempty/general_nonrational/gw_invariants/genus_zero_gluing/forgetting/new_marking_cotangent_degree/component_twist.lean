module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.iso_twist_of_simple_poles
import StacksFrontier.AlgebraicGeometry.Chow.PointClosureFractionFieldOrder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

theorem newMarkingLine_twist_of_frames {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : ∀ y : X, Order.coheight y ≤ 1) (B : Finset (CodimensionOnePoint X))
    (M Ω : InvertibleSheaf X) (Us : X.Opens) [Nonempty Us]
    (θ : ∀ W : X.Opens, W ≤ Us → Γ(M.obj, W) → Γ(Ω.obj, W))
    (hsmul : ∀ (W : X.Opens) (hW : W ≤ Us) (r : Γ(X, W)) (s : Γ(M.obj, W)),
      θ W hW (r • s) = r • θ W hW s)
    (hmap : ∀ (W W' : X.Opens) (hW : W ≤ Us) (i : W' ⟶ W) (s : Γ(M.obj, W)),
      θ W' (i.le.trans hW) (M.obj.presheaf.map i.op s) = Ω.obj.presheaf.map i.op (θ W hW s))
    (hsurj : ∀ (W : X.Opens) (hW : W ≤ Us), Function.Surjective (θ W hW))
    (hordinary : ∀ y : CodimensionOnePoint X, y ∉ B → (y : X) ∈ Us)
    (hspecial : ∀ y ∈ B, ∃ (V : X.Opens) (hy : (y : X) ∈ V)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.obj.over V)
      (tΩ : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ Ω.obj.over V)
      (b : Γ(X, V)), Irreducible (X.presheaf.germ V (y : X) hy b) ∧
      ∀ (W : X.Opens) (i : W ⟶ V) (hW : W ≤ Us),
        θ W hW (X.presheaf.map i.op b • M.obj.presheaf.map i.op (trivializationGenerator M.obj t)) =
          Ω.obj.presheaf.map i.op (trivializationGenerator Ω.obj tΩ)) :
    Nonempty (M.obj ≅ (InvertibleSheaf.tensorProduct Ω
      (SchemeWeilDivisor.toInvertibleSheaf hX (∑ x ∈ B, WeilDivisor.ofPoint x))).obj) := by
  classical
  have : SheafOfModules.isInvertible X M.obj := M.2
  have : SheafOfModules.isInvertible X Ω.obj := Ω.2
  apply nonempty_iso_twist_of_simple_poles hX B M Ω Us θ hsmul hmap hsurj
  intro y
  by_cases hyB : y ∉ B
  · have hy := hordinary y hyB
    obtain ⟨V₁, t₁, h₁⟩ := M.obj.exists_mem_trivialization (y : X)
    obtain ⟨V₂, t₂, h₂⟩ := Ω.obj.exists_mem_trivialization (y : X)
    let V : X.Opens := V₁ ⊓ V₂ ⊓ Us
    have hyV : (y : X) ∈ V := ⟨⟨h₁, h₂⟩, hy⟩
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
    exact ⟨V, V, hyV, hne, 𝟙 V, hVs, t, tΩ, r, hr, fun h => absurd h hyB,
      fun _ => X.ord_of_isUnit hru hyV⟩
  · have hyB' := not_not.mp hyB
    obtain ⟨V, hyV, t, tΩ, b, hb, hθ⟩ := hspecial y hyB'
    have : Nonempty V := ⟨⟨_, hyV⟩⟩
    let W : X.Opens := V ⊓ Us
    let i : W ⟶ V := homOfLE inf_le_left
    have hW : W ≤ Us := inf_le_right
    have : Nonempty W := ⟨⟨genericPoint X, TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V,
        TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem Us⟩⟩
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator Ω.obj tΩ i
      (θ W hW (M.obj.presheaf.map i.op (trivializationGenerator M.obj t)))
    refine ⟨V, W, hyV, ‹Nonempty W›, i, hW, t, tΩ, r, hr, fun _ => ?_, fun h => absurd hyB' h⟩
    have hbr : X.presheaf.map i.op b * r = 1 := by
      refine (existsUnique_eq_smul_map_trivializationGenerator Ω.obj tΩ i
        (Ω.obj.presheaf.map i.op (trivializationGenerator Ω.obj tΩ))).unique ?_ (one_smul _ _).symm
      rw [mul_smul, ← hr, ← hsmul, hθ W i hW]
    have hprod : X.germToFunctionField V b * X.germToFunctionField W r = 1 := by
      have he : X.germToFunctionField W (X.presheaf.map i.op b) = X.germToFunctionField V b :=
        X.presheaf.germ_res_apply i _ _ b
      rw [← he, ← map_mul, hbr, map_one]
    have ho : X.ord (X.germToFunctionField V b) (y : X) = 1 := by
      rw [X.ord_eq_iff y.2 (left_ne_zero_of_mul_eq_one hprod),
        ← X.algebraMap_germ_eq_germToFunctionField hyV b]
      have : Ring.KrullDimLE 1 (X.presheaf.stalk (y : X)) := inferInstance
      change Ring.ordFrac (X.presheaf.stalk (y : X)) _ = _
      rw [Stacks.Chow.ordFrac_algebraMap_eq_ofAdd hb.ne_zero, Ring.ord_of_irreducible hb]
      simp
    rw [eq_inv_of_mul_eq_one_left hprod] at ho
    rw [Scheme.ord_inv] at ho
    omega

end HodgeAtoms.Stack

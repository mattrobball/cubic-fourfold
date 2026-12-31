module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import HodgeAtoms.Nodes.«def».chow.api.rationalFunction_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

universe u

/-- The basis section of a rational trivialization represents the rational function `1`. -/
theorem rationalFunction_trivializationGenerator_self {X : Scheme.{u}} [IrreducibleSpace X]
    (M : X.Modules) {U : X.Opens} [Nonempty U]
    (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U)
    (hU : Dense (U : Set X)) :
    rationalFunction M e hU U (trivializationGenerator M e) = 1 := by
  have : Nonempty (U ⊓ U : X.Opens) := by rwa [inf_idem]
  rw [rationalFunction_apply]
  have h := trivializationCoordinate_map_trivializationGenerator M e
    (homOfLE (inf_le_right : U ⊓ U ≤ U))
  exact (congrArg _ h).trans (map_one _)

/-- Two line bundles with a linear comparison `θ` of their sections over the open subsets of a
nonempty open subset `Us` have rational trivializations for which a section of the first and its
image under `θ` represent the same rational function. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.rational_comparison"]
theorem exists_rationalFunction_eq_of_comparison {X : Scheme.{u}} [IsIntegral X]
    (M Ω : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X Ω]
    (Us : X.Opens) [Nonempty Us]
    (θ : ∀ W : X.Opens, W ≤ Us → Γ(M, W) → Γ(Ω, W))
    (hsmul : ∀ (W : X.Opens) (hW : W ≤ Us) (r : Γ(X, W)) (s : Γ(M, W)),
      θ W hW (r • s) = r • θ W hW s)
    (hmap : ∀ (W W' : X.Opens) (hW : W ≤ Us) (i : W' ⟶ W) (s : Γ(M, W)),
      θ W' (i.le.trans hW) (M.presheaf.map i.op s) = Ω.presheaf.map i.op (θ W hW s))
    (hsurj : ∀ (W : X.Opens) (hW : W ≤ Us), Function.Surjective (θ W hW)) :
    ∃ (U : X.Opens) (hU : Dense (U : Set X))
      (eM : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U)
      (eΩ : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ Ω.over U),
      ∀ (V W : X.Opens) [Nonempty V] [Nonempty W] (i : W ⟶ V) (hW : W ≤ Us) (s : Γ(M, V)),
        rationalFunction M eM hU V s =
          rationalFunction Ω eΩ hU W (θ W hW (M.presheaf.map i.op s)) := by
  have hξUs : genericPoint X ∈ Us := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem Us
  obtain ⟨V₁, t₁, h₁⟩ := M.exists_mem_trivialization (genericPoint X)
  obtain ⟨V₂, t₂, h₂⟩ := Ω.exists_mem_trivialization (genericPoint X)
  let U : X.Opens := V₁ ⊓ V₂ ⊓ Us
  have hξU : genericPoint X ∈ U := ⟨⟨h₁, h₂⟩, hξUs⟩
  have : Nonempty U := ⟨⟨_, hξU⟩⟩
  have hU : Dense (U : Set X) := U.isOpen.dense ⟨_, hξU⟩
  have hUUs : U ≤ Us := inf_le_right
  let i₁ : U ⟶ V₁ := homOfLE (inf_le_left.trans inf_le_left)
  let i₂ : U ⟶ V₂ := homOfLE (inf_le_left.trans inf_le_right)
  obtain ⟨eM, heM⟩ := exists_trivialization_generator_eq M
    (M.presheaf.map i₁.op (trivializationGenerator M t₁)) (by
      rw [nonvanishingLocus_map, nonvanishingLocus_trivializationGenerator]
      exact le_inf le_rfl i₁.le)
  -- the image of the basis section is a unit multiple of the basis section of the target
  obtain ⟨d, hd, -⟩ := existsUnique_eq_smul_map_trivializationGenerator Ω t₂ i₂
    (θ U hUUs (trivializationGenerator M eM))
  obtain ⟨m, hm⟩ := hsurj U hUUs (Ω.presheaf.map i₂.op (trivializationGenerator Ω t₂))
  obtain ⟨a, ha, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M eM (𝟙 U) m
  rw [op_id, M.presheaf.map_id, ConcreteCategory.id_apply] at ha
  have had : a * d = 1 := by
    have h : Ω.presheaf.map i₂.op (trivializationGenerator Ω t₂) =
        (a * d) • Ω.presheaf.map i₂.op (trivializationGenerator Ω t₂) := by
      rw [mul_smul, ← hd, ← hsmul, ← ha, hm]
    have h' := congrArg (trivializationCoordinate Ω t₂ i₂) h
    rw [LinearEquiv.map_smul, trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, mul_one] at h'
    rw [← h']
  have hdu : IsUnit d := IsUnit.of_mul_eq_one a (by rw [mul_comm, had])
  obtain ⟨eΩ, heΩ⟩ := exists_trivialization_generator_eq Ω
    (θ U hUUs (trivializationGenerator M eM)) (by
      rw [hd, nonvanishingLocus_smul, nonvanishingLocus_map,
        nonvanishingLocus_trivializationGenerator, X.basicOpen_of_isUnit hdu]
      exact le_inf le_rfl (le_inf le_rfl i₂.le))
  refine ⟨U, hU, eM, eΩ, fun V W _ _ i hW s => ?_⟩
  let A : X.Opens := W ⊓ U
  have hξA : genericPoint X ∈ A := ⟨TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem W, hξU⟩
  have : Nonempty A := ⟨⟨_, hξA⟩⟩
  let jW : A ⟶ W := homOfLE inf_le_left
  let jU : A ⟶ U := homOfLE inf_le_right
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M eM jU
    (M.presheaf.map (jW ≫ i).op s)
  have hs : M.presheaf.map jW.op (M.presheaf.map i.op s) = M.presheaf.map (jW ≫ i).op s := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  have hθ : Ω.presheaf.map jW.op (θ W hW (M.presheaf.map i.op s)) =
      c • Ω.presheaf.map jU.op (trivializationGenerator Ω eΩ) := by
    rw [← hmap W A hW jW, hs, hc, hsmul, hmap U A hUUs jU, heΩ]
  rw [← rationalFunction_map M eM hU (jW ≫ i) s, hc, rationalFunction_smul,
    rationalFunction_map, rationalFunction_trivializationGenerator_self,
    ← rationalFunction_map Ω eΩ hU jW, hθ, rationalFunction_smul, rationalFunction_map,
    rationalFunction_trivializationGenerator_self]

end HodgeAtoms

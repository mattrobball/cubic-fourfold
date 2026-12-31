module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.degreewise_betti_number_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Nodes.def.iritani.master_blowup_stable_map_target.dimensions
import HodgeAtoms.Nodes.def.iritani.master_borel_blowup_coordinates.ordinary_finite
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import Other.AlgebraicTopology.Singular.CohomologyZero

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

namespace HodgeAtoms

section

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))

/-- A blowup of `X` along a smooth center of codimension `r ≥ 2` is not the center: it has the
dimension of `X`. -/
theorem smoothCenterBlowupVariety_ne_center (Z : SmoothProjectiveComplexVariety)
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom)) :
    smoothCenterBlowupVariety X I r hr hcodim ≠ Z := by
  intro h
  have h1 := (masterBlowup_dimensions X I r hr hcodim).2.1
  obtain ⟨Z', eZ', dZ, hdZ, hXd, -⟩ := masterCenterNormalData X I r hr hcodim
  haveI := hdZ
  haveI : SmoothOfRelativeDimension dZ Z.over.hom := by
    rw [← Over.w eZ.hom]
    haveI : SmoothOfRelativeDimension dZ (I.subschemeι ≫ X.over.hom) := hdZ
    have h := smoothOfRelativeDimension_comp 0 dZ eZ.hom.left (I.subschemeι ≫ X.over.hom)
    rwa [zero_add] at h
  have h2 : TopologicalSpace.dim Z.scheme = dZ :=
    SmoothOfRelativeDimension.dim_eq Z.over.hom dZ
  have h3 : TopologicalSpace.dim X.scheme = dZ + r := by
    have h4 := (TauCeti.isPureDimensional_iff_topologicalKrullDim_eq (X := X.over.left)).mp hXd
    change ((topologicalKrullDim X.over.left).unbotD 0).toNat = dZ + r
    rw [h4]
    rfl
  rw [h, h2, h3] at h1
  omega

/-- A blowup of `X` along a smooth center of codimension `r ≥ 2` is not `X`: its second Betti
number is larger. -/
theorem smoothCenterBlowupVariety_ne_base :
    smoothCenterBlowupVariety X I r hr hcodim ≠ X := by
  classical
  intro h
  obtain ⟨Z', eZ', dZ, hdZ, hXd, hZd, -⟩ := masterCenterNormalData X I r hr hcodim
  haveI hX0 : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have hXdim : topologicalKrullDim X.scheme = ((dZ + r : ℕ) : WithBot ℕ∞) :=
    (TauCeti.isPureDimensional_iff_topologicalKrullDim_eq (X := X.over.left)).mp hXd
  have h3 : TopologicalSpace.dim X.over.left = dZ + r := by
    change ((topologicalKrullDim X.scheme).unbotD 0).toNat = dZ + r
    rw [hXdim]
    rfl
  haveI : SmoothOfRelativeDimension (dZ + r) X.structureMap := by
    change SmoothOfRelativeDimension (dZ + r) X.over.hom
    rw [← h3]
    exact hX0
  haveI : SmoothOfRelativeDimension (dZ + r - r) (I.subschemeι ≫ X.structureMap) := by
    rw [Nat.add_sub_cancel]
    exact hdZ
  have hZdim : topologicalKrullDim I.subscheme = ((dZ + r - r : ℕ) : WithBot ℕ∞) := by
    rw [Nat.add_sub_cancel]
    exact (TauCeti.isPureDimensional_iff_topologicalKrullDim_eq (X := I.subscheme)).mp hZd
  have hI : I ≠ ⊥ := by
    intro h0
    letI : IsIso I.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot I).2 h0
    let z : I.subscheme := Classical.choice (inferInstance : Nonempty I.subscheme)
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hz : Order.coheight (I.subschemeι z) = Order.coheight z :=
      I.subschemeι.homeomorph.isOpenEmbedding.coheight_eq I.subschemeι
    have heq : m + r = m := by exact_mod_cast hmr.trans (hz.trans hm.symm)
    omega
  haveI : IsProper X.structureMap := by
    change IsProper X.over.hom
    infer_instance
  haveI : FiniteType X.structureMap := ⟨⟩
  haveI : ConnectedSpace X.scheme := inferInstance
  haveI : ConnectedSpace I.subscheme := inferInstance
  haveI : Nonempty I.subscheme := inferInstance
  have hb := (degreewise_betti_number_formula X (dZ + r) r hXdim I hZdim hr (by omega) hI)
    (2 : ℤ)
  have hY : Over.mk (I.blowUpπ ≫ X.structureMap) = X.over :=
    (smoothCenterBlowupVariety_over X I r hr hcodim).symm.trans (congrArg (·.over) h)
  rw [hY] at hb
  let TZ := TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.structureMap)))
  let TX := TopCat.of (ComplexPoint X.over)
  let b : ℕ → ℕ := fun ℓ =>
    if 0 ≤ (2 : ℤ) - 2 * ((ℓ : ℤ) + 1) then
      Module.finrank ℂ (TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        ((2 : ℤ) - 2 * ((ℓ : ℤ) + 1)).toNat)
    else 0
  have key : Module.finrank ℂ (TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) =
      Module.finrank ℂ (TX.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) +
        ∑ ℓ ∈ Finset.range (r - 1), b ℓ := hb
  have hle : b 0 ≤ ∑ ℓ ∈ Finset.range (r - 1), b ℓ :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hb0 : b 0 = Module.finrank ℂ
      (TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) := by
    simp [b]
  have hzero : Module.finrank ℂ
      (TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) = 0 := by omega
  haveI : IsProjective (Over.mk (I.subschemeι ≫ X.structureMap)).hom := by
    change IsProjective (I.subschemeι ≫ X.over.hom)
    rw [show I.subschemeι ≫ X.over.hom = eZ'.inv.left ≫ Z'.over.hom from (Over.w eZ'.inv).symm]
    exact isProjective_comp_iso ((Over.forget _).mapIso eZ'.symm) inferInstance
  haveI : IsIntegral (Over.mk (I.subschemeι ≫ X.structureMap)).left :=
    inferInstanceAs (IsIntegral I.subscheme)
  haveI : Smooth (Over.mk (I.subschemeι ≫ X.structureMap)).hom :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.over.hom))
  haveI : SmoothOfRelativeDimension dZ (Over.mk (I.subschemeι ≫ X.structureMap)).hom := hdZ
  haveI : Module.Finite ℂ
      (TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) :=
    moduleFinite_singularCohomology_complexPoint_of_dim _ dZ 0
  have : ConnectedSpace (ComplexPoint (Over.mk (I.subschemeι ≫ X.structureMap))) :=
    complexPoint_connectedSpace _
  have : PathConnectedSpace TZ :=
    (ComplexPoint.pathConnectedSpace_iff_connectedSpace _).mpr this
  have hpos : 0 < Module.finrank ℂ
      (TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) := by
    let c := (cochainModelComparison ℂ TZ 0).toLinearEquiv
    refine Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨c (Singular.cohomologyUnitZero ℂ TZ), fun h0 => ?_⟩
    exact Singular.cohomologyUnitZero_ne_zero ℂ TZ (c.injective (h0.trans (map_zero c).symm))
  omega

end

end HodgeAtoms

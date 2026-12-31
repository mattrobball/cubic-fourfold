module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.restrict_alpha_caps.dehomog
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.component_normalization_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.component_normalization_iso»
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import StacksFrontier.AlgebraicGeometry.Chow.DivisorTransport.PrincipalCycle
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.StalkTransport
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CoherentPushforwardCriterion.NormalizationStalkDimension
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped TensorProduct

namespace HodgeAtoms.Stack

/-- For a smooth connected projective integral curve over `ℂ`, the projective cycle class of the
rational fundamental cycle of the curve is its rational fundamental class. -/
theorem projectiveCycleClass_closedSubschemeCycle_of_smooth
    (Z : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [AlgebraicGeometry.IsLocallyNoetherian Z.left]
    [IsProjective Z.hom] [AlgebraicGeometry.LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ))]
    [SmoothOfRelativeDimension 1 Z.hom] [ConnectedSpace Z.left] :
    HodgeAtoms.projectiveCycleClass Z (1 : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Z.left) (1 : ℤ))) =
      HodgeAtoms.rationalFundamentalClass 1 Z := by
  classical
  have hξ : genericPoint Z.left ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z.left (1 : ℤ) :=
    HodgeAtoms.genericPoint_mem_pointsOfDimension_of_smooth (Z := Z) 1
  have hOrder : Order.krullDim Z.left = (1 : WithBot ℕ∞) :=
    SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := Z.hom) (d := 1)
  have hdim : topologicalKrullDim Z.left = (1 : WithBot ℕ∞) := by
    rw [Scheme.topologicalKrullDim_eq_orderKrullDim]
    exact hOrder
  have hcycle :
      HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Z.left) (1 : ℤ) =
        ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩ := by
    apply Subtype.ext
    ext y
    have hcoord := (HodgeAtoms.IncidenceChowClass.reduced_closedSubschemeCycle_apply
      (i := (𝟙 Z.left)) (d := 1) (le_of_eq hOrder)).1 y
    have hcoord' : (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Z.left) (1 : ℤ) :
        AlgebraicCycle Z.left ℤ) y =
          if y ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z.left (1 : ℤ)
            then 1 else 0 := by
      simpa using hcoord
    rw [hcoord']
    by_cases hy : y = genericPoint Z.left
    · subst hy
      rw [if_pos hξ]
      rw [Function.locallyFinsuppWithin.single_apply, if_pos rfl]
    · have hnot : y ∉
          TauCeti.AlgebraicGeometry.Chow.pointsOfDimension Z.left (1 : ℤ) := by
        intro hmem
        have hiff := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint
          ℂ (X := Z.left) (n := 1) hdim (x := y)
        exact hy (hiff.mp hmem)
      rw [if_neg hnot]
      rw [Function.locallyFinsuppWithin.single_apply, if_neg hy]
  rw [hcycle]
  exact (HodgeAtoms.integralCycleClass_apply (Y := Z) 1
      (TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩)).symm.trans
    (HodgeAtoms.integralCycleClass_genericPoint (Z := Z) 1 hξ)

/-- For a prestable curve over `ℂ` with vanishing `H¹` and a component of its normalization in
all component generic points, the inclusion of that component followed by the normalization
morphism has residue degree one at the component's generic point. -/
theorem normalization_component_residueDegree_eq_one
    (D : Scheme.{0}) (ρ : D ⟶ Spec (.of ℂ))
    [AlgebraicGeometry.IsReduced D] [AlgebraicGeometry.IsNoetherian D]
    [AlgebraicGeometry.LocallyOfFiniteType ρ] [AlgebraicGeometry.QuasiCompact ρ]
    [TauCeti.AlgebraicGeometry.PrestableFamily ρ]
    (hH1 : Subsingleton
      (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit D.ringCatSheaf) 1))
    (g : (∐ fun Z : irreducibleComponents D =>
        Spec (D.residueField Z.property.1.genericPoint)) ⟶ D)
    (hg : g = Limits.Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint))
    [AlgebraicGeometry.QuasiCompact g] [AlgebraicGeometry.QuasiSeparated g]
    [AlgebraicGeometry.IsNoetherian (Scheme.Hom.normalization g)]
    (Z : irreducibleComponents (Scheme.Hom.normalization g)) :
    ((Scheme.Hom.normalization g).irreducibleComponentι Z.1 Z.2 ≫
        Scheme.Hom.fromNormalization g).residueDegree
      (genericPoint ((Scheme.Hom.normalization g).irreducibleComponent Z.1 Z.2)) = 1 := by
  classical
  subst g
  let N := Scheme.Hom.normalization
    (Limits.Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))
  let ν := Scheme.Hom.fromNormalization
    (Limits.Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))
  have hbij := normalization_component_bijection ℂ D ρ
  dsimp only at hbij
  let v : Set D := closure (ν '' Z.1)
  have hv : v ∈ irreducibleComponents D := hbij.mapsTo Z.2
  obtain ⟨ψ, hψ⟩ := HodgeAtoms.component_normalization_iso ℂ D ρ v hv Z.1 Z.2 rfl
  obtain ⟨e, he⟩ :=
    HodgeAtoms.Stack.exists_normalizationIso_irreducibleComponent ℂ ρ hH1 hv
  let U : N.Opens := N.irreducibleComponentOpen Z.1
  let α : U.toScheme ≅ D.irreducibleComponent v hv := ψ.symm ≪≫ e
  have hα : α.hom ≫ D.irreducibleComponentι v hv = U.ι ≫ ν := by
    let gs : Spec (D.residueField hv.1.genericPoint) ⟶ D :=
      D.fromSpecResidueField hv.1.genericPoint
    change (ψ.inv ≫ e.hom) ≫ D.irreducibleComponentι v hv = U.ι ≫ ν
    calc (ψ.inv ≫ e.hom) ≫ D.irreducibleComponentι v hv
        = ψ.inv ≫ (e.hom ≫ D.irreducibleComponentι v hv) := Category.assoc _ _ _
      _ = ψ.inv ≫ gs.fromNormalization := by rw [he]
      _ = U.ι ≫ ν := by
          rw [← hψ, ← Category.assoc, ψ.inv_hom_id, Category.id_comp]
  haveI : AlgebraicGeometry.IsIntegral
      (D.fromSpecResidueField hv.1.genericPoint).normalization :=
    Stacks.AlgebraicGeometry.isIntegral_normalization_fromSpecResidueField
      (X := D) (p := hv.1.genericPoint)
  let xG : (D.fromSpecResidueField hv.1.genericPoint).normalization :=
    genericPoint (D.fromSpecResidueField hv.1.genericPoint).normalization
  let yG : U.toScheme := ψ.hom xG
  have hxG : IsGenericPoint xG Set.univ :=
    genericPoint_spec (D.fromSpecResidueField hv.1.genericPoint).normalization
  have hyG : IsGenericPoint yG Set.univ := by
    let hhome : (D.fromSpecResidueField hv.1.genericPoint).normalization ≃ₜ U.toScheme :=
      Scheme.homeoOfIso ψ
    have hhome_apply : hhome xG = yG := Scheme.homeoOfIso_apply ψ xG
    have h := hxG.image hhome.continuous
    have himg : closure (hhome '' (Set.univ :
        Set (D.fromSpecResidueField hv.1.genericPoint).normalization)) = Set.univ := by
      rw [Set.image_univ, Set.range_eq_univ.mpr hhome.surjective, closure_univ]
    rw [himg] at h
    rw [← hhome_apply]
    exact h
  have hUcl : closure ((U : Set N)) = Z.1 := by
    change closure ((N.irreducibleComponentOpen Z.1 : Set N)) = Z.1
    change closure (⋃₀ (irreducibleComponents N \ {Z.1}))ᶜ = Z.1
    exact closure_sUnion_irreducibleComponents_sdiff_singleton
      (AlgebraicGeometry.finite_irreducibleComponents_of_isNoetherian (X := N)) Z.1 Z.2
  have hopen_gen : IsGenericPoint (U.ι yG) Z.1 := by
    have h := hyG.image U.ι.continuous
    have himg : closure (U.ι '' Set.univ) = Z.1 := by
      rw [Set.image_univ, Scheme.Opens.range_ι]
      exact hUcl
    rw [himg] at h
    exact h
  let ηZ : N.irreducibleComponent Z.1 Z.2 :=
    genericPoint (N.irreducibleComponent Z.1 Z.2)
  have hxN_gen : IsGenericPoint (N.irreducibleComponentι Z.1 Z.2 ηZ) Z.1 := by
    have h := (genericPoint_spec (N.irreducibleComponent Z.1 Z.2)).image
      (N.irreducibleComponentι Z.1 Z.2).continuous
    have hr : Set.range (N.irreducibleComponentι Z.1 Z.2) = Z.1 := by
      simpa using Stacks.AlgebraicGeometry.range_irreducibleComponentι N Z.1 Z.2
    have himg : closure ((N.irreducibleComponentι Z.1 Z.2) '' Set.univ) = Z.1 := by
      rw [Set.image_univ, hr, (isClosed_of_mem_irreducibleComponents Z.1 Z.2).closure_eq]
    rw [himg] at h
    exact h
  have hx_eq : N.irreducibleComponentι Z.1 Z.2 ηZ = U.ι yG :=
    hxN_gen.eq hopen_gen
  have hdeg_iZ : (N.irreducibleComponentι Z.1 Z.2).residueDegree ηZ = 1 :=
    Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion
      (N.irreducibleComponentι Z.1 Z.2) ηZ
  have hdeg_α : α.hom.residueDegree yG = 1 :=
    Stacks.Chow.residueDegree_eq_one_of_iso α yG
  have hdeg_comp : (D.irreducibleComponentι v hv).residueDegree (α.hom yG) = 1 :=
    Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion
      (D.irreducibleComponentι v hv) (α.hom yG)
  have hstep1 : (U.ι ≫ ν).residueDegree yG = 1 := by
    rw [← hα, AlgebraicGeometry.Scheme.Hom.residueDegree_comp,
      hdeg_comp, hdeg_α, mul_one]
  have hstep2 : ν.residueDegree (U.ι yG) = (U.ι ≫ ν).residueDegree yG :=
    (Stacks.Chow.residueDegree_isOpenImmersion_comp U.ι ν yG).symm
  calc ((N.irreducibleComponentι Z.1 Z.2) ≫ ν).residueDegree ηZ
      = ν.residueDegree ((N.irreducibleComponentι Z.1 Z.2) ηZ) *
          (N.irreducibleComponentι Z.1 Z.2).residueDegree ηZ :=
        AlgebraicGeometry.Scheme.Hom.residueDegree_comp _ _ ηZ
    _ = ν.residueDegree (U.ι yG) := by rw [hx_eq, hdeg_iZ, mul_one]
    _ = (U.ι ≫ ν).residueDegree yG := hstep2
    _ = 1 := hstep1

end HodgeAtoms.Stack

end

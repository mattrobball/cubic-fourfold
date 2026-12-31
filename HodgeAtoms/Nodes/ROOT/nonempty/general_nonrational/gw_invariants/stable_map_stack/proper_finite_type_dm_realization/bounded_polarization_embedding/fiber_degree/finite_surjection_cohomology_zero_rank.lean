module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.StructureSheafSequence
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.LinearAlgebra.Exact

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- In a short exact sequence of sheaves of modules on a scheme over a field, if the middle
degree-zero cohomology is finite-dimensional and the first cohomology of the left term
vanishes, then dimensions in degree zero add. -/
private theorem finrank_cohomology_zero_middle_eq_add_of_h1_subsingleton
    {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [FiniteDimensional K (Scheme.Modules.Cohomology S.X₂ 0)]
    (h1 : Subsingleton (Scheme.Modules.Cohomology S.X₁ 1)) :
    Module.finrank K (Scheme.Modules.Cohomology S.X₂ 0) =
      Module.finrank K (Scheme.Modules.Cohomology S.X₁ 0) +
        Module.finrank K (Scheme.Modules.Cohomology S.X₃ 0) := by
  have := hS.mono_f
  have hex : Function.Exact
      ⇑(Scheme.Modules.cohomologyMapBaseLinear K X S.f 0)
      ⇑(Scheme.Modules.cohomologyMapBaseLinear K X S.g 0) := by
    have h := Scheme.Modules.exact_cohomologyMap_cohomologyMap hS 0
    rwa [Scheme.Modules.coe_cohomologyMapBaseLinear, Scheme.Modules.coe_cohomologyMapBaseLinear]
  have hinj : Function.Injective
      ⇑(Scheme.Modules.cohomologyMapBaseLinear K X S.f 0) := by
    rw [Scheme.Modules.coe_cohomologyMapBaseLinear]
    exact Scheme.Modules.cohomologyMap_injective S.f
  have hsurj : Function.Surjective
      ⇑(Scheme.Modules.cohomologyMapBaseLinear K X S.g 0) := by
    intro y
    have hδ : Scheme.Modules.cohomologyδBaseLinear K X hS 0 1 rfl y = 0 := by
      have := h1
      exact Subsingleton.elim _ _
    have hexδ := Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear K X hS 0
    obtain ⟨x, hx⟩ := (hexδ y).mp hδ
    exact ⟨x, hx⟩
  exact Function.Exact.finrank_eq_add hex hinj hsurj

/-- For a finite surjective morphism `ν : B → X` to a reduced genus-zero prestable curve
over an algebraically closed field, the dimension of `H⁰(B, 𝒪_B)` over the field is one
plus the dimension of `H⁰(X, 𝒬)`, where `𝒬` is the cokernel of the unit map
`𝒪_X → ν_*𝒪_B`. -/
@[blueprint "finite_surjection_cohomology_zero_rank"]
theorem finiteSurjection_cohomology_zero_rank
    {K : Type u} [Field K] [IsAlgClosed K]
    {X B : Scheme.{u}} [X.Over (Spec (.of K))] [B.Over (Spec (.of K))]
    [IsReduced X] [PrestableFamily (X ↘ Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K)))
    (ν : B ⟶ X) [IsFinite ν] [Surjective ν]
    [Scheme.Hom.IsOver ν (Spec (.of K))] :
    Module.finrank K
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial B).obj 0) =
      1 + Module.finrank K
        (Scheme.Modules.Cohomology
          (Limits.cokernel
            (SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom)) 0) := by
  classical
  -- `ν` is scheme-theoretically dominant: it is dominant (surjective) and `X` is reduced.
  have : IsSchemeTheoreticallyDominant ν :=
    (isSchemeTheoreticallyDominant_iff_isDominant ν).mpr inferInstance
  -- The unit map `𝒪_X → ν_*𝒪_B` is a monomorphism, with `𝒬` its cokernel.
  let S : ShortComplex X.Modules :=
    ShortComplex.mk (SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom)
      (cokernel.π (SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom))
      (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
      mono_f := by
        show Mono (SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom)
        infer_instance
      epi_g := by
        show Epi (cokernel.π (SheafOfModules.unitToPushforwardObjUnit ν.toRingCatSheafHom))
        infer_instance }
  -- `B` is proper over `Spec K`: finite morphisms are proper, `X` is proper, and `ν` is over `K`.
  have : IsProper (B ↘ Spec (.of K)) := by
    have hw : ν ≫ (X ↘ Spec (.of K)) = B ↘ Spec (.of K) :=
      HomIsOver.comp_over (f := ν) (S := Spec (.of K))
    rw [← hw]
    infer_instance
  -- Finite-dimensionality on `B`, transported along the affine pushforward comparison.
  have hfinB := finiteDimensional_cohomology_of_isProper K B
    (SheafOfModules.unit B.ringCatSheaf) 0
  have := hfinB
  let eaff := Scheme.Hom.cohomologyPushforwardBaseLinearEquivOfIsAffineHom ν K
    (SheafOfModules.unit B.ringCatSheaf) 0
  letI : Module K (Scheme.Modules.Cohomology (SheafOfModules.unit B.ringCatSheaf) 0) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule K B _ 0
  have : FiniteDimensional K (Scheme.Modules.Cohomology S.X₂ 0) :=
    eaff.symm.finiteDimensional
  -- The degree-zero dimension of `ν_*𝒪_B` on `X` equals that of `𝒪_B` on `B`.
  have eB : Scheme.Modules.Cohomology (InvertibleSheaf.trivial B).obj 0 ≃ₗ[K]
      Scheme.Modules.Cohomology S.X₂ 0 := by
    rw [InvertibleSheaf.trivial_obj]
    exact (AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso K
      (TauCeti.SheafOfModules.freePUnitIsoUnit B.ringCatSheaf) 0).trans eaff.symm
  -- The degree-zero dimension of `𝒪_X` is one, from the genus-zero `h0` lemma.
  have hX1 : Module.finrank K (Scheme.Modules.Cohomology S.X₁ 0) = 1 := by
    have eX : Scheme.Modules.Cohomology S.X₁ 0 ≃ₗ[K]
        Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 0 := by
      rw [InvertibleSheaf.trivial_obj]
      exact (AlgebraicGeometry.Scheme.Modules.cohomologyBaseLinearEquivOfIso K
        (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf) 0).symm
    rw [eX.finrank_eq]
    exact genusZeroCurve_structure_sheaf_h0_rank_one
  -- Assemble: additivity on the short exact sequence, with `H¹(X, 𝒪_X) = 0`.
  have hadd := finrank_cohomology_zero_middle_eq_add_of_h1_subsingleton (K := K) hS
    (genusZeroCurve_structure_sheaf_h1_vanishing hgenus)
  calc Module.finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial B).obj 0)
      = Module.finrank K (Scheme.Modules.Cohomology S.X₂ 0) := eB.finrank_eq
    _ = Module.finrank K (Scheme.Modules.Cohomology S.X₁ 0) +
          Module.finrank K (Scheme.Modules.Cohomology S.X₃ 0) := hadd
    _ = 1 + Module.finrank K (Scheme.Modules.Cohomology S.X₃ 0) := by rw [hX1]

end HodgeAtoms

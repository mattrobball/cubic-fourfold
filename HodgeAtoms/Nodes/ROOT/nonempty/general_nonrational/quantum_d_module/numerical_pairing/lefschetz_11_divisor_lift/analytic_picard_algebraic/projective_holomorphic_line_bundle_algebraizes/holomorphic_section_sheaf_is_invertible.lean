module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf_bridge
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped ContDiff Manifold Bundle

namespace HodgeAtoms

/-- The sheaf of holomorphic sections of a holomorphic line bundle is invertible:
on the chart at a point, the frame section of coordinate `1` has bijective
multiplication on every subopen. -/
@[blueprint "holomorphic_section_sheaf_is_invertible"]
theorem holomorphicSectionSheaf_isInvertible
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    [T2Space M] [SecondCountableTopology M]
    (ι : Type) (Z : VectorBundleCore ℂ M ℂ ι)
    [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] :
    TauCeti.SheafOfModules.IsInvertible (holomorphicSectionSheaf d M ℂ ι Z) := by
  have hτa : ∀ x0 : M, (trivializationAt ℂ Z.Fiber x0).toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M ℂ 𝓘(ℂ, Fin d → ℂ) ω).maximalAtlas
        (TotalSpace ℂ Z.Fiber) := by
    intro x0
    apply StructureGroupoid.subset_maximalAtlas
    exact Set.mem_image_of_mem _ (trivialization_mem_atlas ℂ Z.Fiber x0)
  -- The frame coordinate on an open inside the chart at `x0`.
  let e : ∀ (x0 : M) (V : Opens M),
      (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet →
      (TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber).obj.obj (op V) ≃ₗ[ℂ]
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj (op V) :=
    fun x0 V hV =>
      ((trivializationAt ℂ Z.Fiber x0).holomorphicSectionLinearEquiv
        (ContinuousLinearEquiv.refl ℂ ℂ) (hτa x0) hV).trans
        (TauCeti.holomorphicStructureSheafModules.sectionsLinearEquiv
          𝓘(ℂ, Fin d → ℂ) M (op V))
  have he_def : ∀ (x0 : M) (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι Z).val.obj (op V)),
      e x0 V hV s =
        TauCeti.holomorphicStructureSheafModules.sectionsLinearEquiv
          𝓘(ℂ, Fin d → ℂ) M (op V)
          ((trivializationAt ℂ Z.Fiber x0).holomorphicSectionLinearEquiv
            (ContinuousLinearEquiv.refl ℂ ℂ) (hτa x0) hV s) :=
    fun x0 V hV s => rfl
  have he_apply : ∀ (x0 : M) (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι Z).val.obj (op V)) (y : V),
      e x0 V hV s y =
        (trivializationAt ℂ Z.Fiber x0).continuousLinearMapAt ℂ y.1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y) := by
    intro x0 V hV s y
    rw [he_def,
      TauCeti.holomorphicStructureSheafModules.sectionsLinearEquiv_apply,
      (trivializationAt ℂ Z.Fiber x0).holomorphicSectionLinearEquiv_apply
        (ContinuousLinearEquiv.refl ℂ ℂ) (hτa x0) hV s y,
      ContinuousLinearEquiv.refl_apply]
  have hbridge_restr : ∀ (U V : Opens M) (h : V ≤ U)
      (s : (holomorphicSectionSheaf d M ℂ ι Z).val.obj (op U)) (y : V),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
          ((holomorphicSectionSheaf d M ℂ ι Z).val.map (homOfLE h).op s) y =
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s
          ⟨y.1, h y.2⟩ :=
    fun U V h s y => (holomorphicSectionSheaf_bridge d M ℂ ι Z).2.1 U V (homOfLE h) s y
  have hbridge_smul : ∀ (V : Opens M)
      (r : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj (op V))
      (s : (holomorphicSectionSheaf d M ℂ ι Z).val.obj (op V)) (y : V),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber (r • s) y =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) •
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y :=
    fun V r s y => (holomorphicSectionSheaf_bridge d M ℂ ι Z).2.2.2 V r s y
  have he_smul : ∀ (x0 : M) (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (r : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj (op V))
      (s : (holomorphicSectionSheaf d M ℂ ι Z).val.obj (op V)),
      e x0 V hV (r • s) = r * e x0 V hV s := by
    intro x0 V hV r s
    ext y
    calc e x0 V hV (r • s) y
        = (trivializationAt ℂ Z.Fiber x0).continuousLinearMapAt ℂ y.1
            ((TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) •
              TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y) := by
          rw [he_apply x0 V hV (r • s) y, hbridge_smul V r s y]
      _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) •
            e x0 V hV s y := by
          rw [map_smul, ← he_apply x0 V hV s y]
      _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) *
            e x0 V hV s y := smul_eq_mul _ _
      _ = (r * e x0 V hV s) y := by
          rw [TauCeti.holomorphicStructureSheaf.mul_apply]
  have he_restr : ∀ {x0 : M} {U V : Opens M} (hU : U ≤ V)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι Z).val.obj (op V)),
      e x0 U ((SetLike.coe_subset_coe.2 hU).trans hV)
          ((holomorphicSectionSheaf d M ℂ ι Z).val.map (homOfLE hU).op s) =
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.map
          (homOfLE hU).op (e x0 V hV s) := by
    intro x0 U V hU hV s
    ext y
    erw [he_apply x0 U ((SetLike.coe_subset_coe.2 hU).trans hV)
        ((holomorphicSectionSheaf d M ℂ ι Z).val.map (homOfLE hU).op s) y,
      hbridge_restr V U hU s y,
      TauCeti.holomorphicStructureSheaf.map_apply,
      he_apply x0 V hV s ⟨y.1, hU y.2⟩]
  -- The chart cover and its frame sections.
  let Xop : M → Opens M := fun x0 =>
    ⟨(trivializationAt ℂ Z.Fiber x0).baseSet,
      (trivializationAt ℂ Z.Fiber x0).open_baseSet⟩
  have hXcover : (Opens.grothendieckTopology M).CoversTop Xop := by
    apply (Opens.coversTop_iff M Xop).mpr
    show iSup Xop = ⊤
    ext x
    constructor
    · intro _
      trivial
    · intro _
      rw [Opens.coe_iSup]
      exact Set.mem_iUnion.mpr ⟨x, mem_baseSet_trivializationAt ℂ Z.Fiber x⟩
  let sframe : ∀ x0 : M, (holomorphicSectionSheaf d M ℂ ι Z).val.obj (op (Xop x0)) :=
    fun x0 => (e x0 (Xop x0) subset_rfl).symm 1
  refine TauCeti.SheafOfModules.IsInvertible.of_bijective_smul Xop hXcover sframe ?_
  intro x0 Y f
  have hle : Y ≤ Xop x0 := leOfHom f
  have hV : (Y : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet :=
    SetLike.coe_subset_coe.2 hle
  have hf : (homOfLE hle).op = f.op := by
    congr 1
  have he_frame : e x0 Y hV
      ((holomorphicSectionSheaf d M ℂ ι Z).val.map f.op (sframe x0)) = 1 := by
    have h1 : e x0 Y hV
        ((holomorphicSectionSheaf d M ℂ ι Z).val.map f.op (sframe x0)) =
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.map
          (homOfLE hle).op (e x0 (Xop x0) subset_rfl (sframe x0)) := by
      rw [← hf]
      exact he_restr hle subset_rfl (sframe x0)
    rw [h1]
    have h2 : e x0 (Xop x0) subset_rfl (sframe x0) = 1 :=
      (e x0 (Xop x0) subset_rfl).apply_symm_apply 1
    rw [h2]
    exact map_one _
  let t : (holomorphicSectionSheaf d M ℂ ι Z).val.obj (op Y) :=
    (holomorphicSectionSheaf d M ℂ ι Z).val.map f.op (sframe x0)
  have he_t : e x0 Y hV t = 1 := he_frame
  have hsmul_t : ∀ r : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj (op Y),
      e x0 Y hV (r • t) = r := by
    intro r
    rw [he_smul x0 Y hV r t, he_t, mul_one]
  constructor
  · intro r r' hr
    have h : (e x0 Y hV) (r • t) = (e x0 Y hV) (r' • t) := congrArg (e x0 Y hV) hr
    exact (hsmul_t r).symm.trans (h.trans (hsmul_t r'))
  · intro u
    refine ⟨e x0 Y hV u, ?_⟩
    apply (e x0 Y hV).injective
    exact hsmul_t (e x0 Y hV u)

end HodgeAtoms

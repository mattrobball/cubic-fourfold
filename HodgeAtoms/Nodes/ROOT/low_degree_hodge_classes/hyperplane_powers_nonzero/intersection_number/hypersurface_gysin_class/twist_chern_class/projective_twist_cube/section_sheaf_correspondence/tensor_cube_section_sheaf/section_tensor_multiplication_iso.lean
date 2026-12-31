module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws.api.chartTransition_coreFiber_coordChange
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import StacksFrontier.CategoryTheory.Sites.Cohomology.LocalQuasiIso
import StacksFrontier.CategoryTheory.Sites.Modules.LocallyBijective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafifiedDirectSum

public section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory Bundle
open scoped Manifold ContDiff TensorProduct Topology

namespace HodgeAtoms

theorem sectionTensorMultiplication_isIso_coordFacts {d : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M] [SecondCountableTopology M]
    {ι' : Type} (Z : VectorBundleCore ℂ M ℂ ι')
    [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] (x0 : M) :
    let coordZ : ∀ (V : Opens M),
        (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet →
        (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V) →
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj (op V) :=
      fun V hV s =>
        TauCeti.holomorphicStructureSheafModules.sectionsLinearEquiv
          𝓘(ℂ, Fin d → ℂ) M (op V)
          ((trivializationAt ℂ Z.Fiber x0).holomorphicSectionLinearEquiv
            (ContinuousLinearEquiv.refl ℂ ℂ)
            ((contMDiffFiberwiseLinear M ℂ 𝓘(ℂ, Fin d → ℂ) ω).subset_maximalAtlas
              (Set.mem_image_of_mem _ (trivialization_mem_atlas ℂ Z.Fiber x0))) hV s)
    (∀ (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)) (y : V),
      coordZ V hV s y =
        (trivializationAt ℂ Z.Fiber x0).continuousLinearMapAt ℂ y.1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y)) ∧
    (∀ {U V : Opens M} (hU : U ≤ V)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)),
      coordZ U ((SetLike.coe_subset_coe.2 hU).trans hV)
          ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE hU).op s) =
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.map (homOfLE hU).op
          (coordZ V hV s)) ∧
    (∀ (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (r : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj (op V))
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)),
      coordZ V hV (r • s) = r * coordZ V hV s) ∧
    (∀ (U V : Opens M) (h : V ≤ U)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op U)) (y : V),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
          ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h).op s) y =
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s
          ⟨y.1, h y.2⟩) ∧
    (∀ (V : Opens M)
      (r : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj (op V))
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)) (y : V),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber (r • s) y =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) •
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y) ∧
    (∀ {V : Opens M} {s t : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)},
      (∀ y : V, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y =
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber t y) → s = t) ∧
    (∀ {A B C : Opens M} (h1 : A ≤ B) (h2 : B ≤ C)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op C)),
      (holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h1).op
          ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h2).op s) =
        (holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE (h1.trans h2)).op s) := by
  set Rcomm := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M with hRcommdef
  have hτa : (trivializationAt ℂ Z.Fiber x0).toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M ℂ 𝓘(ℂ, Fin d → ℂ) ω).maximalAtlas
        (TotalSpace ℂ Z.Fiber) := by
    apply StructureGroupoid.subset_maximalAtlas
    exact Set.mem_image_of_mem _ (trivialization_mem_atlas ℂ Z.Fiber x0)
  let coordZ : ∀ (V : Opens M),
      (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet →
      (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V) → Rcomm.obj.obj (op V) :=
    fun V hV s =>
      TauCeti.holomorphicStructureSheafModules.sectionsLinearEquiv
        𝓘(ℂ, Fin d → ℂ) M (op V)
        ((trivializationAt ℂ Z.Fiber x0).holomorphicSectionLinearEquiv
          (ContinuousLinearEquiv.refl ℂ ℂ) hτa hV s)
  have hcoord_apply : ∀ (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)),
      coordZ V hV s =
        TauCeti.holomorphicStructureSheafModules.sectionsLinearEquiv
          𝓘(ℂ, Fin d → ℂ) M (op V)
          ((trivializationAt ℂ Z.Fiber x0).holomorphicSectionLinearEquiv
            (ContinuousLinearEquiv.refl ℂ ℂ)
            hτa hV s) :=
    fun V hV s => rfl
  have hcoord_clm : ∀ (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)) (y : V),
      coordZ V hV s y =
        (trivializationAt ℂ Z.Fiber x0).continuousLinearMapAt ℂ y.1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y) := by
    intro V hV s y
    rw [hcoord_apply,
      TauCeti.holomorphicStructureSheafModules.sectionsLinearEquiv_apply,
      (trivializationAt ℂ Z.Fiber x0).holomorphicSectionLinearEquiv_apply
        (ContinuousLinearEquiv.refl ℂ ℂ) hτa hV s y,
      ContinuousLinearEquiv.refl_apply]
  have hbridge_restr : ∀ (U V : Opens M) (h : V ≤ U)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op U)) (y : V),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
          ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h).op s) y =
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s
          ⟨y.1, h y.2⟩ :=
    fun U V h s y => (holomorphicSectionSheaf_bridge d M ℂ ι' Z).2.1 U V (homOfLE h) s y
  have hbridge_smul : ∀ (V : Opens M) (r : Rcomm.obj.obj (op V))
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)) (y : V),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber (r • s) y =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) •
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y :=
    fun V r s y => (holomorphicSectionSheaf_bridge d M ℂ ι' Z).2.2.2 V r s y
  have hcoord_restrict : ∀ {U V : Opens M} (hU : U ≤ V)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)),
      coordZ U ((SetLike.coe_subset_coe.2 hU).trans hV)
          ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE hU).op s) =
        Rcomm.obj.map (homOfLE hU).op
          (coordZ V hV s) := by
    intro U V hU hV s
    ext y
    erw [hcoord_clm U ((SetLike.coe_subset_coe.2 hU).trans hV)
        ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE hU).op s) y,
      hbridge_restr V U hU s y,
      TauCeti.holomorphicStructureSheaf.map_apply,
      hcoord_clm V hV s ⟨y.1, hU y.2⟩]
  have hcoord_smul_apply : ∀ (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (r : Rcomm.obj.obj (op V)) (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)) (y : V),
      coordZ V hV (r • s) y =
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) *
          coordZ V hV s y := by
    intro V hV r s y
    calc coordZ V hV (r • s) y
        = (trivializationAt ℂ Z.Fiber x0).continuousLinearMapAt ℂ y.1
            ((TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) •
              TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y) := by
          rw [hcoord_clm V hV (r • s) y, hbridge_smul V r s y]
      _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) •
            coordZ V hV s y := by
          rw [map_smul, ← hcoord_clm V hV s y]
      _ = (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) M (op V) r y) *
            coordZ V hV s y := smul_eq_mul _ _
  have hcoord_smul : ∀ (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (r : Rcomm.obj.obj (op V)) (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)),
      coordZ V hV (r • s) =
        r * coordZ V hV s := by
    intro V hV r s
    ext y
    rw [hcoord_smul_apply V hV r s y, TauCeti.holomorphicStructureSheaf.mul_apply]
  have hsec_ext : ∀ {V : Opens M} {s t : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)},
      (∀ y : V, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y =
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber t y) → s = t :=
    fun {V} {s t} h => TauCeti.holomorphicSectionSheaf.ext h
  have hmap_trans : ∀ {A B C : Opens M} (h1 : A ≤ B) (h2 : B ≤ C)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op C)),
      (holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h1).op ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h2).op s) =
        (holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE (h1.trans h2)).op s := by
    intro A B C h1 h2 s
    apply hsec_ext
    intro y
    calc TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
          ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h1).op ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h2).op s)) y
        = TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE h2).op s) ⟨y.1, h1 y.2⟩ :=
          hbridge_restr B A h1 _ y
      _ = TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s
            ⟨y.1, h2 (h1 y.2)⟩ :=
          hbridge_restr C B h2 _ _
      _ = TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            ((holomorphicSectionSheaf d M ℂ ι' Z).val.map (homOfLE (h1.trans h2)).op s) y :=
          (hbridge_restr C A (h1.trans h2) s y).symm
  exact ⟨hcoord_clm, hcoord_restrict, hcoord_smul, hbridge_restr, hbridge_smul, hsec_ext, hmap_trans⟩

/-- Any binary multiplication morphism from the tensor product of the holomorphic
section sheaves of two scalar cores to that of their tensor core, satisfying the
pure-section pointwise product formula, is an isomorphism. -/
@[blueprint "HodgeAtoms.sectionTensorMultiplication_isIso"]
theorem sectionTensorMultiplication_isIso {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M]
    [SecondCountableTopology M] {ι κ : Type}
    (E : VectorBundleCore ℂ M ℂ ι) (D : VectorBundleCore ℂ M ℂ κ)
    [ContMDiffVectorBundle ω ℂ E.Fiber 𝓘(ℂ, Fin d → ℂ)]
    [ContMDiffVectorBundle ω ℂ D.Fiber 𝓘(ℂ, Fin d → ℂ)] :
    let ED := (TauCeti.FiniteRankBundleCore.tensor (lineBundleFiniteRankCore ℂ E.Fiber)
      (lineBundleFiniteRankCore ℂ D.Fiber)).core.congrModel
        (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))
    letI : TopologicalSpace ED.TotalSpace := VectorBundleCore.toTopologicalSpace ED
    letI : ED.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
      tensorLineBundleCore_isHolomorphic (X := M) (d := d) E.Fiber D.Fiber
    let Rcomm := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M
    let R := TauCeti.SheafOfModules.ringCatSheaf Rcomm
    letI : MonoidalCategory (SheafOfModules R) := inferInstance
    letI : (SheafOfModules.forget R).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal Rcomm
    ∀ μ : holomorphicSectionSheaf d M ℂ ι E ⊗ holomorphicSectionSheaf d M ℂ κ D ⟶
        holomorphicSectionSheaf d M ℂ M ED,
      (∀ (U : Opens M) (s : (holomorphicSectionSheaf d M ℂ ι E).val.obj (op U))
        (t : (holomorphicSectionSheaf d M ℂ κ D).val.obj (op U)) (x : U),
        (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ ED.Fiber
            ((μ.val.app (op U)).hom
              (((Functor.LaxMonoidal.μ (SheafOfModules.forget R) _ _).app (op U)).hom
                (s ⊗ₜ t))) x) =
          (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ E.Fiber s x) *
            (show ℂ from TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ D.Fiber t x)) →
      IsIso μ := by
  intro ED Rcomm R μ hμ
  let _ : TopologicalSpace ED.TotalSpace := VectorBundleCore.toTopologicalSpace ED
  let _ : ED.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    tensorLineBundleCore_isHolomorphic (X := M) (d := d) E.Fiber D.Fiber
  let _ : (SheafOfModules.forget R).LaxMonoidal :=
    TauCeti.SheafOfModules.forgetLaxMonoidal Rcomm
  -- The frame coordinate of a section over an open inside the chart at `x0`.
  have hτa : ∀ {ι' : Type} (Z : VectorBundleCore ℂ M ℂ ι')
      [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] (x0 : M),
      (trivializationAt ℂ Z.Fiber x0).toOpenPartialHomeomorph ∈
        (contMDiffFiberwiseLinear M ℂ 𝓘(ℂ, Fin d → ℂ) ω).maximalAtlas
          (TotalSpace ℂ Z.Fiber) := by
    intro ι' Z _ x0
    apply StructureGroupoid.subset_maximalAtlas
    exact Set.mem_image_of_mem _ (trivialization_mem_atlas ℂ Z.Fiber x0)
  -- The frame coordinate as an `O(V)`-linear equivalence.
  let cZ : ∀ {ι' : Type} (Z : VectorBundleCore ℂ M ℂ ι')
      [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] (x0 : M) (V : Opens M)
      (_ : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet),
      (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V) ≃ₗ[Rcomm.obj.obj (op V)]
        Rcomm.obj.obj (op V) :=
    fun {ι'} Z _ x0 V hV =>
      let e := ((trivializationAt ℂ Z.Fiber x0).holomorphicSectionLinearEquiv
          (ContinuousLinearEquiv.refl ℂ ℂ) (hτa Z x0) hV).trans
        (TauCeti.holomorphicStructureSheafModules.sectionsLinearEquiv
          𝓘(ℂ, Fin d → ℂ) M (op V))
      { toFun := fun s => e s
        invFun := fun f => e.symm f
        map_add' := fun s t => e.map_add s t
        map_smul' := fun r s => by
          rw [RingHom.id_apply, smul_eq_mul]
          exact (sectionTensorMultiplication_isIso_coordFacts (d := d) Z x0).2.2.1 V hV r s
        left_inv := fun s => e.symm_apply_apply s
        right_inv := fun f => e.apply_symm_apply f }
  have hcZ_apply : ∀ {ι' : Type} (Z : VectorBundleCore ℂ M ℂ ι')
      [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)] (x0 : M) (V : Opens M)
      (hV : (V : Set M) ⊆ (trivializationAt ℂ Z.Fiber x0).baseSet)
      (s : (holomorphicSectionSheaf d M ℂ ι' Z).val.obj (op V)) (y : V),
      cZ Z x0 V hV s y =
        Z.coordChange (Z.indexAt y.1) (Z.indexAt x0) y.1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y) := by
    intro ι' Z _ x0 V hV s y
    rw [show cZ Z x0 V hV s y = _ from
        (sectionTensorMultiplication_isIso_coordFacts (d := d) Z x0).1 V hV s y,
      Trivialization.continuousLinearMapAt_apply_of_mem ℂ _ (hV y.2)]
    show ((trivializationAt ℂ Z.Fiber x0) (TotalSpace.mk' ℂ y.1
      (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber s y))).2 = _
    simp only [VectorBundleCore.trivializationAt, ← VectorBundleCore.localTrivAt_def,
      VectorBundleCore.localTriv_apply]
  have hlin : ∀ (f : ℂ →L[ℂ] ℂ) (v : ℂ), f v = v * f 1 := by
    intro f v
    rw [← smul_eq_mul, ← map_smul]
    simp
  have hEDindex : ∀ y : M, ED.indexAt y = y :=
    fun y => VectorBundleCore.indexAt_congrModel _ _ y
  have hcc1ED : ∀ (x0 y : M), y ∈ (trivializationAt ℂ E.Fiber x0).baseSet →
      y ∈ (trivializationAt ℂ D.Fiber x0).baseSet →
      ED.coordChange (ED.indexAt y) (ED.indexAt x0) y 1 =
        E.coordChange (E.indexAt y) (E.indexAt x0) y 1 *
          D.coordChange (D.indexAt y) (D.indexAt x0) y 1 := by
    intro x0 y hyE hyD
    rw [hEDindex y, hEDindex x0]
    have h := tensorCore_coordChange_one M E.Fiber D.Fiber
      (FiberBundle.mem_baseSet_trivializationAt ℂ E.Fiber y) hyE
      (FiberBundle.mem_baseSet_trivializationAt ℂ D.Fiber y) hyD
    rw [chartTransition_coreFiber_coordChange E
        (FiberBundle.mem_baseSet_trivializationAt ℂ E.Fiber y) hyE,
      chartTransition_coreFiber_coordChange D
        (FiberBundle.mem_baseSet_trivializationAt ℂ D.Fiber y) hyD] at h
    exact h
  -- On an open inside the three charts at `x0`, the composite is bijective.
  have hbij : ∀ (x0 : M) (V : Opens M)
      (hVE : (V : Set M) ⊆ (trivializationAt ℂ E.Fiber x0).baseSet)
      (hVD : (V : Set M) ⊆ (trivializationAt ℂ D.Fiber x0).baseSet)
      (hVED : (V : Set M) ⊆ (trivializationAt ℂ ED.Fiber x0).baseSet),
      Function.Bijective (fun z => (μ.val.app (op V)).hom
        (((Functor.LaxMonoidal.μ (SheafOfModules.forget R) (holomorphicSectionSheaf d M ℂ ι E)
          (holomorphicSectionSheaf d M ℂ κ D)).app (op V)).hom z)) := by
    intro x0 V hVE hVD hVED
    let Φ := (TensorProduct.congr (cZ E x0 V hVE) (cZ D x0 V hVD)).trans
      (TensorProduct.lid (Rcomm.obj.obj (op V)) (Rcomm.obj.obj (op V)))
    let G := (cZ ED x0 V hVED).toAddMonoidHom.comp
      ((μ.val.app (op V)).hom.toAddMonoidHom.comp
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget R) (holomorphicSectionSheaf d M ℂ ι E)
          (holomorphicSectionSheaf d M ℂ κ D)).app (op V)).hom.toAddMonoidHom)
    have hfac : ∀ z, G z = Φ z := by
      intro z
      refine TensorProduct.inductionOn (motive := fun z => G z = Φ z) z (fun s t => ?_)
        (fun a b ha hb => (map_add G a b).trans
          ((congrArg₂ (· + ·) ha hb).trans (map_add Φ a b).symm))
      have hΦ : Φ (s ⊗ₜ t) = cZ E x0 V hVE s * cZ D x0 V hVD t := rfl
      refine Eq.trans ?_ hΦ.symm
      ext y
      rw [TauCeti.holomorphicStructureSheaf.mul_apply]
      show cZ ED x0 V hVED ((μ.val.app (op V)).hom
        (((Functor.LaxMonoidal.μ (SheafOfModules.forget R) (holomorphicSectionSheaf d M ℂ ι E)
          (holomorphicSectionSheaf d M ℂ κ D)).app (op V)).hom (s ⊗ₜ t))) y = _
      rw [hcZ_apply ED x0 V hVED _ y, hcZ_apply E x0 V hVE s y, hcZ_apply D x0 V hVD t y]
      refine (congrArg (ED.coordChange (ED.indexAt y.1) (ED.indexAt x0) y.1)
        (hμ V s t y)).trans ?_
      have key : ∀ a b : ℂ, ED.coordChange (ED.indexAt y.1) (ED.indexAt x0) y.1 (a * b) =
          E.coordChange (E.indexAt y.1) (E.indexAt x0) y.1 a *
            D.coordChange (D.indexAt y.1) (D.indexAt x0) y.1 b := by
        intro a b
        rw [hlin (ED.coordChange _ _ _), hlin (E.coordChange _ _ _),
          hlin (D.coordChange _ _ _), hcc1ED x0 y.1 (hVE y.2) (hVD y.2)]
        ring
      exact key _ _
    have hfun : (fun z => (μ.val.app (op V)).hom
        (((Functor.LaxMonoidal.μ (SheafOfModules.forget R) (holomorphicSectionSheaf d M ℂ ι E)
          (holomorphicSectionSheaf d M ℂ κ D)).app (op V)).hom z)) =
        fun z => (cZ ED x0 V hVED).symm (Φ z) := by
      funext z
      rw [← hfac z]
      exact ((cZ ED x0 V hVED).symm_apply_apply _).symm
    rw [hfun]
    exact (cZ ED x0 V hVED).symm.bijective.comp Φ.bijective
  -- The lax monoidal map `σ` is the sheafification unit followed by an isomorphism.
  let σ := Functor.LaxMonoidal.μ (SheafOfModules.forget R) (holomorphicSectionSheaf d M ℂ ι E)
    (holomorphicSectionSheaf d M ℂ κ D)
  have hσ : σ = (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app
        ((holomorphicSectionSheaf d M ℂ ι E).val ⊗ (holomorphicSectionSheaf d M ℂ κ D).val) ≫
      (SheafOfModules.forget R).map
        (SheafOfModules.tensorUnderlyingIso (holomorphicSectionSheaf d M ℂ ι E)
          (holomorphicSectionSheaf d M ℂ κ D)).inv := by
    rw [← TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
    exact TauCeti.SheafOfModules.forget_μ Rcomm _ _
  have hσi : PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology (TopCat.of M)) σ := by
    have hu := Stacks.PresheafOfModules.isLocallyInjective_sheafificationAdjunction_unit_app
      (J := Opens.grothendieckTopology (TopCat.of M)) (𝟙 R.obj)
      ((holomorphicSectionSheaf d M ℂ ι E).val ⊗ (holomorphicSectionSheaf d M ℂ κ D).val)
    have hi : Presheaf.IsLocallyInjective (Opens.grothendieckTopology (TopCat.of M))
        ((PresheafOfModules.toPresheaf R.obj).map ((SheafOfModules.forget R).map
          (SheafOfModules.tensorUnderlyingIso (holomorphicSectionSheaf d M ℂ ι E)
            (holomorphicSectionSheaf d M ℂ κ D)).inv)) := inferInstance
    rw [hσ]
    exact Stacks.isLocallyInjective_toPresheaf_map_comp _ _ _ hu hi
  have hσs : PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of M)) σ := by
    have hu := Stacks.PresheafOfModules.isLocallySurjective_sheafificationAdjunction_unit_app
      (J := Opens.grothendieckTopology (TopCat.of M)) (𝟙 R.obj)
      ((holomorphicSectionSheaf d M ℂ ι E).val ⊗ (holomorphicSectionSheaf d M ℂ κ D).val)
    have hi : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of M))
        ((PresheafOfModules.toPresheaf R.obj).map ((SheafOfModules.forget R).map
          (SheafOfModules.tensorUnderlyingIso (holomorphicSectionSheaf d M ℂ ι E)
            (holomorphicSectionSheaf d M ℂ κ D)).inv)) := inferInstance
    rw [hσ]
    exact Stacks.isLocallySurjective_toPresheaf_map_comp _ _ _ hu hi
  -- Opens inside the three charts at one point cover every open.
  let W : Opens (TopCat.of M) → Prop := fun V => ∃ x0 : M,
      (V : Set M) ⊆ (trivializationAt ℂ E.Fiber x0).baseSet ∧
      (V : Set M) ⊆ (trivializationAt ℂ D.Fiber x0).baseSet ∧
      (V : Set M) ⊆ (trivializationAt ℂ ED.Fiber x0).baseSet
  have hW : Stacks.Sites.CoversByProperty W (Opens.grothendieckTopology (TopCat.of M)) := by
    intro U
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    let B : Opens M := ⟨(trivializationAt ℂ E.Fiber x).baseSet ∩
        (trivializationAt ℂ D.Fiber x).baseSet ∩ (trivializationAt ℂ ED.Fiber x).baseSet,
      ((trivializationAt ℂ E.Fiber x).open_baseSet.inter
        (trivializationAt ℂ D.Fiber x).open_baseSet).inter
          (trivializationAt ℂ ED.Fiber x).open_baseSet⟩
    refine ⟨U ⊓ B, homOfLE inf_le_left,
      ⟨U ⊓ B, 𝟙 _, homOfLE inf_le_left,
        ⟨x, fun y hy => hy.2.1.1, fun y hy => hy.2.1.2, fun y hy => hy.2.2⟩,
        Category.id_comp _⟩, hx, ?_⟩
    exact ⟨⟨FiberBundle.mem_baseSet_trivializationAt ℂ E.Fiber x,
      FiberBundle.mem_baseSet_trivializationAt ℂ D.Fiber x⟩,
      FiberBundle.mem_baseSet_trivializationAt ℂ ED.Fiber x⟩
  have hiso : ∀ V, W V →
      IsIso (((PresheafOfModules.toPresheaf R.obj).map (σ ≫ μ.val)).app (op V)) := by
    rintro V ⟨x0, hVE, hVD, hVED⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hbij x0 V hVE hVD hVED
  have hgi : PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology (TopCat.of M))
      (σ ≫ μ.val) := Stacks.Sites.isLocallyInjective_of_isIso_app hW _ hiso
  have hgs : PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of M))
      (σ ≫ μ.val) := Stacks.Sites.isLocallySurjective_of_isIso_app hW _ hiso
  exact @Stacks.SheafOfModules.isIso_of_fac_of_isLocallyBijective _ _ _ _ _ _ _ σ (σ ≫ μ.val) μ
    rfl hσi hσs hgi hgs

end HodgeAtoms

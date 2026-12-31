module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Hironaka.Scheme.BlowUp.Defs
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.smooth_center_codimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle.conormal_local_section_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle.affine_projective_bundle_chart_of_linear_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_identification.normal_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.relative_dimension_d_pure_affine_charts.nonempty_affine_opens_pure_dimension_d_public.irreducible_pure_dimensional_of_topologicalKrullDim
import Hironaka.AnalyticSpace.KSpace
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import TauCeti.CategoryTheory.Sites.CommRingCat
import TauCeti.RingTheory.LocalRing.Basic


@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency.types false in
/-- For a smooth connected projective complex scheme and a smooth connected closed center of
codimension `r ≥ 2`, the conormal sheaf is locally free of rank `r`, and the exceptional divisor
of the blow-up is the native relative projective bundle of the conormal sheaf over the center.
Every point of the center has an affine open neighborhood on which the conormal sections have a
basis indexed by `Fin r`; on that open the native projective-bundle chart is
`Proj A[T₁, …, Tᵣ]`, with its structure map to `Spec A`. With the convention
`P(E) = Proj(Sym(Eᵛ))`, this is `P(N_{Z/X})` for
`N_{Z/X} = (I_Z/I_Z²)ᵛ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle"]
theorem HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (n r : ℕ) [SmoothOfRelativeDimension n fX]
    (hXdim : topologicalKrullDim X = (n : WithBot ℕ∞))
    [SmoothOfRelativeDimension (n - r) fZ]
    (hZdim : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞))
    (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ hC : Scheme.Modules.isFiniteLocallyFree I.subscheme
        (Scheme.Hom.conormal I.subschemeι).obj,
      ∃ qC : SheafOfModules.LocalGeneratorsData
          (Scheme.Hom.conormal I.subschemeι).obj,
        qC.IsLocallyFreeData ∧
        (∀ j, Nonempty ((qC.generators j).I ≃ Fin r)) ∧
      ∃ hQC : (Scheme.Hom.conormal I.subschemeι).obj.IsQuasicoherent,
            ∃ e : I.exceptionalDivisor.subscheme ≅
                @Scheme.Modules.projectiveBundle I.subscheme
                  (Scheme.Hom.conormal I.subschemeι).obj hQC,
              e.hom ≫
                  @Scheme.Modules.projectiveBundleπ I.subscheme
                    (Scheme.Hom.conormal I.subschemeι).obj hQC =
                (I.comapIso I.blowUpπ).hom ≫
                  pullback.snd I.blowUpπ I.subschemeι ∧
      letI : (Scheme.Hom.conormal I.subschemeι).obj.IsQuasicoherent := hQC
      ∀ z : I.subscheme, ∃ U : I.subscheme.affineOpens,
        z ∈ (U : I.subscheme.Opens) ∧
        Nonempty
          (Γ((Scheme.Hom.conormal I.subschemeι).obj, (U : I.subscheme.Opens)) ≃ₗ[
            Γ(I.subscheme, U)]
              (Fin r → Γ(I.subscheme, U))) ∧
        ∃ e : (AlgebraicGeometry.projectiveBundleFunctor
              (Scheme.Hom.conormal I.subschemeι).obj).obj U ≅
            AlgebraicGeometry.affineProjectiveBundle
              (Γ(I.subscheme, U)) (Fin r → Γ(I.subscheme, U)),
          e.hom ≫ AlgebraicGeometry.affineProjectiveBundle.π
              (Γ(I.subscheme, U)) (Fin r → Γ(I.subscheme, U)) =
            AlgebraicGeometry.affineProjectiveBundle.π
              (Γ(I.subscheme, U))
              (Γ((Scheme.Hom.conormal I.subschemeι).obj, (U : I.subscheme.Opens))) := by
  classical
  haveI : QuasiCompact fZ := by
    rw [← hcompat]
    infer_instance
  have hIrrX : IrreducibleSpace X :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced X).mp
      ‹AlgebraicGeometry.IsIntegral X›).1
  haveI : IrreducibleSpace X := hIrrX
  have hIrrZ : IrreducibleSpace I.subscheme :=
    ((AlgebraicGeometry.isIntegral_iff_irreducibleSpace_and_isReduced I.subscheme).mp
      ‹AlgebraicGeometry.IsIntegral I.subscheme›).1
  have hXpure0 : TauCeti.IsPureDimensional n X :=
    irreducible_pure_dimensional_of_topologicalKrullDim X n hIrrX hXdim
  have hXpure : TauCeti.IsPureDimensional ((n - r) + r) X := by
    simpa [Nat.sub_add_cancel hrn] using hXpure0
  have hZpure : TauCeti.IsPureDimensional (n - r) I.subscheme :=
    irreducible_pure_dimensional_of_topologicalKrullDim I.subscheme (n - r) hIrrZ hZdim
  obtain ⟨hC, qC, hqC, hqCrank, _, _, _, _, _⟩ :=
    HodgeAtoms.normal_rank X I.subscheme I.subschemeι (n - r) r fX fZ hcompat hr
      hXpure hZpure
  let qC' : SheafOfModules.LocalGeneratorsData
      (Scheme.Hom.conormal I.subschemeι).obj := {
    I := ULift qC.I
    X := fun j => qC.X j.down
    coversTop := by
      apply (Opens.coversTop_iff _ _).2
      apply le_antisymm le_top
      calc
        (⊤ : I.subscheme.Opens) = ⨆ i : qC.I, qC.X i :=
          ((Opens.coversTop_iff (U := qC.X)).1 qC.coversTop).symm
        _ ≤ ⨆ j : ULift qC.I, qC.X j.down :=
          iSup_le fun i => le_iSup_of_le (ULift.up i) le_rfl
    generators := fun j => qC.generators j.down
  }
  have hqC' : qC'.IsLocallyFreeData := ⟨fun j => hqC.isIso j.down⟩
  have hqCrank' : ∀ j, Nonempty ((qC'.generators j).I ≃ Fin r) :=
    fun j => hqCrank j.down
  letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨fX⟩
  let Xover : Over (Spec (.of ℂ)) := Over.mk fX
  haveI : IrreducibleSpace Xover.left := by
    change IrreducibleSpace X
    exact hIrrX
  haveI : ConnectedSpace Xover.left := IrreducibleSpace.connectedSpace Xover.left
  haveI : Smooth Xover.hom := by
    change Smooth fX
    infer_instance
  haveI : Smooth (I.subschemeι ≫ Xover.hom) := by
    change Smooth (I.subschemeι ≫ fX)
    rw [hcompat]
    infer_instance
  haveI : IrreducibleSpace I.subscheme := hIrrZ
  obtain ⟨r₀, hr₀, hcodim₀⟩ := HodgeAtoms.exists_codimension_of_smooth Xover I
  let η : I.subscheme := genericPoint I.subscheme
  have hHeight : topologicalKrullDim I.subscheme =
      (Order.height (I.subschemeι η) : WithBot ℕ∞) :=
    HodgeAtoms.topologicalKrullDim_eq_height_of_isClosedImmersion I.subschemeι
  have hheight : (Order.height (I.subschemeι η) : WithBot ℕ∞) =
      ((n - r : ℕ) : WithBot ℕ∞) := hHeight.symm.trans hZdim
  have hr₀η : (r₀ : ℕ∞) = Order.coheight (I.subschemeι η) := by
    simpa [η] using hr₀
  have hSpec : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) := inferInstance
  have hPresentation : LocallyOfFinitePresentation fX := inferInstance
  have hFiniteType : LocallyOfFiniteType fX :=
    (@LocallyOfFinitePresentation.iff_locallyOfFiniteType X (Spec (CommRingCat.of ℂ))
      fX hSpec).mp hPresentation
  haveI : LocallyOfFiniteType (X ↘ Spec (CommRingCat.of ℂ)) := by
    change LocallyOfFiniteType fX
    exact hFiniteType
  have hsum : ((r₀ : ℕ∞) : WithBot ℕ∞) +
      ((n - r : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    simpa only [← hr₀η, hheight, hXdim] using
      (TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
        (I.subschemeι η))
  have hsumENat : (r₀ : ℕ∞) + ((n - r : ℕ) : ℕ∞) = (n : ℕ∞) :=
    WithBot.coe_injective hsum
  have hsumCast : ((r₀ + (n - r) : ℕ) : ℕ∞) = (n : ℕ∞) := by
    simpa only [Nat.cast_add] using hsumENat
  have hsumNat : r₀ + (n - r) = n := WithTop.coe_injective hsumCast
  have hr₀r : r₀ = r := by omega
  have hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z) := by
    simpa only [hr₀r] using hcodim₀
  obtain ⟨hQC, e, he⟩ :=
    HodgeAtoms.exceptional_divisor_bundle I fX fZ hcompat r hr hcodim
  refine ⟨hC, qC', hqC', hqCrank', hQC, e, he, ?_⟩
  letI : (Scheme.Hom.conormal I.subschemeι).obj.IsQuasicoherent := hQC
  intro z
  obtain ⟨U, hzU, hsections⟩ :=
    HodgeAtoms.conormal_local_section_basis (Scheme.Hom.conormal I.subschemeι).obj
      qC' hqC' r hqCrank' z
  refine ⟨U, hzU, hsections, ?_⟩
  obtain ⟨eU, heU, -⟩ :=
    HodgeAtoms.affine_projective_bundle_chart_of_linear_equiv hsections.some
  exact ⟨eU, heU⟩

end

attribute [blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle"] HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle

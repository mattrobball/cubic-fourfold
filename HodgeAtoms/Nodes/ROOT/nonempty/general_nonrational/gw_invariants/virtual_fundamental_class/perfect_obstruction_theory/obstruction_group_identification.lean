module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.universal_stable_map_index_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_dual_hom_tensor_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_nodal_chart_projection_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_amp_canonical_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u


/-- Naturality in `J`, compatibility with affine base change `T₁ → T`, and vanishing outside
degrees `0` and `1` for an identification `Ext^i_{O_T}(Lg^* E, J) ≃+ H^i(C_T, f^* A ⊗ π_T^* J)`
associated to a family `π : U → M`, a target morphism `F : U → Y'`, a complex `E` on `M`, and a
sheaf `A` on `Y'`. -/
def dmObstructionGroupIdentificationFamily {S : Scheme.{u}} {moduli : StackOver S}
    {U Y' : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y')
    (E : Der[moduli.X]) (A : DifferentialStackModules Y') : Prop :=
  dmObstructionGroupIdentificationFamilyWith (moduli := moduli) π F hM hU hY E A none

/-- Transfer an additional comparison conclusion along a pointwise implication. -/
@[blueprint "stable_map_universal_square_with_transfer_extra_on_comparison"]
private theorem stableMapUniversalSquareWithTransferExtraOnComparison
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P Q : ∀ {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}), Prop}
    (hPQ : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (iU : (tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1))
      (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}),
      P p q h iU eAbs → Q p q h iU eAbs)
    (h : stableMapUniversalSquareWith Y n β none (some P)) :
    stableMapUniversalSquareWith Y n β none (some Q) := by
  rw [stableMapUniversalSquareWith_eq] at h ⊢
  rcases h with ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq, hData⟩
  rcases hData with ⟨hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC,
    hFaithful, hRepP, hRepQ, hFamily, hComparison⟩
  refine ⟨p₀, mp, hBG, hBS, hCG, hCS,
    iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hSliceM, hSliceB, hSliceC, hDM, hAlgB, hAlgC,
    hFaithful, hRepP, hRepQ, hFamily, ?_⟩
  rcases hComparison with ⟨hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπNaturality, hpNaturality, hSliceU, hAbsEquivalence,
    hFinal⟩
  rcases hFinal with ⟨hCell, hP⟩
  exact ⟨hUG, hUS, hDMDiagonal, hRepDiagonal, hEquivalence,
    iU, eAbs, eπ, ep', hπNaturality, hpNaturality, hSliceU, hAbsEquivalence,
    ⟨hCell, hPQ _ _ _ _ _ hP⟩⟩

/-- On a fixed comparison `p, q, iU, eAbs` with target lift `F` satisfying both the
onComparison condition and the full absolute lift condition (whose fibrewise equivalence
intertwines `π` with the tautological projection), the universal curve
`π` is proper, flat and of finite presentation with genus-zero fibres, the tangent index
`K` and its dual `E` have perfect amplitudes `[0, 1]` and `[-1, 0]`, `TY` is finite
locally free, and the dual base-change comparison is an isomorphism. -/
@[blueprint "obstruction_group_identification_perfect_on_comparison"]
private theorem obstructionGroupIdentificationPerfectOnComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F)
    (hFull : ∃ h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))),
      IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    let S : Scheme := Spec (.of ℂ)
    let moduli := stableMapDMRealization Y n β
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let Y' := schemeStack Y.scheme
    let y := schemeStackMap Y.structureMap
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y hS hY).structureMap).1
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := (derivedSheafMonoidalClosed (Ret[Y'])).some
    let tangent := (ihom Ω₀).obj (𝟙_ Der[Y'])
    let TY : DifferentialStackModules Y' := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
    let V := (dmStackDerivedPullback F hY hU).obj tangent
    let K := (unboundedTotalDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).obj V
    let E := relativeMapObstructionComplex F π hY hU hM Ω
    let comparison := structureSheafDerivedModuleEquivalence M hM
    let changeRings := comparison.choose_spec.choose_spec.choose
    let smallQ : CochainComplex (DifferentialStackModules M) ℤ ⥤
        DerivedCategory.{1} (DifferentialStackModules M) := DerivedCategory.Q
    let largeQ : CochainComplex (DifferentialStackModules M) ℤ ⥤
        @DerivedCategory.{2} (DifferentialStackModules M) _ _
          (HasDerivedCategory.standard _) :=
      @DerivedCategory.Q (DifferentialStackModules M) _ _
        (HasDerivedCategory.standard _)
    let changeUniverse := Localization.uniq smallQ largeQ
      (HomologicalComplex.quasiIso (DifferentialStackModules M) (ComplexShape.up ℤ))
    let transfer := changeUniverse.functor ⋙ changeRings.inverse
    IsProperStack π ∧
    IsRepresentableWith (HoldsViaSome (@AlgebraicGeometry.Flat ⊓ @LocallyOfFinitePresentation)) π ∧
    (∀ (k : Type) [Field k] [IsAlgClosed k]
      (x : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M),
      ∃ (R : SpaceRep π x) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ PrestableFamily d ∧ GenusZero d) ∧
    perfectAmplitudeZeroOne M.toSchPseudofunctor (transfer.obj K) ∧
    etaleLocalPerfectPresentation M.toSchPseudofunctor (transfer.obj E) (-1) 0 ∧
    Nonempty ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY ≅
      tangent) ∧
    SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y'.toSchPseudofunctor)) TY ∧
    (letI := (derivedSheafMonoidalClosed (Ret[M])).some
     Nonempty (E ≅ (ihom K).obj (𝟙_ Der[M]))) ∧
    ∀ (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli),
      let T' := schemeStack T.left
      let g' : StackInGroupoids.Hom T' M := g.left
      let P := twoFibreProductStack π g'
      let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g'
      let πT : StackInGroupoids.Hom P T' := TauCeti.Stack.twoFiberProduct.snd π g'
      let f : StackInGroupoids.Hom P Y' := r.vcomp F
      let hT := schemeStack_isDeligneMumford T.left
      let hP := dmStackFibreProduct_isDeligneMumford π g' hU hM hT
      let RT := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism πT hT hP)
      let KT := RT.obj ((dmStackDerivedPullback f hY hP).obj tangent)
      let pullbackComp := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose
        hY hU hP F r
      let baseChange :=
        (dmDerivedBaseChangeComparison π g' hU hM hT hP).app V ≫
          RT.map (pullbackComp.inv.app tangent)
      let Lg := dmStackDerivedPullback g' hM hT
      letI := (derivedSheafMonoidalClosed (Ret[M])).some
      letI := (derivedSheafMonoidalClosed (Ret[T'])).some
      letI : Lg.Braided := pullback_symmetric_monoidal _ _
        (inducedEtaleRingedToposMorphism g' hM hT)
      ∃ hBC : IsIso baseChange,
        haveI := hBC
        IsIso (monoidalInternalDualComparison Lg K ≫
          (MonoidalClosed.pre (inv baseChange)).app (𝟙_ Der[T'])) := by
  dsimp only
  obtain ⟨hProper, hFlatFP⟩ := nodalSchemeCharts_proper_flat_fp
    (TauCeti.Stack.twoFiberProduct.fst p q) hU hM hc
  rcases hFull with ⟨hC, hFullLift⟩
  have hFibre := universalStableMapLift_genusZeroFibres Y n β p q hM hU hC F hFullLift hc
  obtain ⟨hPerfK, hPerfE, hBC⟩ :=
    universalStableMapIndexBounds Y n β p q hM hU hY hS hProper hFlatFP F hFibre
  obtain ⟨hSingle, hTYfin⟩ :=
    smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap hY hS
  exact ⟨hProper, hFlatFP, hFibre, hPerfK, hPerfE, hSingle, hTYfin, ⟨Iso.refl _⟩, hBC⟩


end HodgeAtoms.Stack

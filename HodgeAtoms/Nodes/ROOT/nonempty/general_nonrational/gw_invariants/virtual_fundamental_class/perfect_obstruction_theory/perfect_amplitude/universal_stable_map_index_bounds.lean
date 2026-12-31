module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.universal_stable_map_tangent_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_presentation_of_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_presentation_of_derived_dual
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Given the universal-curve geometry and its universal target map, the derived tangent index
has amplitude `[0,1]`, its dual has amplitude `[-1,0]`, and the dual base-change comparison is
an isomorphism for every base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.universal_stable_map_index_bounds"]
theorem universalStableMapIndexBounds
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (hProper : IsProperStack (TauCeti.Stack.twoFiberProduct.fst p q))
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      (TauCeti.Stack.twoFiberProduct.fst p q))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (x : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (stableMapDMRealization Y n β).X),
      ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst p q) x) (D : Scheme.{0})
        (d : D ⟶ Spec (.of k)) (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ PrestableFamily d ∧ GenusZero d) :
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
    perfectAmplitudeZeroOne M.toSchPseudofunctor (transfer.obj K) ∧
    etaleLocalPerfectPresentation M.toSchPseudofunctor (transfer.obj E) (-1) 0 ∧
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
  intro S moduli M U π Y' y Ω Ω₀ tangent V K E comparison changeRings smallQ
    largeQ changeUniverse transfer
  obtain ⟨A, B', δ, hA, hB, ⟨eKD⟩, hamp, hbaseChange⟩ :=
    universalStableMapTangentIndex Y n β p q hM hU hY hS hProper hFlatFP F hFibre
  have hinv := etaleDerivedModuleEquivalence_inverse M hM
  dsimp only at hinv
  have htr : perfectAmplitudeZeroOne M.toSchPseudofunctor (transfer.obj K) := by
    rw [perfectAmplitudeZeroOne_iff] at hamp ⊢
    refine etaleLocalPerfectPresentation_of_iso _ _ _ 0 1 ?_ hamp
    exact eqToIso (by rw [hinv])
  have hdual23 : etaleLocalPerfectPresentation M.toSchPseudofunctor
      (transfer.obj E) (-1) 0 := by
    have hp := etaleLocalPerfectPresentation_derivedDual M hM δ hA hB K eKD
    refine etaleLocalPerfectPresentation_of_iso _ _ _ (-1) 0 ?_ hp
    exact eqToIso (by rw [hinv]) ≪≫
      transfer.mapIso (eqToIso (relativeMapObstructionComplex_eq F π hY hU hM Ω).symm)
  refine ⟨htr, hdual23, ?_⟩
  intro T g T' g' P r πT f hT hP RT KT pullbackComp baseChange Lg
  have hBC : IsIso baseChange := hbaseChange T g
  refine ⟨hBC, ?_⟩
  haveI := hBC
  letI := (derivedSheafMonoidalClosed (Ret[M])).some
  letI := (derivedSheafMonoidalClosed (Ret[T'])).some
  letI : Lg.Braided := pullback_symmetric_monoidal _ _
    (inducedEtaleRingedToposMorphism g' hM hT)
  exact isIso_dualComparison_of_two_term M δ hA hB hM K eKD Lg KT baseChange

end HodgeAtoms.Stack

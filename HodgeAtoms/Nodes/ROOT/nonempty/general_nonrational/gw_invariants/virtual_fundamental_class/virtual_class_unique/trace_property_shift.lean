module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_twist
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.derived_unit_shift
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.projection_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.unit_flat_terms
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Monoidal

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MonoidalCategory MonoidalClosed
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe v u v' u'

/-- The property "`g ↦ R g ≫ tr` is bijective" for a trace system passes along any isomorphism
of sources. -/
@[blueprint "HodgeAtoms.Stack.bijective_traceProperty_of_iso_source"]
theorem bijective_traceProperty_of_iso_source
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (R : C ⥤ D) {H Y Y' : C} {U : D} (tr : R.obj H ⟶ U) (e : Y ≅ Y')
    (h : Function.Bijective (fun f : Y ⟶ H => R.map f ≫ tr)) :
    Function.Bijective (fun g : Y' ⟶ H => R.map g ≫ tr) := by
  constructor
  · intro g₁ g₂ hg
    apply (cancel_epi e.hom).mp
    apply h.injective
    change R.map g₁ ≫ tr = R.map g₂ ≫ tr at hg
    calc R.map (e.hom ≫ g₁) ≫ tr
        = R.map e.hom ≫ (R.map g₁ ≫ tr) := by
          rw [Functor.map_comp, Category.assoc]
      _ = R.map e.hom ≫ (R.map g₂ ≫ tr) := by rw [hg]
      _ = R.map (e.hom ≫ g₂) ≫ tr := by
          rw [Functor.map_comp, Category.assoc]
  · intro t
    obtain ⟨f, hf⟩ := h.surjective (R.map e.hom ≫ t)
    change R.map f ≫ tr = R.map e.hom ≫ t at hf
    refine ⟨e.inv ≫ f, ?_⟩
    calc R.map (e.inv ≫ f) ≫ tr
        = R.map e.inv ≫ (R.map f ≫ tr) := by
          rw [Functor.map_comp, Category.assoc]
      _ = R.map e.inv ≫ (R.map e.hom ≫ t) := by rw [hf]
      _ = (R.map e.inv ≫ R.map e.hom) ≫ t := by rw [Category.assoc]
      _ = t := by
          rw [← Functor.map_comp, Iso.inv_hom_id]
          simp

section SinglePullbackFlat

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : Sheaf.RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The single-degree derived pullback comparison is an isomorphism for a flat module in any
degree. -/
@[blueprint "HodgeAtoms.Stack.singlePullbackIsIsoOfFlat"]
theorem singlePullbackIsIsoOfFlat
    (M : SheafOfModules.{w} (ringCatSheaf R)) (hFlat : Flat.{w} R M) (n : ℤ) :
    IsIso (ringedToposSinglePullbackComparison φ n M) := by
  haveI := hFlat.1
  haveI := hFlat.2
  let ModA := SheafOfModules.{w} (ringCatSheaf R)
  let ModB := SheafOfModules.{w} (ringCatSheaf S)
  let F' := Sheaf.modulePullback R S φ
  haveI : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let L := Sheaf.ringedToposTotalLeftPullback R S φ
  let Xc := (CochainComplex.singleFunctor ModA n).obj M
  have hXflat : ∀ i : ℤ, Flat.{w} R (Xc.X i) := by
    intro i
    by_cases hin : i = n
    · rw [hin]
      have hX0 : Xc.X n = M :=
        HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) n M
      rw [hX0]
      exact hFlat
    · have hz : IsZero (Xc.X i) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i hin
      exact Sheaf.isZero_flat R (Xc.X i) hz
  have hXkflat : CochainComplex.IsKFlat Xc :=
    CochainComplex.isKFlat_single_of_flat M n
  have hcochain : IsIso ((Sheaf.ringedToposPullbackCochainComparison R S φ).app Xc) :=
    Sheaf.cochainComparison_isIso_of_flat_kflat R S φ Xc hXflat hXkflat
  haveI := hcochain
  have hcmp : ringedToposSinglePullbackComparison φ n M =
      L.map ((DerivedCategory.singleFunctorIsoCompQ ModA n).hom.app M) ≫
      (Sheaf.ringedToposPullbackCochainComparison R S φ).app Xc ≫
      (DerivedCategory.Q (C := ModB)).map
        ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) n).hom.app M) ≫
      (DerivedCategory.singleFunctorIsoCompQ ModB n).inv.app (F'.obj M) := by
    rfl
  rw [hcmp]
  infer_instance

end SinglePullbackFlat

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512 in
/-- Property (i) of the trace-pair comparison for the shifted sources `V[1]`, assuming that the
trace-induced duality morphism at `V[0]` is an isomorphism: for a finite locally free sheaf `V`
on the source, the map `g ↦ Rf_*(g) ≫ D.trace` from `Hom(V[1], D.line[-1])` to
`Hom(Rf_* V[1], O_S)` is bijective. -/
@[blueprint "HodgeAtoms.Stack.traceProperty_shift_of_isIso_delta"]
theorem traceProperty_shift_of_isIso_delta
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    {tr : SchemeNodalTraceFamily.{u}} (D : NodalTraceData f hX hS tr)
    (V : SheafOfModules.{u + 1} (Oet[X]))
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (hδ : letI := smallEtaleHasDerivedCategory X
      letI := smallEtaleHasDerivedCategory S
      IsIso (HodgeAtoms.etaleNodalTraceDuality f hX hS
        ((DerivedCategory.singleFunctor (Mod[X]) 0).obj V)
        ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.line) D.trace)) :
    ∀ (hAdd : (CategoryTheory.Sheaf.moduleDirectImage
        (HodgeAtoms.Stack.inducedEtaleRingedToposMorphism f hS hX)).Additive),
    letI := smallEtaleHasDerivedCategory X
    letI := smallEtaleHasDerivedCategory S
    letI := hAdd
    Function.Bijective (fun g :
        (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj V ⟶
          (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.line =>
      (unboundedTotalDirectImage
        (@HodgeAtoms.Stack.inducedEtaleRingedToposMorphism.{u} (X' := X) (X := S)
          f hS hX)).map g ≫ D.trace) := by
  intro hAdd
  letI := smallEtaleHasDerivedCategory X
  letI := smallEtaleHasDerivedCategory S
  letI := hAdd
  let A := (DerivedCategory.singleFunctor (Mod[X]) 0).obj V
  let H := (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj D.line
  let E := inducedEtaleRingedToposMorphism f hS hX
  let SS := Ring[S]
  let SX := Ring[X]
  let Kv : CochainComplex (Mod[X]) ℤ :=
    (HomologicalComplex.single (Mod[X]) (ComplexShape.up ℤ) 0).obj V
  have hKvzero : ∀ i : ℤ, (i < (0 : ℤ) ∨ (0 : ℤ) < i) → IsZero (Kv.X i) := by
    intro i hi
    have hi0 : i ≠ 0 := by omega
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V i hi0
  have hKvfree : ∀ i : ℤ, (0 : ℤ) ≤ i → i ≤ (0 : ℤ) →
      SheafOfModules.isFiniteLocallyFree (Oet[X]) (Kv.X i) := by
    intro i hi0 hi1
    have hi : i = 0 := by omega
    subst hi
    have hKX0 : Kv.X (0 : ℤ) = V :=
      HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0 V
    rw [hKX0]
    exact hV
  letI := derivedSheafMonoidalClosedData SX
  letI := derivedSheafMonoidalClosedData SS
  let L := ringedToposTotalLeftPullback SS SX E
  letI : L.Braided := pullback_symmetric_monoidal SS SX E
  let R := unboundedTotalDirectImage E
  let adj := (derivedPullbackDirectImageAdjunction SS SX E).derivedAdj
  let Eobj := DerivedCategory.Q.obj ((sheafCochainDual SX).obj (op Kv))
  letI : ExactPairing Eobj A := by
    have hpair := derivedQExactPairingOfBoundedFiniteLocallyFree
      SX Kv (0 : ℤ) (0 : ℤ) hKvzero hKvfree
    have hQ : DerivedCategory.Q.obj Kv = A := by
      dsimp [A, Kv]
    rw [hQ] at hpair
    exact hpair
  have hδ' : IsIso (HodgeAtoms.traceDualityMorphism
      adj (HodgeAtoms.Stack.traceEvalPair A H) D.trace) := by
    have hδ_eq : etaleNodalTraceDuality f hX hS A H D.trace =
        HodgeAtoms.traceDualityMorphism
          adj (HodgeAtoms.Stack.traceEvalPair A H) D.trace :=
      etaleNodalTraceDuality_eq_traceDualityMorphism f hX hS A H D.trace
    rw [hδ_eq] at hδ
    exact hδ
  let uS : SheafOfModules.{u + 1} (Oet[S]) := SheafOfModules.unit (ringCatSheaf SS)
  let uX : SheafOfModules.{u + 1} (Oet[X]) := SheafOfModules.unit (ringCatSheaf SX)
  let K0 := (DerivedCategory.singleFunctor (Mod[S]) 0).obj uS
  let B0 := (DerivedCategory.singleFunctor (Mod[S]) (-1)).obj uS
  have e0S : 𝟙_ (DerivedCategory (Mod[S])) ≅ K0 :=
    (DerivedCategory.quotientCompQhIso (Mod[S])).app
      (HomologicalComplex.tensorUnit (Mod[S]) (ComplexShape.up ℤ))
  have hK0 : IsIso (adj.homEquiv (R.obj A ⊗ K0) (A ⊗ L.obj K0)
      ((Functor.Monoidal.μIso L (R.obj A) K0).inv ≫
        (adj.counit.app A ⊗ₘ 𝟙 (L.obj K0)))) := by
    refine HodgeAtoms.isIso_projection_of_invertible_public
      (L := L) (adj := adj) (E := A) (K := K0)
      (K' := 𝟙_ (DerivedCategory (Mod[S]))) ?_ ?_
    · exact (ρ_ K0) ≪≫ e0S.symm
    · exact (λ_ K0) ≪≫ e0S.symm
  obtain ⟨U, U', ⟨eU⟩, ⟨eU'⟩, ⟨eSU⟩⟩ :=
    HodgeAtoms.exists_invertible_single_iso SS uS (-1)
  have hπ : IsIso (adj.homEquiv (R.obj A ⊗ B0) (A ⊗ L.obj B0)
      ((Functor.Monoidal.μIso L (R.obj A) B0).inv ≫
        (adj.counit.app A ⊗ₘ 𝟙 (L.obj B0)))) := by
    refine HodgeAtoms.isIso_projection_tensor_of_invertible
      (L := L) (adj := adj) (E := A) (K := K0) (K' := U) (K'' := U') (K₁ := B0)
      ?_ ?_ ?_ hK0
    · exact eU
    · exact eU'
    · exact eSU
  have hbij0 : Function.Bijective (fun g : A ⊗ L.obj B0 ⟶ H => R.map g ≫ D.trace) :=
    bijective_comp_traceDuality_iso_twist (L := L) (R := R) (adj := adj)
      (X := A) (H := H) (E := Eobj) (tr := D.trace) hδ' B0 hπ
  have hFlatUnit : Flat.{u + 1} SS uS := by
    simpa [HomologicalComplex.tensorUnit] using (unit_flat_terms SS 0)
  have hcmpIso : IsIso (ringedToposSinglePullbackComparison E (-1) uS) := by
    let ModA := SheafOfModules.{u + 1} (ringCatSheaf SS)
    let ModB := SheafOfModules.{u + 1} (ringCatSheaf SX)
    let F' := Sheaf.modulePullback SS SX E
    haveI : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso SS SX E).choose
    let Ld := Sheaf.ringedToposTotalLeftPullback SS SX E
    let Xc := (CochainComplex.singleFunctor ModA (-1)).obj uS
    haveI := hFlatUnit.1
    haveI := hFlatUnit.2
    have hXflat : ∀ i : ℤ, Flat.{u + 1} SS (Xc.X i) := by
      intro i
      by_cases hin : i = -1
      · rw [hin]
        have hX0 : Xc.X (-1 : ℤ) = uS :=
          HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) (-1) uS
        rw [hX0]
        exact hFlatUnit
      · have hz : IsZero (Xc.X i) :=
          HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) uS i hin
        exact Sheaf.isZero_flat SS (Xc.X i) hz
    have hXkflat : CochainComplex.IsKFlat Xc :=
      CochainComplex.isKFlat_single_of_flat uS (-1)
    have hcochain : IsIso ((Sheaf.ringedToposPullbackCochainComparison SS SX E).app Xc) :=
      Sheaf.cochainComparison_isIso_of_flat_kflat SS SX E Xc hXflat hXkflat
    haveI := hcochain
    have hcmp : ringedToposSinglePullbackComparison E (-1) uS =
        Ld.map ((DerivedCategory.singleFunctorIsoCompQ ModA (-1)).hom.app uS) ≫
        (Sheaf.ringedToposPullbackCochainComparison SS SX E).app Xc ≫
        (DerivedCategory.Q (C := ModB)).map
          ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) (-1)).hom.app uS) ≫
        (DerivedCategory.singleFunctorIsoCompQ ModB (-1)).inv.app (F'.obj uS) := by
      rfl
    rw [hcmp]
    infer_instance
  let eCmp : L.obj B0 ≅
      (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj
        ((Sheaf.modulePullback SS SX E).obj uS) :=
    asIso (ringedToposSinglePullbackComparison E (-1) uS)
  obtain ⟨ε, -⟩ := exists_modulePullbackUnitIso SS SX E
  let ePb : (Sheaf.modulePullback SS SX E).obj uS ≅ uX := ε.symm
  let eL : L.obj B0 ≅ (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj uX :=
    eCmp ≪≫ (DerivedCategory.singleFunctor (Mod[X]) (-1)).mapIso ePb
  let eShU : (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj uX ≅
      ((DerivedCategory.singleFunctor (Mod[X]) 0).obj uX)⟦(1 : ℤ)⟧ :=
    (((DerivedCategory.singleFunctors (Mod[X])).shiftIso (1 : ℤ) (-1) 0 (by omega)).app uX).symm
  let e0X : (DerivedCategory.singleFunctor (Mod[X]) 0).obj uX ≅
      𝟙_ (DerivedCategory (Mod[X])) :=
    ((DerivedCategory.quotientCompQhIso (Mod[X])).app
      (HomologicalComplex.tensorUnit (Mod[X]) (ComplexShape.up ℤ))).symm
  let eLfinal : L.obj B0 ≅ (𝟙_ (DerivedCategory (Mod[X])))⟦(1 : ℤ)⟧ :=
    eL ≪≫ eShU ≪≫ (shiftFunctor (DerivedCategory (Mod[X])) (1 : ℤ)).mapIso e0X
  obtain ⟨eTS⟩ := HodgeAtoms.nonempty_derivedTensor_shift_iso
    (R := SX) A (𝟙_ (DerivedCategory (Mod[X]))) (1 : ℤ)
  let eA : A ⊗ L.obj B0 ≅ (DerivedCategory.singleFunctor (Mod[X]) (-1)).obj V :=
    (Iso.refl A ⊗ᵢ eLfinal) ≪≫ eTS ≪≫
      (shiftFunctor (DerivedCategory (Mod[X])) (1 : ℤ)).mapIso (ρ_ A) ≪≫
      ((DerivedCategory.singleFunctors (Mod[X])).shiftIso (1 : ℤ) (-1) 0 (by omega)).app V
  exact bijective_traceProperty_of_iso_source R D.trace eA hbij0


end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.Algebra.Homology.CochainComplex.ScaleDifferential
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat

@[expose] public noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace HodgeAtoms

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1
attribute [local instance]
  instAdditiveSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingModulePullback
  instHasLeftDerivedFunctorHomotopyCategoryIntSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingUpDerivedCategoryCompMapHomotopyCategoryModulePullbackQhQuasiIso

/-- For a finite locally free sheaf `V` of modules on the small étale site of a stack and an
invertible sheaf `L`, the sheaf `W = 𝓗om(V, 𝒪) ⊗ L` is finite locally free, and the complex
`𝓗om(V[0], 𝟙) ⊗ L[-1]` in the derived category is isomorphic to `W[-1]`. The point is that
the internal dual of a vector bundle placed in degree zero is computed by the ordinary sheaf
dual placed in degree zero. -/
theorem dualSingleShiftIso {X : StackInGroupoids.{0}}
    (V L : Mod[X])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    (hL : TauCeti.SheafOfModules.IsInvertible (R := Oet[X]) L) :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    let W : Mod[X] := (ihom V).obj (𝟙_ (Mod[X])) ⊗ L
    SheafOfModules.isFiniteLocallyFree (Oet[X]) W ∧
      Nonempty (((ihom ((Single[X]).obj V)).obj (𝟙_ (Db[X])) ⊗ (Shift[X]).obj L) ≅
        (Shift[X]).obj W) := by
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  let W : Mod[X] := (ihom V).obj (𝟙_ (Mod[X])) ⊗ L
  -- The dual of `V` is finite locally free.
  have hVdual : SheafOfModules.isFiniteLocallyFree (Oet[X]) ((ihom V).obj (𝟙_ (Mod[X]))) := by
    haveI : V.IsLocallyFree := hV.1
    haveI : V.IsFinitePresentation := hV.2
    haveI : V.IsFiniteType := inferInstance
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit V
  -- The invertible sheaf `L` is finite locally free.
  have hLflf : SheafOfModules.isFiniteLocallyFree (Oet[X]) L := by
    obtain ⟨q, hq⟩ := hL.exists_isInvertible
    haveI : L.IsLocallyFree := by haveI := hL; infer_instance
    haveI : q.IsLocallyFreeData := hq.isLocallyFreeData
    haveI : q.IsFiniteType := by
      constructor
      intro i₀
      haveI := hq.basisSubsingleton i₀
      constructor
      infer_instance
    exact ⟨q.isLocallyFree, q.isFinitePresentation⟩
  -- Hence the tensor product is finite locally free.
  have hW : SheafOfModules.isFiniteLocallyFree (Oet[X]) W := by
    haveI : ((ihom V).obj (𝟙_ (Mod[X]))).IsLocallyFree := hVdual.1
    haveI : ((ihom V).obj (𝟙_ (Mod[X]))).IsFinitePresentation := hVdual.2
    haveI : L.IsLocallyFree := hLflf.1
    haveI : L.IsFinitePresentation := hLflf.2
    haveI : ((ihom V).obj (𝟙_ (Mod[X])) ⊗ L).IsLocallyFree := inferInstance
    haveI : ((ihom V).obj (𝟙_ (Mod[X])) ⊗ L).IsFinitePresentation := inferInstance
    exact ⟨inferInstanceAs ((ihom V).obj (𝟙_ (Mod[X])) ⊗ L).IsLocallyFree,
      inferInstanceAs ((ihom V).obj (𝟙_ (Mod[X])) ⊗ L).IsFinitePresentation⟩
  refine ⟨hW, ?_⟩
  -- The bounded complex `V` placed in degree `0` has the dual pairing of
  -- `derivedQExactPairingOfBoundedFiniteLocallyFree` with its signed termwise dual.
  let K0 : CochainComplex (Mod[X]) ℤ := (CochainComplex.singleFunctor (Mod[X]) 0).obj V
  have hK0 : ∀ i, (i < 0 ∨ 0 < i) → IsZero (K0.X i) := by
    intro i hi
    by_cases h : i = 0
    · subst h; omega
    · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V i (by omega)
  have hK0free : ∀ i, 0 ≤ i → i ≤ 0 →
      SheafOfModules.isFiniteLocallyFree (Oet[X]) (K0.X i) := by
    intro i h1 h2
    have h0 : i = 0 := by omega
    subst h0
    exact hV
  let hp := derivedQExactPairingOfBoundedFiniteLocallyFree (Ring[X]) K0 0 0 hK0 hK0free
  letI := hp
  -- Transport the pairing to the derived single of `V`.
  let e := (DerivedCategory.singleFunctorIsoCompQ (Mod[X]) 0).app V
  let e' : (Single[X]).obj V ≅ DerivedCategory.Q.obj K0 := e
  letI hp' : ExactPairing (DerivedCategory.Q.obj ((sheafCochainDual (Ring[X])).obj (op K0)))
    ((Single[X]).obj V) := exactPairingCongrRight e'
  -- The internal hom from the derived single into the unit is the signed termwise dual.
  let iso₁ : ((ihom ((Single[X]).obj V)).obj (𝟙_ (Db[X]))) ≅
      DerivedCategory.Q.obj ((sheafCochainDual (Ring[X])).obj (op K0)) :=
    TauCeti.ihomUnitIso _ ((Single[X]).obj V)
  -- A complex isomorphism between the signed termwise dual of `K0` and the single of the
  -- ordinary dual `(ihom V).obj (𝟙_ _)` in degree `0`.
  let V' : Mod[X] := (ihom V).obj (𝟙_ (Mod[X]))
  let C₁ := (sheafCochainDual (Ring[X])).obj (op K0)
  let C₂ := (CochainComplex.singleFunctor (Mod[X]) 0).obj V'
  have hihom : ∀ M : Mod[X], IsZero M → ∀ N : Mod[X], IsZero ((ihom M).obj N) := by
    intro M hM N
    rw [IsZero.iff_id_eq_zero]
    apply MonoidalClosed.uncurry_injective
    exact ((tensorRight _).map_isZero hM).eq_of_src _ _
  have eD : ∀ i, C₁.X i ≅ (ihom (K0.X (-i))).obj (𝟙_ (Mod[X])) := fun i =>
    CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i
  have hzero₁ : ∀ i : ℤ, i ≠ 0 → IsZero (C₁.X i) := by
    intro i h
    have hKi : IsZero (K0.X (-i)) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V (-i) (by omega)
    exact (hihom _ hKi _).of_iso (eD i)
  have hzero₂ : ∀ i : ℤ, i ≠ 0 → IsZero (C₂.X i) := fun i h =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V' i h
  have hterm₀ : C₁.X 0 ≅ V' := (eD 0).trans (Iso.refl _)
  let f : ∀ i, C₁.X i ≅ C₂.X i := fun i => by
    by_cases h : i = 0
    · subst h
      exact hterm₀.trans (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 V').symm
    · exact IsZero.iso (hzero₁ i h) (hzero₂ i h)
  have hf : ∀ i j, (ComplexShape.up ℤ).Rel i j →
      (f i).hom ≫ C₂.d i j = C₁.d i j ≫ (f j).hom := by
    intro i j h
    by_cases hi : i = 0
    · subst hi
      have hj : j = 1 := (by simpa [ComplexShape.up_Rel] using h : (1 : ℤ) = j).symm
      subst hj
      exact (hzero₂ 1 (by omega)).eq_of_tgt _ _
    · exact (hzero₁ i hi).eq_of_src _ _
  let φ : C₁ ≅ C₂ := HomologicalComplex.Hom.isoOfComponents f hf
  -- Compose the three isomorphisms and tensor with the shifted line.
  let iso₄ : ((ihom ((Single[X]).obj V)).obj (𝟙_ (Db[X]))) ≅ (Single[X]).obj V' :=
    iso₁.trans ((DerivedCategory.Q.mapIso φ).trans
      ((DerivedCategory.singleFunctorIsoCompQ (Mod[X]) 0).app V').symm)
  have hVdualFlat := CategoryTheory.Sheaf.isFiniteLocallyFree_flat (Ring[X]) V' hVdual
  have hLflfFlat := CategoryTheory.Sheaf.isFiniteLocallyFree_flat (Ring[X]) L hLflf
  haveI := hVdualFlat
  haveI := hLflfFlat
  exact ⟨(MonoidalCategory.whiskerRightIso iso₄ ((Shift[X]).obj L)).trans
    (ringedSiteDerivedSingleTensorIso (Ring[X]) V' L (-1) hVdualFlat hLflfFlat)⟩

end HodgeAtoms

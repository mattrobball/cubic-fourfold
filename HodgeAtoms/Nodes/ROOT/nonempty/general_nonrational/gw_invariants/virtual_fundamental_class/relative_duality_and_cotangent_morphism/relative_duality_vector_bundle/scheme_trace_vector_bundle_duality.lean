module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeDerivedDualOfSingleIso
import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatPushforwardPerfect
import StacksFrontier.AlgebraicGeometry.Perfect.VectorBundleComparison
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxUnique
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeDerivedPerfectDualizable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.bijective_comp_traceDualityMorphism
import StacksFrontier.AlgebraicGeometry.Perfect.PerfectApproximation.Affine
import StacksFrontier.CategoryTheory.Monoidal.Rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.tangent_index.scheme_derived_pullback_strong_all_universes
public import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeTraceVectorBundleDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.schemeNodalTraceBaseChange

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPushforwardBaseChange)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f





set_option cleanup.letToHave false in
/-- The two derived direct images in scheme trace vector bundle duality are perfect. -/
private theorem schemeTraceVectorBundleDualityPerfectness
    {S C : Scheme.{0}}
    (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) :=
      derivedSheafMonoidalClosedData S.sheaf
    letI : MonoidalClosed (DerivedCategory C.Modules) :=
      derivedSheafMonoidalClosedData C.sheaf
    let trFam := schemeNodalTraceBaseChange.choose
    let tr := trFam f
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let ω0 := (singleC 0).obj ω
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let src := dV0 ⊗ ω1
    let P := R[f].obj V0
    let Q := R[f].obj src
    let dualP := ((MonoidalClosed.internalHom.flip).obj
      (derivedStructureSheaf S)).obj (op P)
    let δ := schemeTraceVectorBundleDualityMorphism f V ω tr
    Nodes.Concepts.schemeDerivedIsPerfect P ∧
      Nodes.Concepts.schemeDerivedIsPerfect Q := by
  letI : MonoidalCategory (DerivedCategory C.Modules) := schemeDerivedMonoidal C
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  let singleC := DerivedCategory.singleFunctor C.Modules
  let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
  have hω : Scheme.Modules.isFiniteLocallyFree C ω :=
    ((InvertibleSheaf.toFiniteLocallyFree C).obj
      ⟨ω, schemeNodalDualizingLine_isInvertible (𝟙 S) f f (Category.comp_id f)⟩).property
  let D : C.Modules := SheafOfModules.dual V
  have hD : Scheme.Modules.isFiniteLocallyFree C D := by
    letI := hV.1
    letI := hV.2
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := C.sheaf) V
  let DC := HasDerivedCategory.standard C.Modules
  have hperf (M : C.Modules) (hM : Scheme.Modules.isFiniteLocallyFree C M) :
      @Stacks.Cohomology.PerfectComplexes.IsPerfect C.toRingedSpace DC ((singleC 0).obj M) := by
    refine @Stacks.AlgebraicGeometry.isPerfect_singleFunctor_of_isFiniteLocallyFree C DC M ?_
    exact ⟨(SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
      (R := C.sheaf) M).mp hM⟩
  have hpush (L : DerivedCategory C.Modules)
      (hL : @Stacks.Cohomology.PerfectComplexes.IsPerfect C.toRingedSpace DC L) :
      Nodes.Concepts.schemeDerivedIsPerfect (R[f].obj L) := by
    apply (Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks _).mpr
    exact Stacks.AlgebraicGeometry.isPerfect_derivedPushforward_of_flat_of_isProper f L hL
  refine ⟨hpush _ (hperf V hV), hpush _ ?_⟩
  have hW : Scheme.Modules.isFiniteLocallyFree C (D ⊗ ω) :=
    ObjectProperty.prop_tensor hD hω
  obtain ⟨ed⟩ := schemeDerivedDualOfSingleIso C V hV
  let et := schemeDerivedSingleTensorIso C D ω (-1)
    (schemeFiniteLocallyFree_flat C D hD) (schemeFiniteLocallyFree_flat C ω hω)
  let es := ((DerivedCategory.singleFunctors C.Modules).shiftIso (1 : ℤ) (-1) 0
    (by decide)).app (D ⊗ ω)
  let e := es ≪≫ et.symm ≪≫ whiskerRightIso ed.symm ((singleC (-1)).obj ω)
  exact @Stacks.Cohomology.PerfectComplexTriangles.isPerfect_of_iso C.toRingedSpace DC _ _ e
    (@Stacks.Cohomology.PerfectComplexTriangles.isPerfect_shift C.toRingedSpace DC _
      (hperf _ hW) 1)

set_option cleanup.letToHave false in
/-- The trace-induced relative-duality morphism is an isomorphism for any trace
that induces bijections on quasi-coherent derived objects. -/
private theorem schemeTraceVectorBundleDualityIsIso_of_bijective
    {S C : Scheme.{0}}
    (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    (tr : R[f].obj ((DerivedCategory.singleFunctor C.Modules (-1)).obj
      (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f))) ⟶
        derivedStructureSheaf S)
    (htr : ∀ K : DerivedCategory C.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ (DerivedCategory.singleFunctor C.Modules (-1)).obj
        (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)) =>
          R[f].map t ≫ tr)) :
    let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) :=
      derivedSheafMonoidalClosedData S.sheaf
    letI : MonoidalClosed (DerivedCategory C.Modules) :=
      derivedSheafMonoidalClosedData C.sheaf
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let ω0 := (singleC 0).obj ω
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let src := dV0 ⊗ ω1
    let P := R[f].obj V0
    let Q := R[f].obj src
    let dualP := ((MonoidalClosed.internalHom.flip).obj
      (derivedStructureSheaf S)).obj (op P)
    let δ := schemeTraceVectorBundleDualityMorphism f V ω tr
    IsIso δ := by
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
    HasDerivedCategory.standard _
  letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
    HasDerivedCategory.standard _
  letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
  letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
  letI : SymmetricCategory (DerivedCategory C.Modules) :=
    derived_symmetric_monoidal_tensor C.sheaf
  letI : SymmetricCategory (DerivedCategory S.Modules) :=
    derived_symmetric_monoidal_tensor S.sheaf
  letI : MonoidalClosed (DerivedCategory S.Modules) := schemeDerivedClosed S
  letI : MonoidalClosed (DerivedCategory C.Modules) := schemeDerivedClosed C
  let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
  let singleC := DerivedCategory.singleFunctor C.Modules
  let V0 := (singleC 0).obj V
  let ω1 := (singleC (-1)).obj ω
  let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
  let evDerived : (dV0 ⊗ ω1) ⊗ V0 ⟶ ω1 :=
    (β_ (dV0 ⊗ ω1) V0).hom ≫ (α_ V0 dV0 ω1).inv ≫
      (((ihom.ev V0).app (𝟙_ (DerivedCategory C.Modules))) ▷ ω1) ≫ (λ_ ω1).hom
  letI : (Functor.mapHomologicalComplex (Scheme.Modules.pullback f)
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := C.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ)) :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  have _ := schemeDerivedPullbackOplaxUnique f
  letI : (Functor.totalLeftDerived
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) DerivedCategory.Q
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).OplaxMonoidal :=
    schemeDerivedPullbackOplax f
  have hδ : schemeTraceVectorBundleDualityMorphism f V ω tr =
      traceDualityMorphism (Scheme.Modules.derivedAdjunction f) evDerived tr :=
    schemeTraceVectorBundleDualityMorphism_eq_traceDualityMorphism f V ω tr
  have hTr : ∀ K : DerivedCategory C.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ ω1 =>
        (Stacks.Duality.derivedPushforward f).map t ≫ tr) := by
    intro K hK
    exact htr K hK
  let Lf : DerivedCategory S.Modules ⥤ DerivedCategory C.Modules :=
    Functor.totalLeftDerived
      (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) DerivedCategory.Q
      (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))
  let adj : Lf ⊣ R[f] := Scheme.Modules.derivedAdjunction f
  let hStrong := schemeDerivedPullbackStrongAllUniverses f
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ Lf A B) := hStrong.1
  letI : IsIso (Functor.OplaxMonoidal.η Lf) := hStrong.2
  letI : Lf.Monoidal := Functor.Monoidal.ofOplaxMonoidal Lf
  letI : R[f].LaxMonoidal := adj.rightAdjointLaxMonoidal
  have hHom : ∀ (Z : DerivedCategory S.Modules),
      Nodes.Concepts.schemeDerivedIsPerfect Z →
      Function.Bijective (fun s : Z ⟶ (Stacks.Duality.derivedPushforward f).obj (dV0 ⊗ ω1) =>
        s ≫ schemeTraceVectorBundleDualityMorphism f V ω tr) := by
    intro Z hZperf
    obtain ⟨Z', -, ⟨pZ⟩⟩ := schemeDerivedIsPerfect_exists_exactPairing S Z hZperf
    letI : ExactPairing Z Z' := pZ
    have hV0 : Nodes.Concepts.schemeDerivedIsPerfect V0 := by
      refine (Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks _).mpr ?_
      refine @Stacks.AlgebraicGeometry.isPerfect_singleFunctor_of_isFiniteLocallyFree C
        (HasDerivedCategory.standard C.Modules) V ?_
      exact ⟨(SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        (R := C.sheaf) V).mp hV⟩
    obtain ⟨W, -, ⟨pV⟩⟩ := schemeDerivedIsPerfect_exists_exactPairing C V0 hV0
    letI : ExactPairing V0 W := pV
    letI : ExactPairing W V0 := BraidedCategory.exactPairing_swap V0 W
    haveI : IsIso (TauCeti.dualTensorIhom V0) :=
      TauCeti.isIso_dualTensorIhom_of_exactPairing W
    have hKQ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj
        (Lf.obj Z ⊗ V0)).IsQuasicoherent := by
      letI : ExactPairing (Lf.obj Z) (Lf.obj Z') :=
        Stacks.CategoryTheory.ExactPairing.map Lf Z Z'
      have hK : Nodes.Concepts.schemeDerivedIsPerfect (Lf.obj Z ⊗ V0) :=
        schemeDerivedIsPerfect_of_exactPairing C _ (W ⊗ Lf.obj Z') inferInstance
      intro i
      exact Stacks.AlgebraicGeometry.PerfectApproximation.isQuasicoherent_homology_of_isPerfect C _
        ((Nodes.Concepts.schemeDerivedIsPerfect_iff_stacks _).mp hK) i
    have hφ2 : Function.Bijective (fun t : Lf.obj Z ⟶ dV0 ⊗ ω1 =>
        (t ▷ V0) ≫ evDerived) := by
      have hform : ∀ t : Lf.obj Z ⟶ dV0 ⊗ ω1, (t ▷ V0) ≫ evDerived =
          (β_ (Lf.obj Z) V0).hom ≫
            MonoidalClosed.uncurry (t ≫ (TauCeti.dualTensorIhom V0).app ω1) := by
        intro t
        rw [TauCeti.dualTensorIhom_app, MonoidalClosed.uncurry_natural_left,
          MonoidalClosed.uncurry_curry]
        simp only [evDerived]
        rw [BraidedCategory.braiding_naturality_left_assoc]
      have e1 : Function.Bijective (fun t : Lf.obj Z ⟶ dV0 ⊗ ω1 =>
          t ≫ (TauCeti.dualTensorIhom V0).app ω1) :=
        (Equiv.bijective ⟨fun t => t ≫ (TauCeti.dualTensorIhom V0).app ω1,
          fun u => u ≫ (asIso ((TauCeti.dualTensorIhom V0).app ω1)).inv,
          fun t => by simp [CategoryTheory.Category.assoc],
          fun u => by simp [CategoryTheory.Category.assoc]⟩)
      have e2 : Function.Bijective (MonoidalClosed.uncurry :
          (Lf.obj Z ⟶ (ihom V0).obj ω1) → (V0 ⊗ Lf.obj Z ⟶ ω1)) :=
        ((ihom.adjunction V0).homEquiv (Lf.obj Z) ω1).symm.bijective
      have e3 : Function.Bijective (fun φ : V0 ⊗ Lf.obj Z ⟶ ω1 =>
          (β_ (Lf.obj Z) V0).hom ≫ φ) := by
        constructor
        · intro φ₁ φ₂ h
          have h2 := congrArg (fun ψ => (β_ (Lf.obj Z) V0).inv ≫ ψ) h
          simpa using h2
        · intro ψ
          exact ⟨(β_ (Lf.obj Z) V0).inv ≫ ψ, by simp [CategoryTheory.Category.assoc]⟩
      have hcomp : (fun t : Lf.obj Z ⟶ dV0 ⊗ ω1 => (t ▷ V0) ≫ evDerived) =
          (fun φ : V0 ⊗ Lf.obj Z ⟶ ω1 => (β_ (Lf.obj Z) V0).hom ≫ φ) ∘
            MonoidalClosed.uncurry ∘ (fun t : Lf.obj Z ⟶ dV0 ⊗ ω1 =>
              t ≫ (TauCeti.dualTensorIhom V0).app ω1) := by
        funext t
        exact hform t
      rw [hcomp]
      exact e3.comp (e2.comp e1)
    rw [hδ]
    exact bijective_comp_traceDualityMorphism (Scheme.Modules.derivedAdjunction f)
      evDerived tr Z Z' hφ2 (hTr (Lf.obj Z ⊗ V0) hKQ)
  have hdet : (∀ (Z : DerivedCategory S.Modules),
        Nodes.Concepts.schemeDerivedIsPerfect Z →
        Function.Bijective (fun s : Z ⟶ (Stacks.Duality.derivedPushforward f).obj (dV0 ⊗ ω1) =>
          s ≫ schemeTraceVectorBundleDualityMorphism f V ω tr)) →
      IsIso (schemeTraceVectorBundleDualityMorphism f V ω tr) := by
    intro hHom
    have hperf := schemeTraceVectorBundleDualityPerfectness f V hV
    have hQ0 : Nodes.Concepts.schemeDerivedIsPerfect
        ((Stacks.Duality.derivedPushforward f).obj (dV0 ⊗ ω1)) := hperf.2
    haveI : (Nodes.Concepts.schemeDerivedIsPerfect (X := S)).IsClosedUnderIsomorphisms := by
      refine ⟨?_⟩
      intro X Y e hX
      obtain ⟨L, ⟨eX⟩, hL⟩ := (Nodes.Concepts.schemeDerivedIsPerfect_iff X).mp hX
      exact (Nodes.Concepts.schemeDerivedIsPerfect_iff Y).mpr ⟨L, ⟨eX ≪≫ e⟩, hL⟩
    have hD0 : Nodes.Concepts.schemeDerivedIsPerfect
        (((MonoidalClosed.internalHom.flip).obj (derivedStructureSheaf S)).obj
          (op ((Stacks.Duality.derivedPushforward f).obj V0))):= by
      obtain ⟨D, hD, ⟨pP⟩⟩ := schemeDerivedIsPerfect_exists_exactPairing S _ hperf.1
      letI : ExactPairing ((Stacks.Duality.derivedPushforward f).obj V0) D := pP
      letI : ExactPairing D ((Stacks.Duality.derivedPushforward f).obj V0) :=
        BraidedCategory.exactPairing_swap _ _
      exact (Nodes.Concepts.schemeDerivedIsPerfect (X := S)).prop_of_iso
        ((ρ_ D).symm ≪≫ whiskerLeftIso D (schemeDerivedTensorUnitIso S) ≪≫
          ((TauCeti.ihomIsoTensorLeft D
            ((Stacks.Duality.derivedPushforward f).obj V0)).app _).symm) hD
    let δsub : (⟨(Stacks.Duality.derivedPushforward f).obj (dV0 ⊗ ω1), hQ0⟩ :
        (Nodes.Concepts.schemeDerivedIsPerfect (X := S)).FullSubcategory) ⟶
        ⟨((MonoidalClosed.internalHom.flip).obj (derivedStructureSheaf S)).obj
          (op ((Stacks.Duality.derivedPushforward f).obj V0)), hD0⟩ :=
      (Nodes.Concepts.schemeDerivedIsPerfect (X := S)).homMk
        (schemeTraceVectorBundleDualityMorphism f V ω tr)
    have hbij : ∀ Z : (Nodes.Concepts.schemeDerivedIsPerfect (X := S)).FullSubcategory,
        Function.Bijective (fun s : Z ⟶
          ⟨(Stacks.Duality.derivedPushforward f).obj (dV0 ⊗ ω1), hQ0⟩ => s ≫ δsub) := by
      intro Z
      refine ⟨fun {a b} hab => ?_, fun ψ => ?_⟩
      · exact ObjectProperty.hom_ext _
          ((hHom Z.obj Z.property).1 (congrArg (fun k => k.hom) hab))
      obtain ⟨s, hs⟩ := (hHom Z.obj Z.property).2 ψ.hom
      exact ⟨ObjectProperty.homMk s, ObjectProperty.hom_ext _ hs⟩
    obtain ⟨r, hr⟩ := (hbij ⟨_, hD0⟩).2 (𝟙 _)
    have hr' : r ≫ δsub = 𝟙 _ := hr
    have hleft : δsub ≫ r = 𝟙 _ := by
      apply (hbij ⟨_, hQ0⟩).1
      show (δsub ≫ r) ≫ δsub = (𝟙 _) ≫ δsub
      rw [Category.assoc, hr', Category.id_comp, Category.comp_id]
    haveI : IsIso δsub := ⟨⟨r, hleft, hr⟩⟩
    exact CategoryTheory.Functor.map_isIso (Nodes.Concepts.schemeDerivedIsPerfect (X := S)).ι δsub
  exact hdet hHom

/-- The trace-induced relative-duality morphism is an isomorphism. -/
private theorem schemeTraceVectorBundleDualityIsIso
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) :=
      derivedSheafMonoidalClosedData S.sheaf
    letI : MonoidalClosed (DerivedCategory C.Modules) :=
      derivedSheafMonoidalClosedData C.sheaf
    let trFam := schemeNodalTraceBaseChange.choose
    let tr := trFam f
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let ω0 := (singleC 0).obj ω
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let src := dV0 ⊗ ω1
    let P := R[f].obj V0
    let Q := R[f].obj src
    let dualP := ((MonoidalClosed.internalHom.flip).obj
      (derivedStructureSheaf S)).obj (op P)
    let δ := schemeTraceVectorBundleDualityMorphism f V ω tr
    IsIso δ :=
  schemeTraceVectorBundleDualityIsIso_of_bijective f V hV _
    (fun K hK =>
      (schemeNodalTraceBaseChange.choose_spec.choose_spec.2.1 f).2.2.2.1 K hK)

/-- The trace-induced relative-duality morphism is an isomorphism for any trace
that induces bijections on quasi-coherent derived objects. -/
theorem schemeTraceVectorBundleDualityMorphism_isIso_of_bijective
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V)
    (tr : R[f].obj ((DerivedCategory.singleFunctor C.Modules (-1)).obj
      (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f))) ⟶
        derivedStructureSheaf S)
    (htr : ∀ K : DerivedCategory C.Modules,
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ (DerivedCategory.singleFunctor C.Modules (-1)).obj
        (schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)) =>
          R[f].map t ≫ tr)) :
    let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) :=
      derivedSheafMonoidalClosedData S.sheaf
    letI : MonoidalClosed (DerivedCategory C.Modules) :=
      derivedSheafMonoidalClosedData C.sheaf
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let src := dV0 ⊗ ω1
    let P := R[f].obj V0
    let Q := R[f].obj src
    let dualP := ((MonoidalClosed.internalHom.flip).obj
      (derivedStructureSheaf S)).obj (op P)
    let δ := schemeTraceVectorBundleDualityMorphism f V ω tr
    IsIso δ :=
  schemeTraceVectorBundleDualityIsIso_of_bijective f V hV tr htr

set_option cleanup.letToHave false in
/-- The trace-induced relative-duality morphism is contravariantly natural in finite locally free sheaves. -/
private theorem schemeTraceVectorBundleDualityNaturality
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) :=
      derivedSheafMonoidalClosedData S.sheaf
    letI : MonoidalClosed (DerivedCategory C.Modules) :=
      derivedSheafMonoidalClosedData C.sheaf
    let trFam := schemeNodalTraceBaseChange.choose
    let tr := trFam f
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let ω0 := (singleC 0).obj ω
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let src := dV0 ⊗ ω1
    let P := R[f].obj V0
    let Q := R[f].obj src
    let dualP := ((MonoidalClosed.internalHom.flip).obj
      (derivedStructureSheaf S)).obj (op P)
    let δ := schemeTraceVectorBundleDualityMorphism f V ω tr
(∀ (W : C.Modules) (hW : Scheme.Modules.isFiniteLocallyFree C W)
        (φ : W ⟶ V),
        let _ := hW
        let W0 := (singleC 0).obj W
        let dW0 := (ihom W0).obj (𝟙_ (DerivedCategory C.Modules))
        let srcW := dW0 ⊗ ω1
        let PW := R[f].obj W0
        let QW := R[f].obj srcW
        let dualPW := ((MonoidalClosed.internalHom.flip).obj
          (derivedStructureSheaf S)).obj (op PW)
        let δW := schemeTraceVectorBundleDualityMorphism f W ω tr
        let dφ : dV0 ⟶ dW0 :=
          ((MonoidalClosed.internalHom.flip).obj
            (𝟙_ (DerivedCategory C.Modules))).map (((singleC 0).map φ).op)
        let qφ : Q ⟶ QW := R[f].map (tensorHom dφ (𝟙 ω1))
        let pφ : PW ⟶ P := R[f].map ((singleC 0).map φ)
        let dualPφ : dualP ⟶ dualPW :=
          ((MonoidalClosed.internalHom.flip).obj
            (derivedStructureSheaf S)).map pφ.op
        qφ ≫ δW = δ ≫ dualPφ) := by
  let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
  let tr := schemeNodalTraceBaseChange.choose f
  exact fun W _hW mapWV =>
    schemeTraceVectorBundleDualityMorphism_naturality f V W ω tr mapWV

set_option cleanup.letToHave false in
/-- The trace-induced relative-duality morphism for a finite locally free sheaf on a
connected prestable curve family. The derived tensor, symmetry, and internal Hom are the
canonical ones from `derived_monoidal_structure`, `derived_symmetric_monoidal_tensor`, and
`derivedSheafMonoidalClosedData`, installed in the statement rather than assumed. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality"]
theorem schemeTraceVectorBundleDuality
    {S C : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ))
    (sC : C ⟶ Spec (.of ℂ))
    (f : C ⟶ S)
    (hf_comm : f ≫ sS = sC)
    [CompactSpace S] [CompactSpace C]
    [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f]
    (V : C.Modules)
    (hV : Scheme.Modules.isFiniteLocallyFree C V) :
    let ω := schemeNodalDualizingLine (𝟙 S) f f (Category.comp_id f)
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf S.sheaf)) :=
      HasDerivedCategory.standard _
    letI : HasDerivedCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf C.sheaf)) :=
      HasDerivedCategory.standard _
    letI : MonoidalCategory (DerivedCategory S.Modules) := derived_monoidal_structure S.sheaf
    letI : MonoidalCategory (DerivedCategory C.Modules) := derived_monoidal_structure C.sheaf
    letI : SymmetricCategory (DerivedCategory C.Modules) :=
      derived_symmetric_monoidal_tensor C.sheaf
    letI : SymmetricCategory (DerivedCategory S.Modules) :=
      derived_symmetric_monoidal_tensor S.sheaf
    letI : (Functor.mapHomologicalComplex (Scheme.Modules.pushforward f)
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := S.Modules)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ)) :=
      (Scheme.Modules.hasRightDerivedPushforward f).choose
    letI : MonoidalClosed (DerivedCategory S.Modules) :=
      derivedSheafMonoidalClosedData S.sheaf
    letI : MonoidalClosed (DerivedCategory C.Modules) :=
      derivedSheafMonoidalClosedData C.sheaf
    let trFam := schemeNodalTraceBaseChange.choose
    let tr := trFam f
    let singleC := DerivedCategory.singleFunctor C.Modules
    let V0 := (singleC 0).obj V
    let ω0 := (singleC 0).obj ω
    let ω1 := (singleC (-1)).obj ω
    let dV0 := (ihom V0).obj (𝟙_ (DerivedCategory C.Modules))
    let src := dV0 ⊗ ω1
    let P := R[f].obj V0
    let Q := R[f].obj src
    let dualP := ((MonoidalClosed.internalHom.flip).obj
      (derivedStructureSheaf S)).obj (op P)
    let δ := schemeTraceVectorBundleDualityMorphism f V ω tr
    (Nodes.Concepts.schemeDerivedIsPerfect P ∧
      Nodes.Concepts.schemeDerivedIsPerfect Q ∧
      IsIso δ) ∧
      (∀ (W : C.Modules) (hW : Scheme.Modules.isFiniteLocallyFree C W)
        (φ : W ⟶ V),
        let _ := hW
        let W0 := (singleC 0).obj W
        let dW0 := (ihom W0).obj (𝟙_ (DerivedCategory C.Modules))
        let srcW := dW0 ⊗ ω1
        let PW := R[f].obj W0
        let QW := R[f].obj srcW
        let dualPW := ((MonoidalClosed.internalHom.flip).obj
          (derivedStructureSheaf S)).obj (op PW)
        let δW := schemeTraceVectorBundleDualityMorphism f W ω tr
        let dφ : dV0 ⟶ dW0 :=
          ((MonoidalClosed.internalHom.flip).obj
            (𝟙_ (DerivedCategory C.Modules))).map (((singleC 0).map φ).op)
        let qφ : Q ⟶ QW := R[f].map (tensorHom dφ (𝟙 ω1))
        let pφ : PW ⟶ P := R[f].map ((singleC 0).map φ)
        let dualPφ : dualP ⟶ dualPW :=
          ((MonoidalClosed.internalHom.flip).obj
            (derivedStructureSheaf S)).map pφ.op
        qφ ≫ δW = δ ≫ dualPφ) := by
  have hPerfect := schemeTraceVectorBundleDualityPerfectness f V hV
  have hIso := schemeTraceVectorBundleDualityIsIso sS sC f hf_comm V hV
  have hNaturality := schemeTraceVectorBundleDualityNaturality sS sC f hf_comm V hV
  exact ⟨⟨hPerfect.1, hPerfect.2, hIso⟩, hNaturality⟩
end HodgeAtoms

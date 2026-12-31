module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.native_zariski_derived_pushforward_comparison_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_mate_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.exists_etaleModel
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatPushforwardPerfect
import StacksFrontier.AlgebraicGeometry.Perfect.BoundedLocallyFreeComplexes.PerfectRepresentativeUnconditional
import StacksFrontier.AlgebraicGeometry.Perfect.VectorBundleComparisonBijective
import StacksFrontier.AlgebraicGeometry.Perfect.BoundedLocallyFreeComplexes.QcohPresentation
import StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentSinglePushforwardSpelling
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpen
import StacksFrontier.AlgebraicGeometry.HigherDirectImage.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe w p q r d₁ d₂

/-- An isomorphism in a derived category between the unbounded total direct image of a complex
`X` and the localization of a complex `E` transfers to any other `HasDerivedCategory`
localization instances on the source and target categories of sheaves of modules. -/
theorem unboundedTotalDirectImage_Q_iso_change_derived
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S)
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (iS : HasDerivedCategory.{p} (SheafOfModules.{w} (ringCatSheaf S)))
    (iR : HasDerivedCategory.{p} (SheafOfModules.{w} (ringCatSheaf R)))
    (jS : HasDerivedCategory.{q} (SheafOfModules.{w} (ringCatSheaf S)))
    (jR : HasDerivedCategory.{r} (SheafOfModules.{w} (ringCatSheaf R)))
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (E : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (h : Nonempty
      ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iS iR hAdd).obj
          ((@DerivedCategory.Q _ _ _ iS).obj X) ≅
        (@DerivedCategory.Q _ _ _ iR).obj E)) :
    Nonempty
      ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ jS jR hAdd).obj
          ((@DerivedCategory.Q _ _ _ jS).obj X) ≅
        (@DerivedCategory.Q _ _ _ jR).obj E) := by
  obtain ⟨e⟩ := h
  obtain ⟨_, _, I, i, hi, hI, h₁⟩ := @kinjective_computation _ _ _ _ _ _ _ _ φ iS iR X
  obtain ⟨_, _, _, _, _, _, h₂⟩ := @kinjective_computation _ _ _ _ _ _ _ _ φ jS jR X
  obtain ⟨_, c₁, _⟩ := h₁ I i hi hI
  obtain ⟨_, c₂, _⟩ := h₂ I i hi hI
  letI : (Sheaf.moduleDirectImage φ).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  let F₀ := (Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)
  have eI : (@DerivedCategory.Q _ _ _ iR).obj (F₀.obj I) ≅ (@DerivedCategory.Q _ _ _ iR).obj E :=
    c₁.symm ≪≫ e
  let W := HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let eqv := Localization.uniq (@DerivedCategory.Q _ _ _ iR) (@DerivedCategory.Q _ _ _ jR) W
  let fac : (@DerivedCategory.Q _ _ _ iR) ⋙ eqv.functor ≅ (@DerivedCategory.Q _ _ _ jR) :=
    Localization.compUniqFunctor (@DerivedCategory.Q _ _ _ iR) (@DerivedCategory.Q _ _ _ jR) W
  have eJ : (@DerivedCategory.Q _ _ _ jR).obj (F₀.obj I) ≅ (@DerivedCategory.Q _ _ _ jR).obj E :=
    (fac.app (F₀.obj I)).symm ≪≫ eqv.functor.mapIso eI ≪≫ fac.app E
  exact ⟨c₂ ≪≫ eJ⟩

/-- For a proper, flat, locally finitely presented morphism of schemes `f : C ⟶ V` with
affine target `V` and a finite locally free module `F` on the small étale site of `C`,
the unbounded derived direct image of `F` placed in degree zero is represented in the
derived category on the small étale site of `V` by a bounded cochain complex of finite
locally free modules. -/
theorem schemeProperFlatAffinePushforwardPresentation
    {C V : Scheme.{0}} [IsAffine V] (f : C ⟶ V)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (F : SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor)) F)
    [hDC : HasDerivedCategory.{d₁}
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor)))]
    [hDV : HasDerivedCategory.{d₂}
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))] :
    let hC : IsDeligneMumford (schemeStack C) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj C)
    let hV : IsDeligneMumford (schemeStack V) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
    let φ : Sheaf.RingedToposMorphism
        (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack C).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap f) hV hC
    ∃ (a b : ℤ)
      (E : CochainComplex
        (SheafOfModules.{1}
          (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))) ℤ),
      (∀ n : ℤ, (n < a ∨ b < n) → Limits.IsZero (E.X n)) ∧
      (∀ n : ℤ, a ≤ n → n ≤ b →
        SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))
          (E.X n)) ∧
      Nonempty ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ hDC hDV _).obj
          ((@DerivedCategory.singleFunctor _ _ _ hDC 0).obj F) ≅
        (@DerivedCategory.Q _ _ _ hDV).obj E) := by
  classical
  intro hC hV φ
  -- Step 1: Descend `F` to a finite locally free Zariski module `M` on `C`.
  obtain ⟨M, hM, ⟨eM⟩⟩ := exists_nativeModel_of_etaleFiniteLocallyFree F hF
  -- Step 2: `M[0]` is perfect in `D(𝒪_C)` (at standard derived category), so `Rf_*(M[0])` is
  -- perfect on the affine scheme `V`, hence represented by a bounded complex `E₀` of finite
  -- locally free Zariski modules on `V`.
  letI hStdC : HasDerivedCategory C.Modules := HasDerivedCategory.standard C.Modules
  letI hStdV : HasDerivedCategory V.Modules := HasDerivedCategory.standard V.Modules
  letI hOXModC : HasDerivedCategory (Stacks.StrictlyPerfect.OXMod C.toRingedSpace) :=
    inferInstanceAs (HasDerivedCategory C.Modules)
  letI hOXModV : HasDerivedCategory (Stacks.StrictlyPerfect.OXMod V.toRingedSpace) :=
    inferInstanceAs (HasDerivedCategory V.Modules)
  have hM_stacks : Stacks.FiniteLocallyFree.IsFiniteLocallyFree (R := C.ringCatSheaf) M := by
    haveI : M.IsLocallyFree := hM.1
    haveI : M.IsFinitePresentation := hM.2
    obtain ⟨q, hq, hq'⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData_isFiniteType M
    exact ⟨q, hq, hq'⟩
  have hBddM : Stacks.Perfect.BoundedLocallyFreeComplexes.boundedFiniteLocallyFreeComplex C
      ((CochainComplex.singleFunctor C.Modules 0).obj M) :=
    Stacks.Perfect.BoundedLocallyFreeComplexes.boundedFiniteLocallyFreeComplex_single C M hM_stacks
  have hPerfQ : Stacks.Cohomology.PerfectComplexes.IsPerfect (X := C.toRingedSpace)
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C.Modules 0).obj M)) :=
    Stacks.Perfect.BoundedLocallyFreeComplexes.isPerfect_of_boundedFiniteLocallyFree C _ hBddM
  have hPerfSingle : Stacks.Cohomology.PerfectComplexes.IsPerfect (X := C.toRingedSpace)
      ((DerivedCategory.singleFunctor C.Modules 0).obj M) :=
    Stacks.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
      ((DerivedCategory.singleFunctorIsoCompQ C.Modules 0).symm.app M) hPerfQ
  have hPerfPush : Stacks.Cohomology.PerfectComplexes.IsPerfect (X := V.toRingedSpace)
      ((Stacks.AlgebraicGeometry.derivedPushforwardModules f).obj
        ((DerivedCategory.singleFunctor C.Modules 0).obj M)) :=
    Stacks.AlgebraicGeometry.isPerfect_derivedPushforward_of_isAffine_of_flat_of_isProper
      f _ hPerfSingle
  obtain ⟨E₀, hE₀, ⟨eE₀⟩⟩ :=
    Stacks.Perfect.BoundedLocallyFreeComplexes.exists_boundedFiniteLocallyFree_iso_of_isAffine
      V _ hPerfPush
  obtain ⟨a, ha⟩ := (CochainComplex.plus_iff V.Modules E₀).mp hE₀.1.1
  obtain ⟨b, hb⟩ := (CochainComplex.minus_iff V.Modules E₀).mp hE₀.1.2
  have hE₀bnd : ∀ n : ℤ, n < a ∨ b < n → Limits.IsZero (E₀.X n) := by
    intro n hn
    rcases hn with hlt | hgt
    · exact (CochainComplex.isStrictlyGE_iff E₀ a).mp ha n hlt
    · exact (CochainComplex.isStrictlyLE_iff E₀ b).mp hb n hgt
  have hE₀flf : ∀ n : ℤ, Scheme.Modules.isFiniteLocallyFree V (E₀.X n) := by
    intro n
    haveI : Stacks.FiniteLocallyFree.IsFiniteLocallyFree (R := V.ringCatSheaf) (E₀.X n) := hE₀.2 n
    exact ⟨Stacks.FiniteLocallyFree.instIsLocallyFree (E₀.X n),
      Stacks.FiniteLocallyFree.isFinitePresentation (E₀.X n)⟩
  -- Step 3: Transport `E₀` to a bounded complex `E` of finite locally free étale modules on `V`,
  -- working in the small (`Type 1`) étale derived category.
  obtain ⟨E, hEbnd, hEflf, ⟨eEtaleModel⟩⟩ := HodgeAtoms.exists_etaleModel E₀ a b hE₀bnd hE₀flf
  refine ⟨a, b, E, hEbnd, hEflf, ?_⟩
  -- Step 4: Compare `J[V](Q E₀)` with `Rφ_*(F[0])` in `etaleHasDerivedCategory`.
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1)) :=
    zariskiHasDerivedCategory C
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} V).1)) :=
    zariskiHasDerivedCategory V
  let iC : HasDerivedCategory.{1}
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor))) :=
    etaleHasDerivedCategory C
  let iV : HasDerivedCategory.{1}
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))) :=
    etaleHasDerivedCategory V
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor))) := iC
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor))) := iV
  let εC := etaleZariskiRingedToposMorphism C
  let εV := etaleZariskiRingedToposMorphism V
  let LεC := ringedToposTotalLeftPullback _ _ εC
  let LεV := ringedToposTotalLeftPullback _ _ εV
  let JC := nativeZariskiDerivedLift C
  let JV := nativeZariskiDerivedLift V
  let FC := nativeZariskiModuleLift C
  let A := JC.obj ((DerivedCategory.singleFunctor C.Modules 0).obj M)
  haveI : CompactSpace V := inferInstance
  haveI : QuasiSeparatedSpace V := inferInstance
  haveI : CompactSpace C := Stacks.AlgebraicGeometry.compactSpace_of_isProper f
  haveI : QuasiSeparatedSpace C := Stacks.AlgebraicGeometry.quasiSeparatedSpace_of_isProper f
  -- Quasi-coherence of homology of `A` on the lifted Zariski site of `C`.
  have hQZ : ∀ i : ℤ,
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1)
        ((DerivedCategory.homologyFunctor _ i).obj A) := by
    intro i
    have hExact := nativeZariskiModuleLift_exact C
    letI : FC.Additive := hExact.1
    letI : PreservesFiniteLimits FC := hExact.2.1
    letI : PreservesFiniteColimits FC := hExact.2.2
    have hHom : (DerivedCategory.homologyFunctor _ i).obj A ≅
        FC.obj ((DerivedCategory.homologyFunctor C.Modules i).obj
          ((DerivedCategory.singleFunctor C.Modules 0).obj M)) :=
      (Functor.mapDerivedCategoryCompHomologyFunctorIso FC i).app
        ((DerivedCategory.singleFunctor C.Modules 0).obj M)
    by_cases hi : i = 0
    · subst hi
      let eQ : (DerivedCategory.singleFunctor C.Modules 0).obj M ≅
          (DerivedCategory.Q (C := C.Modules)).obj
            ((CochainComplex.singleFunctor C.Modules 0).obj M) :=
        asIso ((DerivedCategory.singleFunctorIsoCompQ C.Modules 0).hom.app M)
      let eH : (DerivedCategory.homologyFunctor C.Modules 0).obj
            ((DerivedCategory.singleFunctor C.Modules 0).obj M) ≅ M :=
        ((DerivedCategory.homologyFunctor C.Modules 0).mapIso eQ) ≪≫
        ((DerivedCategory.homologyFunctorFactors C.Modules 0).app
          ((CochainComplex.singleFunctor C.Modules 0).obj M)) ≪≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M)
      have hq : SheafOfModules.isQuasicoherent
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1)
          (FC.obj ((DerivedCategory.homologyFunctor C.Modules 0).obj
            ((DerivedCategory.singleFunctor C.Modules 0).obj M))) :=
        ObjectProperty.prop_of_iso
          (P := SheafOfModules.isQuasicoherent
            (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1))
          (FC.mapIso eH).symm (nativeZariskiModuleLift_isQuasicoherent M hM)
      exact ObjectProperty.prop_of_iso
        (P := SheafOfModules.isQuasicoherent
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1))
        hHom.symm hq
    · have hz : IsZero ((DerivedCategory.homologyFunctor C.Modules i).obj
          ((DerivedCategory.singleFunctor C.Modules 0).obj M)) :=
        Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj
          M (i := 0) (j := i) hi
      have hz' : IsZero (FC.obj ((DerivedCategory.homologyFunctor C.Modules i).obj
          ((DerivedCategory.singleFunctor C.Modules 0).obj M))) :=
        FC.map_isZero hz
      have hq : SheafOfModules.isQuasicoherent
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1)
          (FC.obj ((DerivedCategory.homologyFunctor C.Modules i).obj
            ((DerivedCategory.singleFunctor C.Modules 0).obj M))) :=
        Stacks.AlgebraicGeometry.HigherDirectImage.isQuasicoherent_of_isZero hz'
      exact ObjectProperty.prop_of_iso
        (P := SheafOfModules.isQuasicoherent
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1))
        hHom.symm hq
  -- Identify `LεC(A)` with `single₀ F` in `iC`.
  have hExactC := nativeZariskiModuleLift_exact C
  letI : FC.Additive := hExactC.1
  letI : PreservesFiniteLimits FC := hExactC.2.1
  letI : PreservesFiniteColimits FC := hExactC.2.2
  let eLiftSingle : A ≅
      (DerivedCategory.singleFunctor
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1)) 0).obj
        (FC.obj M) :=
    (Functor.mapDerivedCategorySingleFunctor FC 0).app M
  have hFCflf : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} C).1) (FC.obj M) :=
    nativeZariskiModuleLift_isFiniteLocallyFree M hM
  haveI hSingleC : IsIso (ringedToposSinglePullbackComparison εC 0 (FC.obj M)) :=
    singlePullbackIsIsoOfFiniteLocallyFree _ _ εC (FC.obj M) hFCflf
  let eSrc : LεC.obj A ≅ (@DerivedCategory.singleFunctor _ _ _ iC 0).obj F :=
    LεC.mapIso eLiftSingle ≪≫
      asIso (ringedToposSinglePullbackComparison εC 0 (FC.obj M)) ≪≫
      (@DerivedCategory.singleFunctor _ _ _ iC 0).mapIso eM
  -- Native Zariski pushforward comparison and étale–Zariski mate comparison.
  haveI hNatCmp : IsIso ((nativeZariskiDerivedPushforwardComparison f).app
      ((DerivedCategory.singleFunctor C.Modules 0).obj M)) :=
    nativeZariskiDerivedPushforwardComparison_isIso_single f M
  haveI hMate : IsIso ((schemeEtaleZariskiDerivedDirectImageComparison f).app A) :=
    schemeEtaleZariskiDerivedMate_isIso f A hQZ
  have hEqPush : Stacks.Duality.derivedPushforward f =
      Stacks.AlgebraicGeometry.derivedPushforwardModules f :=
    Stacks.Duality.derivedPushforward_eq_derivedPushforwardModules f
  let eE₀' : DerivedCategory.Q.obj E₀ ≅
      (Stacks.Duality.derivedPushforward f).obj
        ((DerivedCategory.singleFunctor C.Modules 0).obj M) :=
    eE₀ ≪≫ eqToIso (congrArg (fun G => G.obj ((DerivedCategory.singleFunctor C.Modules 0).obj M)) hEqPush.symm)
  let eSmallSingle :
      (@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iC iV _).obj
          ((@DerivedCategory.singleFunctor _ _ _ iC 0).obj F) ≅
        (@DerivedCategory.Q _ _ _ iV).obj E :=
    ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iC iV _).mapIso eSrc.symm) ≪≫
      (asIso ((schemeEtaleZariskiDerivedDirectImageComparison f).app A)).symm ≪≫
      (LεV.mapIso (asIso ((nativeZariskiDerivedPushforwardComparison f).app
        ((DerivedCategory.singleFunctor C.Modules 0).obj M)))).symm ≪≫
      (LεV.mapIso (JV.mapIso eE₀'.symm)) ≪≫
      eEtaleModel
  -- Step 5: Convert `singleFunctor` to `Q.obj (CochainComplex.singleFunctor)` and transfer to
  -- arbitrary `HasDerivedCategory` instances `hDC`, `hDV`.
  let Xsingle := (CochainComplex.singleFunctor
    (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack C).toSchPseudofunctor))) 0).obj F
  have hSmallQ : Nonempty
      ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iC iV _).obj
          ((@DerivedCategory.Q _ _ _ iC).obj Xsingle) ≅
        (@DerivedCategory.Q _ _ _ iV).obj E) :=
    ⟨(@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ iC iV _).mapIso
        ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ iC 0).symm.app F) ≪≫
      eSmallSingle⟩
  obtain ⟨eTargetQ⟩ :=
    unboundedTotalDirectImage_Q_iso_change_derived φ iC iV hDC hDV Xsingle E hSmallQ
  exact ⟨(@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ hDC hDV _).mapIso
      ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ hDC 0).app F) ≪≫
    eTargetQ⟩

end HodgeAtoms.Stack


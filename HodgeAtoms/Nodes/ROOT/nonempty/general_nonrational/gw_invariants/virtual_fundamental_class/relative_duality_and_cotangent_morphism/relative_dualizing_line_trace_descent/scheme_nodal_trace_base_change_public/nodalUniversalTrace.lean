module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingSheafCurveFibres
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinMorphisms.Syntomic
import StacksFrontier.AlgebraicGeometry.ModuleDescent.InvertibleInput
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.syntomic_relative_dimension_bridge
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "NodalComplex[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)

/-- A prestable family over a quasi-compact quasi-separated base has Gorenstein
curve fibres equidimensional of dimension one, in the sense used for the Stacks
relative dualizing sheaf of a proper flat family of curves. -/
private theorem nodalHasGorensteinCurveFibres {S C : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S] [PrestableFamily f] :
    Stacks.Duality.CurveFibres.HasGorensteinCurveFibres f := by
  have hsynT : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.syntomic
      TauCeti.AlgebraicGeometry.PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have hsyn : Stacks.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f :=
    (HodgeAtoms.Stack.syntomic_relative_dimension_bridge f 1).mp hsynT
  obtain ⟨-, -, hdim, -⟩ :=
    (Stacks.AlgebraicGeometry.syntomicOfRelativeDimension_iff_flat_locallyOfFinitePresentation_lci_fibres
      f 1).mp hsyn
  intro s
  exact ⟨f.fiber s, Limits.pullback.fst f _, Limits.pullback.snd f _,
    IsPullback.of_hasPullback f _,
    Stacks.AlgebraicGeometry.isGorenstein_fiber_of_syntomic hsyn.1 s,
    (hdim s inferInstance).1, (hdim s inferInstance).2⟩

/-- For a prestable family over a quasi-compact quasi-separated base, the Stacks
relative dualizing complex is the Stacks relative dualizing sheaf placed in
degree `-1`. -/
private noncomputable def nodalStacksDualizingComplexIsoSingle {S C : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f] [AlgebraicGeometry.Flat f]
    [AlgebraicGeometry.LocallyOfFinitePresentation f] :
    (Stacks.Duality.StandardModel.relativeDualizingComplex f).obj ≅
      (DerivedCategory.singleFunctor C.Modules (-1)).obj
        (Stacks.Duality.CurveFibres.properFlatDualizingSheaf f) := by
  have hG := nodalHasGorensteinCurveFibres f
  have hLE : ((Stacks.Duality.StandardModel.relativeDualizingComplex f).obj).IsLE (-1) :=
    (DerivedCategory.isLE_iff _ _).mpr (fun i hi =>
      Stacks.Duality.CurveFibres.isZero_homology_relativeDualizingComplex f hG i (by omega))
  have hGE : ((Stacks.Duality.StandardModel.relativeDualizingComplex f).obj).IsGE (-1) :=
    (DerivedCategory.isGE_iff _ _).mpr (fun i hi =>
      Stacks.Duality.CurveFibres.isZero_homology_relativeDualizingComplex f hG i (by omega))
  haveI := hLE
  haveI := hGE
  exact DerivedCategory.isoSingleFunctorHomology _ _

/-- The Stacks relative dualizing sheaf of a prestable family is invertible in the sense of the
TauCeti line-bundle descent API: its rank-one local free presentations have one-element bases. -/
private theorem nodalProperFlatDualizingSheafIsInvertibleLine {S C : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S] [PrestableFamily f]
    [AlgebraicGeometry.Flat f] [AlgebraicGeometry.LocallyOfFinitePresentation f] :
    TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf)
      (Stacks.Duality.CurveFibres.properFlatDualizingSheaf f) := by
  have h1 :=
    Stacks.Duality.CurveFibres.isFiniteLocallyFreeOfRank_properFlatDualizingSheaf f
      (nodalHasGorensteinCurveFibres f)
  obtain ⟨q, hlf, hrank⟩ := h1.exists_isFiniteLocallyFreeOfRankData
  exact ⟨q, { isLocallyFreeData := hlf
              basisNonempty := fun i => ⟨((hrank i).some).symm 0⟩
              basisSubsingleton := fun i =>
                ⟨fun a b => ((hrank i).some).injective (Subsingleton.elim _ _)⟩ }⟩

/-- The trace of the Stacks relative dualizing sheaf of a prestable family: the counit
trace `Rf_*ω^• ⟶ 𝒪_S` transported along the identification of `ω^•` with the dualizing
sheaf placed in degree `-1`. -/
private noncomputable def nodalStacksTrace {S C : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f] [AlgebraicGeometry.Flat f]
    [AlgebraicGeometry.LocallyOfFinitePresentation f] :
    R[f].obj ((DerivedCategory.singleFunctor C.Modules (-1)).obj
        (Stacks.Duality.CurveFibres.properFlatDualizingSheaf f)) ⟶
      derivedStructureSheaf S :=
  R[f].map (nodalStacksDualizingComplexIsoSingle f).inv ≫
    (Stacks.Duality.relativeDualizingComplexTrace f
      (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f)
      (Stacks.Duality.StandardModel.structureSheaf S)).hom

/-- For a prestable family over a quasi-compact quasi-separated base, precomposition with
the Stacks trace is bijective on maps from a complex with quasi-coherent cohomology to
the shifted Stacks dualizing sheaf: this is the adjunction defining the twisted inverse
image, transported along the identification of the relative dualizing complex with the
dualizing sheaf in degree `-1`. -/
private theorem nodalStacksTrace_bijective {S C : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f] [AlgebraicGeometry.Flat f]
    [AlgebraicGeometry.LocallyOfFinitePresentation f]
    (K : DerivedCategory C.Modules)
    (hK : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) :
    Function.Bijective (fun t : K ⟶ (DerivedCategory.singleFunctor C.Modules (-1)).obj
        (Stacks.Duality.CurveFibres.properFlatDualizingSheaf f) =>
      R[f].map t ≫ nodalStacksTrace f) := by
  let hpush := Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f
  let Kqc : Stacks.Duality.quasiCoherentDerivedCategory C := ⟨K, hK⟩
  have hfun : (fun t : K ⟶ (DerivedCategory.singleFunctor C.Modules (-1)).obj
        (Stacks.Duality.CurveFibres.properFlatDualizingSheaf f) =>
      R[f].map t ≫ nodalStacksTrace f) =
      (fun u => u.hom) ∘
        (⇑(Stacks.Duality.relativeDualizingComplexHomEquiv f hpush
          (Stacks.Duality.StandardModel.structureSheaf S) Kqc)) ∘
        (fun t => ObjectProperty.homMk (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv)) := by
    funext t
    have hmap : ((Stacks.Duality.quasiCoherentDerivedPushforward f hpush).map
        (ObjectProperty.homMk (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) :
          Kqc ⟶ Stacks.Duality.relativeDualizingComplex f hpush
            (Stacks.Duality.StandardModel.structureSheaf S))).hom =
        R[f].map (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) := rfl
    simp only [Function.comp_apply]
    have step1 : R[f].map t ≫ nodalStacksTrace f =
        R[f].map (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) ≫
          (Stacks.Duality.relativeDualizingComplexTrace f
            (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f)
            (Stacks.Duality.StandardModel.structureSheaf S)).hom := by
      have hm : R[f].map t ≫ R[f].map (nodalStacksDualizingComplexIsoSingle f).inv =
          R[f].map (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) :=
        (R[f].map_comp t (nodalStacksDualizingComplexIsoSingle f).inv).symm
      have e1 : R[f].map t ≫ nodalStacksTrace f =
          R[f].map t ≫ (R[f].map (nodalStacksDualizingComplexIsoSingle f).inv ≫
            (Stacks.Duality.relativeDualizingComplexTrace f
              (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f)
              (Stacks.Duality.StandardModel.structureSheaf S)).hom) := rfl
      have e2 : R[f].map t ≫ (R[f].map (nodalStacksDualizingComplexIsoSingle f).inv ≫
            (Stacks.Duality.relativeDualizingComplexTrace f
              (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f)
              (Stacks.Duality.StandardModel.structureSheaf S)).hom) =
          (R[f].map t ≫ R[f].map (nodalStacksDualizingComplexIsoSingle f).inv) ≫
            (Stacks.Duality.relativeDualizingComplexTrace f
              (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f)
              (Stacks.Duality.StandardModel.structureSheaf S)).hom :=
        (CategoryTheory.Category.assoc _ _ _).symm
      have e3 : (R[f].map t ≫ R[f].map (nodalStacksDualizingComplexIsoSingle f).inv) ≫
            (Stacks.Duality.relativeDualizingComplexTrace f
              (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f)
              (Stacks.Duality.StandardModel.structureSheaf S)).hom =
          R[f].map (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) ≫
            (Stacks.Duality.relativeDualizingComplexTrace f
              (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f)
              (Stacks.Duality.StandardModel.structureSheaf S)).hom := by
        rw [hm]
      exact e1.trans (e2.trans e3)
    have step2 : R[f].map (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) ≫
          (Stacks.Duality.relativeDualizingComplexTrace f
            (Stacks.Duality.StandardModel.isQuasicoherent_homology_derivedPushforward f)
            (Stacks.Duality.StandardModel.structureSheaf S)).hom =
        ((Stacks.Duality.quasiCoherentDerivedPushforward f hpush).map
          (ObjectProperty.homMk (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) :
            Kqc ⟶ Stacks.Duality.relativeDualizingComplex f hpush
              (Stacks.Duality.StandardModel.structureSheaf S))).hom ≫
          (Stacks.Duality.relativeDualizingComplexTrace f hpush
            (Stacks.Duality.StandardModel.structureSheaf S)).hom := by
      rw [hmap]
      rfl
    have step3 : ((Stacks.Duality.quasiCoherentDerivedPushforward f hpush).map
          (ObjectProperty.homMk (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) :
            Kqc ⟶ Stacks.Duality.relativeDualizingComplex f hpush
              (Stacks.Duality.StandardModel.structureSheaf S))).hom ≫
          (Stacks.Duality.relativeDualizingComplexTrace f hpush
            (Stacks.Duality.StandardModel.structureSheaf S)).hom =
        ((Stacks.Duality.relativeDualizingComplexHomEquiv f hpush
          (Stacks.Duality.StandardModel.structureSheaf S) Kqc)
          (ObjectProperty.homMk (t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) :
            Kqc ⟶ Stacks.Duality.relativeDualizingComplex f hpush
              (Stacks.Duality.StandardModel.structureSheaf S))).hom := by
      rw [Stacks.Duality.relativeDualizingComplexHomEquiv_apply,
        CategoryTheory.ObjectProperty.FullSubcategory.comp_hom]
    exact step1.trans (step2.trans step3)
  have h1 : Function.Bijective
      (fun t : K ⟶ (DerivedCategory.singleFunctor C.Modules (-1)).obj
        (Stacks.Duality.CurveFibres.properFlatDualizingSheaf f) =>
        t ≫ (nodalStacksDualizingComplexIsoSingle f).inv) := by
    have h := (Iso.homCongr (Iso.refl K)
      (nodalStacksDualizingComplexIsoSingle f).symm).bijective
    convert h using 1
    funext t
    simp
  have h2 : Function.Bijective
      (fun t : K ⟶ (Stacks.Duality.StandardModel.relativeDualizingComplex f).obj =>
        (ObjectProperty.homMk t : Kqc ⟶ Stacks.Duality.relativeDualizingComplex f hpush
          (Stacks.Duality.StandardModel.structureSheaf S))) := by
    constructor
    · intro a b hab
      exact congrArg (fun u => u.hom) hab
    · intro u
      exact ⟨u.hom, ObjectProperty.hom_ext _ (by simp)⟩
  have h4 : Function.Bijective
      (fun u : (Stacks.Duality.quasiCoherentDerivedPushforward f hpush).obj Kqc ⟶
        Stacks.Duality.StandardModel.structureSheaf S => u.hom) := by
    constructor
    · intro a b hab
      exact ObjectProperty.hom_ext _ hab
    · intro φ
      exact ⟨ObjectProperty.homMk φ, ObjectProperty.homMk_hom φ⟩
  rw [hfun]
  exact h4.comp ((Stacks.Duality.relativeDualizingComplexHomEquiv f hpush
    (Stacks.Duality.StandardModel.structureSheaf S) Kqc).bijective.comp
    (h2.comp h1))

/-- A prestable family over a quasi-compact quasi-separated scheme has a universal trace: there
are an invertible module `M` on its total space and a map from the direct image of `M`, placed in
degree `-1`, to the structure sheaf that represents maps to the structure sheaf. -/
theorem exists_universalNodalTrace {S C : Scheme.{u}} (f : C ⟶ S)
    [CompactSpace S] [CompactSpace C] [QuasiSeparatedSpace S] [QuasiSeparatedSpace C]
    [PrestableFamily f] :
    ∃ (M : C.Modules) (_ : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) M)
      (t : R[f].obj (NodalComplex[C].obj M) ⟶ derivedStructureSheaf S),
      ∀ K : DerivedCategory C.Modules,
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
        Function.Bijective (fun s : K ⟶ NodalComplex[C].obj M => R[f].map s ≫ t) := by
  have hsyn : Stacks.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f :=
    (HodgeAtoms.Stack.syntomic_relative_dimension_bridge f 1).mp
      (TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.syntomic
        TauCeti.AlgebraicGeometry.PrestableFamily.atWorstNodalOfRelativeDimensionOne)
  obtain ⟨hflat, hfp, -, -⟩ :=
    (Stacks.AlgebraicGeometry.syntomicOfRelativeDimension_iff_flat_locallyOfFinitePresentation_lci_fibres
      f 1).mp hsyn
  have := hflat
  have := hfp
  exact ⟨Stacks.Duality.CurveFibres.properFlatDualizingSheaf f,
    nodalProperFlatDualizingSheafIsInvertibleLine f, nodalStacksTrace f,
    nodalStacksTrace_bijective f⟩

/-- For a fixed family, two traces with the universal property differ by a unique automorphism
of the shifted dualizing complex: there is a unique isomorphism `u : ω ≅ ω` with
`R[f].map u.hom ≫ τ₁ = τ₂`, and then `R[f].map u.hom ≫ τ₁ = τ₂` also satisfies the universal
property. -/
theorem nodalTrace_eq_of_bijective
    {S C : Scheme.{u}} (f : C ⟶ S) {ω : DerivedCategory C.Modules}
    {τ₁ τ₂ : R[f].obj ω ⟶ derivedStructureSheaf S}
    (h₁ : ∀ (K : DerivedCategory C.Modules),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ ω => R[f].map t ≫ τ₁))
    (h₂ : ∀ (K : DerivedCategory C.Modules),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
      Function.Bijective (fun t : K ⟶ ω => R[f].map t ≫ τ₂))
    (hω : ∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj ω).IsQuasicoherent) :
    ∃ u : ω ≅ ω, R[f].map u.hom ≫ τ₁ = τ₂ := by
  have hsurj₁ := (h₁ ω hω).2
  obtain ⟨t, ht⟩ := hsurj₁ τ₂
  obtain ⟨s, hs⟩ := (h₂ ω hω).2 τ₁
  change R[f].map t ≫ τ₁ = τ₂ at ht
  change R[f].map s ≫ τ₂ = τ₁ at hs
  have hst : s ≫ t = 𝟙 ω := by
    apply (h₁ ω hω).1
    calc R[f].map (s ≫ t) ≫ τ₁ = R[f].map s ≫ (R[f].map t ≫ τ₁) := by
          rw [Functor.map_comp, Category.assoc]
      _ = R[f].map s ≫ τ₂ := by rw [ht]
      _ = R[f].map (𝟙 ω) ≫ τ₁ := by rw [hs]; simp
  have hts : t ≫ s = 𝟙 ω := by
    apply (h₂ ω hω).1
    calc R[f].map (t ≫ s) ≫ τ₂ = R[f].map t ≫ (R[f].map s ≫ τ₂) := by
          rw [Functor.map_comp, Category.assoc]
      _ = R[f].map t ≫ τ₁ := by rw [hs]
      _ = R[f].map (𝟙 ω) ≫ τ₂ := by rw [ht]; simp
  exact ⟨⟨t, s, hts, hst⟩, ht⟩

end HodgeAtoms

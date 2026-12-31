module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.affineBaseChangeChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.regularSequenceBaseChangeSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulFlatPrefixChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChartBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- Charts with the Koszul formula around every point of the curve give such charts around every
point of the base-changed curve. -/
theorem IsNodalKoszulChart.exists_cover_baseChange {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] [CommRing R'] [AddCommGroup M'] [Module R' M'] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R' M') (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (hψR : ∀ x : R, ψ (algebraMap R _ x) = algebraMap R' _ (φ x))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (hθ : ∀ n : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ n))
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    {C' : Scheme.{u}} (f' : C' ⟶ Spec (CommRingCat.of R')) [PrestableFamily f']
    (i' : C' ⟶ Proj (homogeneousSubmodule R' M')) [IsClosedImmersion i']
    (hi' : i' ≫ projToSpec R' M' = f') (g' : C' ⟶ C)
    (sq : IsPullback g' f' f (Spec.map (CommRingCat.ofHom φ)))
    (sqi : IsPullback g' i' i (Proj.map ψ hψ))
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (κ : R[i].obj ((D[C, -1]).obj DualizingLine[f]) ⟶
      (D[Proj (homogeneousSubmodule R M), -((c + 1 : ℕ) : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
    (hr' : IsRegularClosedImmersion i') (hs' : SmoothOfRelativeDimension (c + 1) (projToSpec R' M'))
    (rank' : ∀ x : C', ∃ U : C'.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C'.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i'.conormal.obj.over U))
    (κ' : R[i'].obj ((D[C', -1]).obj DualizingLine[f']) ⟶
      (D[Proj (homogeneousSubmodule R' M'), -((c + 1 : ℕ) : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R' M') (-((c + 1 : ℕ) + 1 : ℤ))))
    (hκ : (derivedPushforwardBaseChange i i' (Proj.map ψ hψ) g' ⟨sqi.w⟩).app _ ≫
        R[i'].map (nodalShiftedLineMap sq) ≫ κ' =
      L[Proj.map ψ hψ].map κ ≫ isSchemeAffinePullSingle (Proj.map ψ hψ) (-((c + 1 : ℕ) : ℤ))
        (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _)))
    (hBC : IsIso ((derivedPushforwardBaseChange i i' (Proj.map ψ hψ) g' ⟨sqi.w⟩).app
      ((D[C, -1]).obj DualizingLine[f])))
    (hD' : ((SheafOfModules.exteriorPower C'.sheaf (c + 1)).obj ((pullback i').obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R' M')).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R' M').base).homEquiv
          (Spec (CommRingCat.of R')).sheaf (Proj (homogeneousSubmodule R' M')).sheaf).symm
            ⟨(projToSpec R' M').c⟩).hom)) : (Proj (homogeneousSubmodule R' M')).Modules))).IsQuasicoherent)
    (hΩ' : (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R' M')).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R' M').base).homEquiv
          (Spec (CommRingCat.of R')).sheaf (Proj (homogeneousSubmodule R' M')).sheaf).symm
            ⟨(projToSpec R' M').c⟩).hom)) : (Proj (homogeneousSubmodule R' M')).Modules).IsQuasicoherent)
    (hcov : ∀ x : C, ∃
      (A : CommRingCat.{u}) (r : Fin c → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
      (_ : IsOpenImmersion a)
      (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
      (_ : Flat k) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
      (eI : (pullback a).obj i.ker.sheaf
        ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
      (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
      (t : (pullback a).obj (Proj.twistingSheaf
        (homogeneousSubmodule R M)
        (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)),
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) ∧
      IsOrderedConormalDeterminant i r a k sq eI eE ∧
      IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sq eE t ∧ ∃ y, k y = x) :
    ∀ x : C', ∃
      (A : CommRingCat.{u}) (r : Fin c → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R' M'))
      (_ : IsOpenImmersion a)
      (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C')
      (_ : Flat k) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i' a)
      (eI : (pullback a).obj i'.ker.sheaf
        ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
      (eE : (pullback k).obj ((SheafOfModules.exteriorPower C'.sheaf c).obj i'.conormal.obj) ≅ 𝟙_ _)
      (t : (pullback a).obj (Proj.twistingSheaf
        (homogeneousSubmodule R' M')
        (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)),
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) ∧
      IsOrderedConormalDeterminant i' r a k sq eI eE ∧
      IsNodalKoszulChart c b' f' i' hi' hr' hs' rank' κ' A r a k sq eE t ∧ ∃ y, k y = x := by
  intro x
  obtain ⟨A, r, a, ha, k, hk, sqk, eI, eE, t, hreg, hord, hch, y, hy⟩ := hcov (g' x)
  have H := IsNodalKoszulOver.of_chart c b f i hi hr hs rank κ a r k sqk eI eE t hreg hord hch
  obtain ⟨A₁, j, hj, hz, r₁, k₁, hk₁, sq₁, eI₁, eE₁, t₁, hreg₁, hord₁, hch₁, ρ, hρ, hfl⟩ :=
    exists_flatPrefixes_chart c b f i hi hr hs rank κ a r k sqk eI eE t hreg hord hch y
  obtain ⟨A', a', χ, ha', sqa⟩ := exists_affine_baseChange_chart sqP (j ≫ a)
  have hreg' := isWeaklyRegular_of_isPullback_flatPrefixes φ sqP (j ≫ a) a' χ sqa ρ hρ r₁ hreg₁ hfl
  obtain ⟨z', hz', -⟩ := Scheme.exists_preimage_of_isPullback sqa (i' x) hz.choose (by
    rw [← Scheme.Hom.comp_apply, ← sqi.w, Scheme.Hom.comp_apply, ← hy, hz.choose_spec])
  obtain ⟨r', k', hk', sq', eI', eE', t', hreg'', hord', hch'⟩ :=
    (IsNodalKoszulChart.baseChange c b b' φ ψ hψ hψb hψR sqP hθ f i hi f' i' hi' g' sq sqi hr hs rank κ
      hr' hs' rank' κ' hκ hBC hD' hΩ' χ r₁ (j ≫ a) a' sqa k₁ sq₁ eI₁ eE₁ t₁ hreg₁ hreg' hord₁
      hch₁).exists_chart
  refine ⟨A', r', a', ha', k', hk', sq', eI', eE', t', hreg'', hord', hch', ?_⟩
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback sq' x z' hz'.symm
  exact ⟨w, hw⟩

end HodgeAtoms

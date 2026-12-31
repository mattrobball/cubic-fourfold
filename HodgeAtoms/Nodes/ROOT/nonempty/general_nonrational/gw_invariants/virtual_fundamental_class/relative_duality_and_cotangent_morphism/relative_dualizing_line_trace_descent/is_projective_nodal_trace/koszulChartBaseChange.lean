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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulChartBaseChangeGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOverRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.conormalBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.orderedDeterminantBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChangeIso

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

/-- The Koszul formula at a chart passes to the base change of the chart. -/
theorem IsNodalKoszulChart.baseChange {R M R' M' : Type u} [CommRing R] [AddCommGroup M]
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
    (hN : IsIso ((derivedPushforwardBaseChange i i' (Proj.map ψ hψ) g' ⟨sqi.w⟩).app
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
    {A A' : CommRingCat.{u}} (χ : A ⟶ A') (r : Fin c → A)
    (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (a' : Spec A' ⟶ Proj (homogeneousSubmodule R' M')) [IsOpenImmersion a']
    (sqa : IsPullback a' (Spec.map χ) (Proj.map ψ hψ) a)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) [Flat k]
    (sqk : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hreg' : RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn (χ.hom ∘ r)))
    (hord : IsOrderedConormalDeterminant i r a k sqk eI eE)
    (H : IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sqk eE t) :
    IsNodalKoszulOver c b' f' i' hi' hr' hs' rank' κ' a' := by
  have hs0 := span_range_dotProductEquiv_comp χ.hom r
  have hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ.hom ∘ r)))).comap χ.hom := by
    rw [hs0]
    exact Ideal.le_comap_map
  obtain ⟨hΩ, hD, htr⟩ := (isNodalKoszulChart_iff c b f i hi hr hs rank κ A r a k sqk eE t).mp H
  obtain ⟨lam, hlam0⟩ : ∃ lam : (pullback g').obj DualizingLine[f] ≅ DualizingLine[f'],
      lam = ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose ‹PrestableFamily f› sq) := ⟨_, rfl⟩
  have hshift : nodalShiftedLineMap sq = isSchemeAffinePullSingle g' (-1) lam := by
    rw [nodalShiftedLineMap_eq, isSchemeAffinePullSingle_eq, hlam0]
  have hlam : IsIso (isSchemeAffinePullSingle g' (-1) lam) := by
    rw [← hshift, nodalShiftedLineMap_eq]
    exact nodalLineShiftIsIso f g' _
  have hκ2 : (derivedPushforwardBaseChange i i' (Proj.map ψ hψ) g' ⟨sqi.w⟩).app
        ((D[C, -1]).obj DualizingLine[f]) ≫ R[i'].map (isSchemeAffinePullSingle g' (-1) lam) ≫ κ' =
      L[Proj.map ψ hψ].map κ ≫ isSchemeAffinePullSingle (Proj.map ψ hψ) (-((c + 1 : ℕ) : ℤ))
        (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _)) := by
    rw [← hshift]
    exact hκ
  have hκd := koszulDegree_baseChange i i' (Proj.map ψ hψ) g' ⟨sqi.w⟩
    (isSchemeAffinePullSingle g' (-1) lam)
    (show -((c + 1 : ℕ) : ℤ) = -1 - c by omega) (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _)) κ κ' hκ2
  have hfl : Flat (i ≫ projToSpec R M) := by rw [hi]; infer_instance
  obtain ⟨k', hkf, sq', ek, N, hNc, ν, hν, eI', hord', htr'⟩ :=
    exists_koszulChart_baseChange i i' (Proj.map ψ hψ) g' sqi (projToSpec R M) (projToSpec R' M') _ sqP
      χ.hom r hI a a' sqa k sqk
      DualizingLine[f] (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))
      DualizingLine[f'] (Proj.twistingSheaf (homogeneousSubmodule R' M') (-((c + 1 : ℕ) + 1 : ℤ)))
      lam (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _)) hN hlam _ _ hκd _ t hreg hreg' eI eE hord htr
  have he := nodalKoszulFrame_baseChange c b b' φ ψ hψ hψb hψR sqP hθ f i hi f' i' hi' g' sq sqi hr hs
    rank hr' hs' rank' χ.hom r hI a a' sqa k sqk k' sq' ek N hNc ν hν eE t lam hlam0 hD hD'
  have htr'' := (congrArg (fun ℓ => IsSchemeAffineKoszulTrace i' _ _ _ (χ.hom ∘ r) a' k' sq' ℓ
    (pullbackSquareTransport sqa.w (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _)) ≪≫ targetFrameRestrict _ a t)) he).mpr htr'
  exact IsNodalKoszulOver.of_chart c b' f' i' hi' hr' hs' rank' κ' a' (χ.hom ∘ r) k' sq' eI'
    (pullbackSquareTransport ek ν ≪≫ pullbackFrameRestrict _ k eE)
    (pullbackSquareTransport sqa.w (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-((c + 1 : ℕ) + 1 : ℤ))) (hθ _)) ≪≫ targetFrameRestrict _ a t) hreg' hord'
    ((isNodalKoszulChart_iff c b' f' i' hi' hr' hs' rank' κ' A' (χ.hom ∘ r) a' k' sq' _ _).mpr
      ⟨hΩ', hD', htr''⟩)

end HodgeAtoms

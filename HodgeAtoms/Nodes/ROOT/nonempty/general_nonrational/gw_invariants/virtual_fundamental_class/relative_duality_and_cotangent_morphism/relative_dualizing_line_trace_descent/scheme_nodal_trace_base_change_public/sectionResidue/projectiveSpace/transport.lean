module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.transportHelpers.chartPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.transportHelpers.sourceFrame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.transportHelpers.koszulBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.transportHelpers.targetFrame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.transportHelpers.wedgeBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.transportHelpers.baseChangeIso

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- Under an affine open change of base of projective space preserving the chosen coordinates and
with invertible twist comparisons, suppose the section lies over one coordinate open and one affine
Koszul presentation. A compatible pullback map admits a weakly regular Koszul presentation of the
entire pulled-back section with the differential wedge frame and quotient isomorphic to the new
base, and the section lies in that coordinate open. -/
theorem projectiveResidue_transport {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    {R' M' : Type u} [CommRing R'] [AddCommGroup M'] [Module R' M']
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M') (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (hψR : ∀ x : R, ψ (algebraMap R _ x) = algebraMap R' _ (φ x))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (hθ : ∀ n : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ n))
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (ρ : R[σ].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R M), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))))
      (σ' : Spec (CommRingCat.of R') ⟶ Proj (homogeneousSubmodule R' M'))
      (hσ' : σ' ≫ projToSpec R' M' = 𝟙 _)
      (ρ' : R[σ'].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R' M'), -(n : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))))
      (sqσ : IsPullback (Spec.map (CommRingCat.ofHom φ)) σ' σ (Proj.map ψ hψ))
    (he : directImageBaseChange σ σ' (Proj.map ψ hψ) (Spec.map (CommRingCat.ofHom φ)) ⟨sqσ.w⟩ 0
        (Scheme.Modules.pullbackObjUnitIso _) ≫ ρ' = L[Proj.map ψ hψ].map ρ ≫ (isSchemeAffinePullSingle (Proj.map ψ hψ) (-(n : ℤ))
          (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _))))
    (A₀ : CommRingCat.{u}) (g₀ : Fin n → A₀)
      (a₀ : Spec A₀ ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a₀]
      (k₀ : V[A₀, g₀] ⟶ Spec (CommRingCat.of R)) (sq₀ : IsPullback k₀ quot[A₀, g₀] σ a₀)
      (t₀ : (pullback a₀).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A₀ A₀))
    (hg : RingTheory.Sequence.IsWeaklyRegular A₀ (List.ofFn g₀))
    (ht : IsFrameOfSection a₀ t₀ ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (a₀ ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a₀ g₀)))
    (hr : IsKoszulTraceDegreeZero σ _ _ (by omega) ρ g₀ a₀ k₀ sq₀ (structureSheafFrame k₀) t₀)
    (j : ULift.{u} (Fin (n + 1)))
    (hj : ∀ z, σ (Spec.map (CommRingCat.ofHom φ) z) ∈ Set.range a₀ ∧
        σ (Spec.map (CommRingCat.ofHom φ) z) ∈
          Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j))) :
    ∃ (A : CommRingCat.{u}) (g : Fin n → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R' M')) (_ : IsOpenImmersion a)
      (k : V[A, g] ⟶ Spec (CommRingCat.of R')) (sq : IsPullback k quot[A, g] σ' a)
      (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A A)),
      (∀ z, σ' z ∈ Proj.basicOpen (homogeneousSubmodule R' M') (SymmetricAlgebra.ι R' M' (b' j))) ∧
      IsIso k ∧ RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g) ∧
      IsFrameOfSection a t ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R' M') a g)) ∧
      IsKoszulTraceDegreeZero σ' _ _ (by omega) ρ' g a k sq (structureSheafFrame k) t := by
  let _ := hψR
  let _ := hσ'
  let v : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R) := Spec.map (CommRingCat.ofHom φ)
  let h : Proj (homogeneousSubmodule R' M') ⟶ Proj (homogeneousSubmodule R M) := Proj.map ψ hψ
  have : IsOpenImmersion h :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sqP.flip inferInstance
  obtain ⟨A, χ, hI, a, ha, sqa, k, sq, ek, hj', hk_iso, hg'⟩ :=
    exists_projectiveResidue_chartPullback n b b' φ ψ hψ hψb sqP σ σ' sqσ A₀ g₀ a₀ k₀ sq₀ hg j hj
  let θT : (pullback h).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
      Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)) :=
    @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _)
  let t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))) ≅
      tilde (ModuleCat.of A A) :=
    pullbackSquareTransport sqa.w θT ≪≫ targetFrameRestrict (Spec.map (CommRingCat.ofHom χ)) a₀ t₀
  have hBC := isIso_derivedPushforwardBaseChange_projSection_unit h σ hσ σ' v sqσ
  let q : V[A, χ ∘ g₀] ⟶ V[A₀, g₀] := Spec.map (CommRingCat.ofHom (Ideal.quotientMap
    (Ideal.span (Set.range (dotProductEquiv A (Fin n) (χ ∘ g₀)))) χ hI))
  have hr' : IsKoszulTraceDegreeZero σ' _ _ (by omega) ρ' (χ ∘ g₀) a k sq (structureSheafFrame k) t :=
    isKoszulTraceDegreeZero_baseChange σ σ' h v sqσ
      (SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf)
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))
      (SheafOfModules.unit (Spec (CommRingCat.of R')).ringCatSheaf)
      (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))
      (Scheme.Modules.pullbackObjUnitIso v) θT (by omega) ρ ρ' he hBC χ g₀ hI a₀ a sqa
      k₀ sq₀ k sq ek (structureSheafFrame k₀) (structureSheafFrame k)
      (pullbackSquareTransport_structureSheafFrame v q k₀ k ek) t₀ hg hg' hr
  have hle : a ''ᵁ ⊤ ≤ h ⁻¹ᵁ (a₀ ''ᵁ ⊤) := by
    rintro x ⟨y, -, rfl⟩
    change h (a y) ∈ a₀ ''ᵁ ⊤
    have hy : h (a y) = a₀ (Spec.map (CommRingCat.ofHom χ) y) :=
      congrArg (fun f : Spec A ⟶ Proj (homogeneousSubmodule R M) => f y) sqa.w
    rw [hy]
    exact ⟨Spec.map (CommRingCat.ofHom χ) y, trivial, rfl⟩
  have hw := projectiveSpaceDifferentialTwist_pullback_affineChartWedge n b b' φ ψ hψ hψb sqP hθ
    χ a₀ a sqa.w g₀ hle
  have ht' : IsFrameOfSection a t
      ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R' M') a (χ ∘ g₀))) :=
    isFrameOfSection_baseChange h (Spec.map (CommRingCat.ofHom χ)) a₀ a sqa.w θT t₀ _ _ hle hw ht
  exact ⟨A, χ ∘ g₀, a, ha, k, sq, t, hj', hk_iso, hg', ht', hr'⟩

end HodgeAtoms

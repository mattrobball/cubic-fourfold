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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.sectionBaseChange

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

/-- Under an affine open change of base of projective space induced by a basis-preserving graded map with invertible twist comparisons, a section and a map from its derived direct image of the structure sheaf to the canonical twist in degree minus the relative dimension pull back to a section in a Cartesian square and a compatible map. The induced derived section commutes with direct-image base change and the canonical unit and twist identifications. -/
theorem projectiveResidue_sectionMap {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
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
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))) :
    ∃ (σ' : Spec (CommRingCat.of R') ⟶ Proj (homogeneousSubmodule R' M'))
      (hσ' : σ' ≫ projToSpec R' M' = 𝟙 _)
      (ρ' : R[σ'].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R' M'), -(n : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))))
      (sqσ : IsPullback (Spec.map (CommRingCat.ofHom φ)) σ' σ (Proj.map ψ hψ)),
      directImageBaseChange σ σ' (Proj.map ψ hψ) (Spec.map (CommRingCat.ofHom φ)) ⟨sqσ.w⟩ 0
        (Scheme.Modules.pullbackObjUnitIso _) ≫ ρ' = L[Proj.map ψ hψ].map ρ ≫ (isSchemeAffinePullSingle (Proj.map ψ hψ) (-(n : ℤ))
          (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _))) ∧
      L[Spec.map (CommRingCat.ofHom φ)].map (structureSheafIdentityUnit _ ≫
        (derivedPushforwardCompIso (𝟙 _) σ (projToSpec R M) hσ).hom.app _ ≫ R[projToSpec R M].map ρ) ≫
        (Scheme.Modules.derivedPushforwardBaseChange (projToSpec R M) (projToSpec R' M')
          (Spec.map (CommRingCat.ofHom φ)) (Proj.map ψ hψ) ⟨sqP.w⟩).app _ ≫
        R[projToSpec R' M'].map (isSchemeAffinePullSingle (Proj.map ψ hψ) (-(n : ℤ))
          (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _))) =
      (derivedPullbackStructureSheafIso (Spec.map (CommRingCat.ofHom φ))).hom ≫ structureSheafIdentityUnit _ ≫
        (derivedPushforwardCompIso (𝟙 _) σ' (projToSpec R' M') hσ').hom.app _ ≫ R[projToSpec R' M'].map ρ' := by
  exact projectiveResidue_sectionBaseChange (projToSpec R M) (projToSpec R' M')
    (Spec.map (CommRingCat.ofHom φ)) (Proj.map ψ hψ) sqP σ hσ ρ
    (isSchemeAffinePullSingle (Proj.map ψ hψ) (-(n : ℤ))
      (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _)))

end HodgeAtoms

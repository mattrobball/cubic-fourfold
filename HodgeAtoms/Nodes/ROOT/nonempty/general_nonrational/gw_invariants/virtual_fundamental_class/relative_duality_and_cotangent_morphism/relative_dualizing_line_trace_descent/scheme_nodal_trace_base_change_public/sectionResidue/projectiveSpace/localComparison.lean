module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveSpaceTraceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveSpaceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.shrink
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.sectionMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.transport

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.composite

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

/-- After shrinking the base the trace composite is computed on a single affine chart. -/
theorem projectiveResidue_localComparison {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (τ : R[projToSpec R M].obj ((D[Proj (homogeneousSubmodule R M), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))) ⟶ derivedStructureSheaf _)
    (hτ : IsProjectiveSpaceNormalizedTrace n b τ)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (ρ : R[σ].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R M), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))))
    (h : ∀ x : Spec (CommRingCat.of R), ∃ (A : CommRingCat.{u}) (g : Fin n → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) (_ : IsOpenImmersion a)
      (k : V[A, g] ⟶ Spec (CommRingCat.of R)) (sq : IsPullback k quot[A, g] σ a)
      (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A A)),
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g) ∧
      IsFrameOfSection a t ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g)) ∧
      IsKoszulTraceDegreeZero σ _ _ (by omega) ρ g a k sq (structureSheafFrame k) t ∧ ∃ y, k y = x) 
    (x : Spec (CommRingCat.of R)) :
    ∃ (R' : Type u) (_ : CommRing R') (v : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
      (_ : IsOpenImmersion v) (y : Spec (CommRingCat.of R'))
      (M' : Type u) (_ : AddCommGroup M') (_ : Module R' M')
      (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R' M')
      (τ' : R[projToSpec R' M'].obj ((D[Proj (homogeneousSubmodule R' M'), -(n : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ)))) ⟶ derivedStructureSheaf _)
      (σ' : Spec (CommRingCat.of R') ⟶ Proj (homogeneousSubmodule R' M'))
      (hσ' : σ' ≫ projToSpec R' M' = 𝟙 _)
      (ρ' : R[σ'].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R' M'), -(n : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))))
      (j : ULift.{u} (Fin (n + 1))) (A : CommRingCat.{u}) (g : Fin n → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R' M')) (_ : IsOpenImmersion a)
      (k : V[A, g] ⟶ Spec (CommRingCat.of R')) (sq : IsPullback k quot[A, g] σ' a)
      (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A A)),
      v y = x ∧ IsProjectiveSpaceNormalizedTrace n b' τ' ∧
      (∀ z, σ' z ∈ Proj.basicOpen (homogeneousSubmodule R' M') (SymmetricAlgebra.ι R' M' (b' j))) ∧
      IsIso k ∧ RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g) ∧
      IsFrameOfSection a t ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R' M') a g)) ∧
      IsKoszulTraceDegreeZero σ' _ _ (by omega) ρ' g a k sq (structureSheafFrame k) t ∧
      L[v].map (structureSheafIdentityUnit _ ≫
        (derivedPushforwardCompIso (𝟙 _) σ (projToSpec R M) hσ).hom.app _ ≫
        R[projToSpec R M].map ρ ≫ τ) ≫ (derivedPullbackStructureSheafIso v).hom =
      (derivedPullbackStructureSheafIso v).hom ≫ structureSheafIdentityUnit _ ≫
        (derivedPushforwardCompIso (𝟙 _) σ' (projToSpec R' M') hσ').hom.app _ ≫
        R[projToSpec R' M'].map ρ' ≫ τ' := by
  obtain ⟨A₀, g₀, a₀, ha₀, k₀, sq₀, t₀, hg₀, ht₀, hr₀, z, hz⟩ := h x
  have hx : σ x ∈ Set.range a₀ := by
    rw [← hz]
    exact ⟨quot[A₀, g₀] z, congrArg (fun f : V[A₀, g₀] ⟶ Proj (homogeneousSubmodule R M) => f z) sq₀.w.symm⟩
  obtain ⟨R', hR', φ, hv, y, M', hM', hmod, b', j, hy, hj⟩ := projectiveResidue_shrink n b σ hσ A₀ a₀ _ hx
  obtain ⟨ψ, hψ, hb, hR, sqP, hθ⟩ := exists_projectiveSpace_baseChange b b' φ
  obtain ⟨τ', hn, he⟩ := projectiveSpaceNormalizedTrace_baseChange n b b' φ ψ hψ hb hR sqP hθ τ hτ
  obtain ⟨σ', hσ', ρ', sqσ, hr, hsec⟩ :=
    projectiveResidue_sectionMap n b b' φ ψ hψ hb hR sqP hθ σ hσ ρ
  obtain ⟨A, g, a, ha, k, sq, t, hj', hk, hg, ht, hρ⟩ :=
    projectiveResidue_transport n b b' φ ψ hψ hb hR sqP hθ σ hσ ρ σ' hσ' ρ' sqσ hr
      A₀ g₀ a₀ k₀ sq₀ t₀ hg₀ ht₀ hr₀ j hj
  refine ⟨R', hR', Spec.map (CommRingCat.ofHom φ), hv, y, M', hM', hmod, b', τ', σ', hσ', ρ', j, A, g, a, ha, k, sq, t,
    hy, hn, hj', hk, hg, ht, hρ, ?_⟩
  exact projectiveResidue_composite L[Spec.map (CommRingCat.ofHom φ)]
    (structureSheafIdentityUnit _) ((derivedPushforwardCompIso (𝟙 _) σ (projToSpec R M) hσ).hom.app _)
    (R[projToSpec R M].map ρ) τ (structureSheafIdentityUnit _)
    ((derivedPushforwardCompIso (𝟙 _) σ' (projToSpec R' M') hσ').hom.app _)
    (R[projToSpec R' M'].map ρ') τ' (derivedPullbackStructureSheafIso (Spec.map (CommRingCat.ofHom φ))).hom
    ((Scheme.Modules.derivedPushforwardBaseChange (projToSpec R M) (projToSpec R' M')
      (Spec.map (CommRingCat.ofHom φ)) (Proj.map ψ hψ) ⟨sqP.w⟩).app _)
    (R[projToSpec R' M'].map (isSchemeAffinePullSingle (Proj.map ψ hψ) (-(n : ℤ))
      (@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _)))) hsec he

end HodgeAtoms

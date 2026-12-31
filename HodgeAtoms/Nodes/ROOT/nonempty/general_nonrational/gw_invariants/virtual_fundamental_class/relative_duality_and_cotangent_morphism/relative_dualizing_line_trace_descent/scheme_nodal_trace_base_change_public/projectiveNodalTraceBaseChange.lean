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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveSpaceBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveNodalTraceBaseChangeAlong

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
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

local notation "Rel[" sq ", " g ", " τ ", " τ' "]" =>
  nodalDirectImageBaseChange sq ≫ τ' = (L[g]).map τ ≫ can[g]

/-- A projective embedding of a nodal family pulls back along every map of affine bases, and the
projectively normalized trace pulls back to a projectively normalized trace. -/
theorem IsProjectiveNodalTrace.exists_baseChange {R M R' : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [CommRing R']
    (c : ℕ) (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (g : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R)) {C' : Scheme.{u}} (g' : C' ⟶ C)
    (f' : C' ⟶ Spec (CommRingCat.of R')) [PrestableFamily f'] (sq : IsPullback g' f' f g) :
    ∃ (i' : C' ⟶ Proj (homogeneousSubmodule R' (ULift.{u} (Fin (c + 1 + 1)) → R'))) (_ : IsClosedImmersion i')
      (hi' : i' ≫ projToSpec R' (ULift.{u} (Fin (c + 1 + 1)) → R') = f'),
      ∀ (τ : E[C, f] ⟶ derivedStructureSheaf _) (τ' : E[C', f'] ⟶ derivedStructureSheaf _),
        Rel[sq, g, τ, τ'] → IsProjectiveNodalTrace c basis f i hi τ →
          IsProjectiveNodalTrace c (Pi.basisFun R' _) f' i' hi' τ' := by
  obtain ⟨φ, rfl⟩ : ∃ φ : R →+* R', Spec.map (CommRingCat.ofHom φ) = g :=
    ⟨(Spec.preimage g).hom, by simp⟩
  obtain ⟨ψ, hψ, hψb, hψR, sqP, hθ⟩ := exists_projectiveSpace_baseChange basis
    (Pi.basisFun R' (ULift.{u} (Fin (c + 1 + 1)))) φ
  obtain ⟨i', hi'1, hi'⟩ : ∃ i' : C' ⟶ Proj (homogeneousSubmodule R'
      (ULift.{u} (Fin (c + 1 + 1)) → R')), i' ≫ Proj.map ψ hψ = g' ≫ i ∧
        i' ≫ projToSpec R' (ULift.{u} (Fin (c + 1 + 1)) → R') = f' :=
    ⟨sqP.lift (g' ≫ i) f' (by rw [Category.assoc, hi, sq.w]), sqP.lift_fst _ _ _, sqP.lift_snd _ _ _⟩
  have sqi : IsPullback g' i' i (Proj.map ψ hψ) := by
    refine IsPullback.of_bot ?_ hi'1.symm sqP
    rw [hi', hi]
    exact sq
  have hcl : IsClosedImmersion i' := MorphismProperty.of_isPullback sqi inferInstance
  exact ⟨i', hcl, hi', fun τ τ' hrel hτ => hτ.baseChange c basis _ φ ψ hψ hψb hψR sqP hθ f i hi f' i'
    hi' g' sq sqi τ τ' hrel⟩

end HodgeAtoms

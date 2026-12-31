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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.compositeBaseChange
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
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

local notation "Rel[" sq ", " g ", " τ ", " τ' "]" =>
  nodalDirectImageBaseChange sq ≫ τ' = (L[g]).map τ ≫ can[g]

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- The base change of a composite trace is the composite of the base changes. -/
theorem nodalTrace_eq_composite {C P S C' P' S' : Scheme.{u}} [CompactSpace S]
    [QuasiSeparatedSpace S] [CompactSpace S'] [QuasiSeparatedSpace S'] (f : C ⟶ S)
    [PrestableFamily f] (i : C ⟶ P)
    (p : P ⟶ S) (hf : i ≫ p = f) (f' : C' ⟶ S') [PrestableFamily f'] (i' : C' ⟶ P') (p' : P' ⟶ S')
    (hf' : i' ≫ p' = f') (g : S' ⟶ S) (h : P' ⟶ P) (g' : C' ⟶ C)
    (sq : IsPullback g' f' f g) (wi : CommSq g' i' i h) (wp : CommSq h p' p g)
    {W : DerivedCategory P.Modules} {W' : DerivedCategory P'.Modules}
    (κ : R[i].obj ((D[C, -1]).obj DualizingLine[f]) ⟶ W) (τP : R[p].obj W ⟶ derivedStructureSheaf S)
    (κ' : R[i'].obj ((D[C', -1]).obj DualizingLine[f']) ⟶ W')
    (τP' : R[p'].obj W' ⟶ derivedStructureSheaf S') (Θ : L[h].obj W ⟶ W')
    (hκ : (derivedPushforwardBaseChange i i' h g' wi).app _ ≫ R[i'].map (nodalShiftedLineMap sq) ≫ κ' =
      L[h].map κ ≫ Θ)
    (hN : (derivedPushforwardBaseChange p p' g h wp).app W ≫ R[p'].map Θ ≫ τP' =
      L[g].map τP ≫ can[g])
    (τ : E[C, f] ⟶ derivedStructureSheaf _) (τ' : E[C', f'] ⟶ derivedStructureSheaf _)
    (hrel : Rel[sq, g, τ, τ'])
    (hτ : τ = (Scheme.Modules.derivedPushforwardCompIso f i p hf).hom.app _ ≫ R[p].map κ ≫ τP) :
    τ' = (Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.app _ ≫ R[p'].map κ' ≫ τP' := by
  have hiso : IsIso (nodalDirectImageBaseChange sq) := nodalDirectImageBaseChange_isIso sq
  refine (cancel_epi (nodalDirectImageBaseChange sq)).mp (hrel.trans ?_)
  rw [hτ, nodalDirectImageBaseChange_eq sq ⟨sq.w⟩]
  exact nodalTraceComposite_baseChange f i p hf f' i' p' hf' g h g' ⟨sq.w⟩ wi wp κ τP κ' τP'
    (nodalShiftedLineMap sq) Θ hκ hN

end HodgeAtoms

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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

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

/-- Derived base change for a composite, followed by the direct image of a map out of the pullback. -/
theorem derivedPushforwardBaseChange_comp_map {C P S C' P' S' : Scheme.{u}} (f : C ⟶ S) (i : C ⟶ P)
    (p : P ⟶ S) (hf : i ≫ p = f) (f' : C' ⟶ S') (i' : C' ⟶ P') (p' : P' ⟶ S')
    (hf' : i' ≫ p' = f') (g : S' ⟶ S) (h : P' ⟶ P) (g' : C' ⟶ C)
    (wf : CommSq g' f' f g) (wi : CommSq g' i' i h) (wp : CommSq h p' p g)
    (K : DerivedCategory C.Modules) {N : DerivedCategory C'.Modules} (φ : L[g'].obj K ⟶ N) :
    ((derivedPushforwardBaseChange f f' g g' wf).app K ≫ R[f'].map φ) ≫
        (Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.app N =
      L[g].map ((Scheme.Modules.derivedPushforwardCompIso f i p hf).hom.app K) ≫
        (derivedPushforwardBaseChange p p' g h wp).app (R[i].obj K) ≫
          R[p'].map ((derivedPushforwardBaseChange i i' h g' wi).app K ≫ R[i'].map φ) := by
  have h1 := derivedPushforwardBaseChange_comp f i p hf f' i' p' hf' g h g' wf wi wp K
  have h2 := (Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.naturality φ
  refine (Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k) h2).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  rw [CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rfl

/-- `derivedPushforwardBaseChange_comp_map` for `directImageBaseChange`. -/
theorem directImageBaseChange_comp {C P S C' P' S' : Scheme.{u}} (f : C ⟶ S) (i : C ⟶ P)
    (p : P ⟶ S) (hf : i ≫ p = f) (f' : C' ⟶ S') (i' : C' ⟶ P') (p' : P' ⟶ S')
    (hf' : i' ≫ p' = f') (g : S' ⟶ S) (h : P' ⟶ P) (g' : C' ⟶ C)
    (wf : CommSq g' f' f g) (wi : CommSq g' i' i h) (wp : CommSq h p' p g) (n : ℤ)
    {L : C.Modules} {N : C'.Modules} (e : (Scheme.Modules.pullback g').obj L ≅ N) :
    directImageBaseChange f f' g g' wf n e ≫
        (Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.app _ =
      L[g].map ((Scheme.Modules.derivedPushforwardCompIso f i p hf).hom.app _) ≫
        (derivedPushforwardBaseChange p p' g h wp).app (R[i].obj _) ≫
          R[p'].map (directImageBaseChange i i' h g' wi n e) := by
  rw [directImageBaseChange_eq, directImageBaseChange_eq]
  exact derivedPushforwardBaseChange_comp_map f i p hf f' i' p' hf' g h g' wf wi wp _ _

end HodgeAtoms

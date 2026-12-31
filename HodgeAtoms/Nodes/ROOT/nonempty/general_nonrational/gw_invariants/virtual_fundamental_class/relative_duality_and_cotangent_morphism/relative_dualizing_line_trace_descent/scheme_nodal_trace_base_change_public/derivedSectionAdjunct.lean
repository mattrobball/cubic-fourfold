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
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedSectionAdjunct.mateTranspose
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackSquareStructureSheafIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback derivedAdjunction
  derivedPushforwardBaseChange_eq_mate derivedPullbackSquareStructureSheafIso
  derivedPullbackSquareIso)
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)
open Opposite TopologicalSpace
open CategoryTheory.Limits (IsTerminal isTerminalTop)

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

/-- The adjunct of the base change of a section of a derived direct image is the pullback of the
adjunct of the section. -/
theorem derivedSection_adjunct_baseChange {P S P' S' : Scheme.{u}} (p : P ⟶ S) (p' : P' ⟶ S')
    (g : S' ⟶ S) (h : P' ⟶ P) (w : CommSq h p' p g) {W : DerivedCategory P.Modules}
    {W' : DerivedCategory P'.Modules} (Θ : L[h].obj W ⟶ W')
    (ξ : derivedStructureSheaf S ⟶ R[p].obj W) :
    (derivedPullbackStructureSheafIso p').inv ≫
        ((derivedAdjunction p').homEquiv (derivedStructureSheaf S') W').symm
          ((derivedPullbackStructureSheafIso g).inv ≫ L[g].map ξ ≫
            (derivedPushforwardBaseChange p p' g h w).app W ≫ R[p'].map Θ) =
      (derivedPullbackStructureSheafIso h).inv ≫
        L[h].map ((derivedPullbackStructureSheafIso p).inv ≫
          ((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ) ≫ Θ := by
  have hss := derivedPullbackSquareStructureSheafIso p p' g h w
  have hmate := derivedPushforwardBaseChange_eq_mate p p' g h w
  have hm := mateTranspose_eq (derivedAdjunction p) (derivedAdjunction p')
    (derivedPullbackSquareIso p p' g h w) ξ Θ
  have hsq : (derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S) ≫
      (derivedPullbackSquareIso p p' g h w).inv.app (derivedStructureSheaf S) = 𝟙 _ := by
    rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
  have EqStar : ((derivedPullbackStructureSheafIso p').inv ≫
        L[p'].map ((derivedPullbackStructureSheafIso g).inv)) ≫
          (derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S) =
      (derivedPullbackStructureSheafIso h).inv ≫
        L[h].map ((derivedPullbackStructureSheafIso p).inv) := by
    have key : ((((derivedPullbackStructureSheafIso p').inv ≫
            L[p'].map ((derivedPullbackStructureSheafIso g).inv)) ≫
            (derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S)) ≫
            (L[h].map (derivedPullbackStructureSheafIso p).hom ≫
              (derivedPullbackStructureSheafIso h).hom)) = 𝟙 _ := by
      generalize hA : (L[h].map (derivedPullbackStructureSheafIso p).hom ≫
          (derivedPullbackStructureSheafIso h).hom) = aA
      rw [← hss] at hA
      calc (((derivedPullbackStructureSheafIso p').inv ≫
              L[p'].map ((derivedPullbackStructureSheafIso g).inv)) ≫
              (derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S)) ≫ aA
          = (derivedPullbackStructureSheafIso p').inv ≫
              (L[p'].map ((derivedPullbackStructureSheafIso g).inv) ≫
                ((derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S) ≫ aA)) := by
            rw [Category.assoc ((derivedPullbackStructureSheafIso p').inv ≫
              L[p'].map ((derivedPullbackStructureSheafIso g).inv))
              ((derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S)) aA,
              Category.assoc ((derivedPullbackStructureSheafIso p').inv)
                (L[p'].map ((derivedPullbackStructureSheafIso g).inv))
                (((derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S)) ≫ aA)]
        _ = (derivedPullbackStructureSheafIso p').inv ≫
              (L[p'].map ((derivedPullbackStructureSheafIso g).inv) ≫
                ((derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S) ≫
                  ((derivedPullbackSquareIso p p' g h w).inv.app (derivedStructureSheaf S) ≫
                    (L[p'].map (derivedPullbackStructureSheafIso g).hom ≫
                      (derivedPullbackStructureSheafIso p').hom)))) := by rw [hA]
        _ = (derivedPullbackStructureSheafIso p').inv ≫
              (L[p'].map ((derivedPullbackStructureSheafIso g).inv) ≫
                (L[p'].map (derivedPullbackStructureSheafIso g).hom ≫
                  (derivedPullbackStructureSheafIso p').hom)) := by
            rw [← Category.assoc
              ((derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S))
              ((derivedPullbackSquareIso p p' g h w).inv.app (derivedStructureSheaf S))
              (L[p'].map (derivedPullbackStructureSheafIso g).hom ≫
                (derivedPullbackStructureSheafIso p').hom),
              hsq, Category.id_comp]
        _ = (derivedPullbackStructureSheafIso p').inv ≫
              ((L[p'].map ((derivedPullbackStructureSheafIso g).inv) ≫
                L[p'].map (derivedPullbackStructureSheafIso g).hom) ≫
                (derivedPullbackStructureSheafIso p').hom) := by
            rw [← Category.assoc
              (L[p'].map ((derivedPullbackStructureSheafIso g).inv))
              (L[p'].map (derivedPullbackStructureSheafIso g).hom)
              (derivedPullbackStructureSheafIso p').hom]
        _ = (derivedPullbackStructureSheafIso p').inv ≫
              (L[p'].map ((derivedPullbackStructureSheafIso g).inv ≫
                (derivedPullbackStructureSheafIso g).hom) ≫
                (derivedPullbackStructureSheafIso p').hom) := by
            rw [← Functor.map_comp]
        _ = (derivedPullbackStructureSheafIso p').inv ≫
              (derivedPullbackStructureSheafIso p').hom := by
            rw [Iso.inv_hom_id (derivedPullbackStructureSheafIso g),
              CategoryTheory.Functor.map_id, Category.id_comp]
        _ = 𝟙 _ := Iso.inv_hom_id _
    have e2 : (L[h].map (derivedPullbackStructureSheafIso p).hom ≫
          (derivedPullbackStructureSheafIso h).hom) ≫
          ((derivedPullbackStructureSheafIso h).inv ≫
            L[h].map (derivedPullbackStructureSheafIso p).inv) = 𝟙 _ := by
      calc (L[h].map (derivedPullbackStructureSheafIso p).hom ≫
            (derivedPullbackStructureSheafIso h).hom) ≫
            ((derivedPullbackStructureSheafIso h).inv ≫
              L[h].map (derivedPullbackStructureSheafIso p).inv)
          = L[h].map (derivedPullbackStructureSheafIso p).hom ≫
              (((derivedPullbackStructureSheafIso h).hom ≫
                (derivedPullbackStructureSheafIso h).inv) ≫
                L[h].map (derivedPullbackStructureSheafIso p).inv) := by
            rw [Category.assoc (L[h].map (derivedPullbackStructureSheafIso p).hom)
              (derivedPullbackStructureSheafIso h).hom
              ((derivedPullbackStructureSheafIso h).inv ≫
                L[h].map (derivedPullbackStructureSheafIso p).inv)]
            rw [← Category.assoc (derivedPullbackStructureSheafIso h).hom
              (derivedPullbackStructureSheafIso h).inv
              (L[h].map (derivedPullbackStructureSheafIso p).inv)]
        _ = L[h].map (derivedPullbackStructureSheafIso p).hom ≫
              L[h].map (derivedPullbackStructureSheafIso p).inv := by
            rw [Iso.hom_inv_id, Category.id_comp]
        _ = L[h].map ((derivedPullbackStructureSheafIso p).hom ≫
              (derivedPullbackStructureSheafIso p).inv) := by
            rw [← Functor.map_comp]
        _ = 𝟙 _ := by
            rw [Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    generalize hX : ((derivedPullbackStructureSheafIso p').inv ≫
        L[p'].map ((derivedPullbackStructureSheafIso g).inv)) ≫
          (derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S) = Xq
    rw [hX] at key
    calc Xq = Xq ≫ ((L[h].map (derivedPullbackStructureSheafIso p).hom ≫
              (derivedPullbackStructureSheafIso h).hom) ≫
                ((derivedPullbackStructureSheafIso h).inv ≫
                  L[h].map (derivedPullbackStructureSheafIso p).inv)) := by
          rw [e2]
          exact (Category.comp_id _).symm
      _ = (Xq ≫ (L[h].map (derivedPullbackStructureSheafIso p).hom ≫
              (derivedPullbackStructureSheafIso h).hom)) ≫
            ((derivedPullbackStructureSheafIso h).inv ≫
              L[h].map (derivedPullbackStructureSheafIso p).inv) := by
          rw [← Category.assoc Xq
            (L[h].map (derivedPullbackStructureSheafIso p).hom ≫
              (derivedPullbackStructureSheafIso h).hom)
            ((derivedPullbackStructureSheafIso h).inv ≫
              L[h].map (derivedPullbackStructureSheafIso p).inv)]
      _ = (derivedPullbackStructureSheafIso h).inv ≫
            L[h].map ((derivedPullbackStructureSheafIso p).inv) := by
          rw [key, Category.id_comp]
  have hpull (f : L[g].obj (derivedStructureSheaf S) ⟶ R[p'].obj W') :
      ((derivedAdjunction p').homEquiv (derivedStructureSheaf S') W').symm
        ((derivedPullbackStructureSheafIso g).inv ≫ f) =
      L[p'].map ((derivedPullbackStructureSheafIso g).inv) ≫
        ((derivedAdjunction p').homEquiv (L[g].obj (derivedStructureSheaf S)) W').symm f := by
    show L[p'].map ((derivedPullbackStructureSheafIso g).inv ≫ f) ≫
        (derivedAdjunction p').counit.app W' =
      L[p'].map ((derivedPullbackStructureSheafIso g).inv) ≫
        (L[p'].map f ≫ (derivedAdjunction p').counit.app W')
    rw [Functor.map_comp, Category.assoc]
  calc (derivedPullbackStructureSheafIso p').inv ≫
        ((derivedAdjunction p').homEquiv (derivedStructureSheaf S') W').symm
          ((derivedPullbackStructureSheafIso g).inv ≫ L[g].map ξ ≫
            (derivedPushforwardBaseChange p p' g h w).app W ≫ R[p'].map Θ)
      = (derivedPullbackStructureSheafIso p').inv ≫
          L[p'].map ((derivedPullbackStructureSheafIso g).inv) ≫
            ((derivedAdjunction p').homEquiv (L[g].obj (derivedStructureSheaf S)) W').symm
              (L[g].map ξ ≫
                (derivedPushforwardBaseChange p p' g h w).app W ≫ R[p'].map Θ) := by
        rw [hmate, hpull]
    _ = (derivedPullbackStructureSheafIso p').inv ≫
          L[p'].map ((derivedPullbackStructureSheafIso g).inv) ≫
            ((derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S) ≫
              L[h].map (((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ) ≫
                Θ) := by
        rw [hmate, hm]
    _ = (((derivedPullbackStructureSheafIso p').inv ≫
          L[p'].map ((derivedPullbackStructureSheafIso g).inv)) ≫
            (derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S)) ≫
          (L[h].map (((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ) ≫
            Θ) := by
        rw [← Category.assoc ((derivedPullbackStructureSheafIso p').inv)
          (L[p'].map ((derivedPullbackStructureSheafIso g).inv))
          ((derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S) ≫
            (L[h].map (((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ) ≫
              Θ))]
        rw [← Category.assoc ((derivedPullbackStructureSheafIso p').inv ≫
          L[p'].map ((derivedPullbackStructureSheafIso g).inv))
          ((derivedPullbackSquareIso p p' g h w).hom.app (derivedStructureSheaf S))
          (L[h].map (((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ) ≫
            Θ)]
    _ = ((derivedPullbackStructureSheafIso h).inv ≫
          L[h].map ((derivedPullbackStructureSheafIso p).inv)) ≫
          (L[h].map (((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ) ≫
            Θ) := by
        rw [EqStar]
    _ = (derivedPullbackStructureSheafIso h).inv ≫
          (L[h].map ((derivedPullbackStructureSheafIso p).inv) ≫
            L[h].map (((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ) ≫
              Θ) := by
        rw [Category.assoc]
    _ = (derivedPullbackStructureSheafIso h).inv ≫
          ((L[h].map ((derivedPullbackStructureSheafIso p).inv) ≫
            L[h].map (((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ)) ≫
            Θ) := by
        rw [← Category.assoc (L[h].map ((derivedPullbackStructureSheafIso p).inv))
          (L[h].map (((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ)) Θ]
    _ = (derivedPullbackStructureSheafIso h).inv ≫
          L[h].map ((derivedPullbackStructureSheafIso p).inv ≫
            ((derivedAdjunction p).homEquiv (derivedStructureSheaf S) W).symm ξ) ≫ Θ := by
        rw [← Functor.map_comp]

end HodgeAtoms

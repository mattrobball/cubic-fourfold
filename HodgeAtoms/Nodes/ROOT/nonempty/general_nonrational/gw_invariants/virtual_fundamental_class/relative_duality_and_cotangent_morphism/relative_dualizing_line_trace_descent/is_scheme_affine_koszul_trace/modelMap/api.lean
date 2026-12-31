module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.exactSingle
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Pushforward

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The map of sheaves attached to a map between one-term complexes that is given by maps of
complexes of modules. -/
theorem isSchemeAffineKoszulModelMap_comp (A : Type u) [CommRing A] {c : ℕ} (r : Fin c → A)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
          (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj
          (ModuleCat.of A A)) {K : CochainComplex (ModuleCat.{u} A) ℤ}
    (x : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-1)).obj (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (q : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj (ModuleCat.of A A))
    (h : DerivedCategory.Q.map x ≫ σ = DerivedCategory.Q.map q)
    [(tilde.functor (CommRingCat.of A)).Additive] :
    DerivedCategory.Q.map (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map x ≫ (HomologicalComplex.singleMapHomologicalComplex
          (tilde.functor (CommRingCat.of A)) (ComplexShape.up ℤ) (-1)).hom.app _) ≫
      isSchemeAffineKoszulModelMap A r σ =
    DerivedCategory.Q.map (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map q ≫ (HomologicalComplex.singleMapHomologicalComplex
          (tilde.functor (CommRingCat.of A)) (ComplexShape.up ℤ) (-1 - c)).hom.app _) := by
  have : Limits.PreservesFiniteLimits (tilde.functor (CommRingCat.of A)) := preservesFiniteLimits_tildeFunctor
  have : (tilde.functor (CommRingCat.of A)).IsLeftAdjoint := (tilde.adjunction (R := CommRingCat.of A)).isLeftAdjoint
  have : Limits.PreservesFiniteColimits (tilde.functor (CommRingCat.of A)) := inferInstance
  exact mapDerivedCategory_single_comp (tilde.functor (CommRingCat.of A)) x q σ h

/-- The sheaf version of a map to a one-term complex that is an isomorphism in the derived category is
again an isomorphism there. -/
theorem isIso_Q_map_tilde_single {A : CommRingCat.{u}} {K : CochainComplex (ModuleCat.{u} A) ℤ} {n : ℤ}
    {B : ModuleCat.{u} A} (x : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) n).obj B)
    [IsIso (DerivedCategory.Q.map x)] [(tilde.functor A).Additive] :
    IsIso (DerivedCategory.Q.map (((tilde.functor A).mapHomologicalComplex
        (ComplexShape.up ℤ)).map x ≫ (HomologicalComplex.singleMapHomologicalComplex
          (tilde.functor A) (ComplexShape.up ℤ) n).hom.app B)) := by
  have : Limits.PreservesFiniteLimits (tilde.functor A) := preservesFiniteLimits_tildeFunctor
  have : (tilde.functor A).IsLeftAdjoint := (tilde.adjunction (R := A)).isLeftAdjoint
  have : Limits.PreservesFiniteColimits (tilde.functor A) := inferInstance
  exact isIso_Q_map_mapped_single (tilde.functor A) x

end HodgeAtoms

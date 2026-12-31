module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleQ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.transposeSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.shiftSingle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n

/-- Over a map of affine schemes, a map of complexes of modules over the ring map gives a map of the
associated complexes of sheaves that is compatible with all maps to one-term complexes. -/
theorem exists_tildePullback_chain {R T : CommRingCat.{u}} (φ : R ⟶ T) [(tilde.functor R).Additive]
    [(tilde.functor T).Additive] {K : CochainComplex (ModuleCat.{u} R) ℤ}
    {K' : CochainComplex (ModuleCat.{u} T) ℤ}
    (ψ : K ⟶ ((ModuleCat.restrictScalars φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj K') :
    ∃ κ : ((pullback (Spec.map φ)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
        ((tilde.functor T).mapHomologicalComplex (ComplexShape.up ℤ)).obj K',
      ∀ (n : ℤ) (M : ModuleCat.{u} R) (N : ModuleCat.{u} T)
        (x : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} R) n).obj M)
        (x' : K' ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} T) n).obj N)
        (b : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
        (e : (pullback (Spec.map φ)).obj ((tilde.functor R).obj M) ≅ (tilde.functor T).obj N),
        ψ ≫ ((ModuleCat.restrictScalars φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
            (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars φ.hom)
              (ComplexShape.up ℤ) n).hom.app N =
          x ≫ (CochainComplex.singleFunctor (ModuleCat.{u} R) n).map b →
        (∀ m : M, (moduleSpecΓFunctor.map e.hom).hom ((moduleSpecΓFunctor.map
          ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app _)).hom
            ((tilde.toTildeΓNatIso.hom.app M).hom m)) =
              (tilde.toTildeΓNatIso.hom.app N).hom (b.hom m)) →
        L[Spec.map φ].map (DerivedCategory.Q.map
            (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map x ≫
              (HomologicalComplex.singleMapHomologicalComplex (tilde.functor R)
                (ComplexShape.up ℤ) n).hom.app M)) ≫ isSchemeAffinePullSingle (Spec.map φ) n e =
          α[Spec.map φ].app _ ≫ DerivedCategory.Q.map κ ≫ DerivedCategory.Q.map
            (((tilde.functor T).mapHomologicalComplex (ComplexShape.up ℤ)).map x' ≫
              (HomologicalComplex.singleMapHomologicalComplex (tilde.functor T)
                (ComplexShape.up ℤ) n).hom.app N) := by
  let ρ : ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R ⋙ pullback (Spec.map φ) ⟶
      tilde.functor T :=
    { app := fun N => (pullback (Spec.map φ)).map
        (TauCeti.AlgebraicGeometry.tildeRestrictScalarsIsoPushforward φ N).hom ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).counit.app (tilde N)
      naturality := fun N N' g => restrictScalarsTranspose_natural φ g }
  let κ := ((pullback (Spec.map φ)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) ≫
    (NatTrans.mapHomologicalComplex ρ (ComplexShape.up ℤ)).app K'
  have hκ (i : ℤ) : κ.f i = (pullback (Spec.map φ)).map ((tilde.functor R).map (ψ.f i)) ≫
      ρ.app (K'.X i) := rfl
  refine ⟨κ, ?_⟩
  intro n M N x x' b e h he
  have s := mapped_single_square (tilde.functor R) (tilde.functor T) (pullback (Spec.map φ))
    (ModuleCat.restrictScalars φ.hom) ρ x x' ψ b h κ hκ e.hom
    (pullback_tilde_map_eq φ b e.hom he)
  refine (isSchemeAffinePullSingle_Q_map _ _ e _).trans (congrArg (_ ≫ ·) ?_)
  exact (congrArg DerivedCategory.Q.map s).trans (Functor.map_comp _ _ _)

end HodgeAtoms

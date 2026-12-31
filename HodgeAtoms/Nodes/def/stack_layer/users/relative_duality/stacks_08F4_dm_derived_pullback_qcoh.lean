module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_affine_cover_with_lifts
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_affine_chart_presentation

public section
namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

/-- Let `g : Y ⟶ X` be any morphism of Deligne-Mumford stacks, and let `K` be an object of
`D(O_X)` on the small étale ringed topos of `X` such that `H^i(K)` is quasi-coherent for
every integer `i`. Then `H^i(Lg^* K)` is quasi-coherent on the small étale ringed topos of
`Y` for every integer `i`. -/
@[blueprint "stacks_08F4_dm_derived_pullback_qcoh"]
theorem stacksTag08F4DerivedPullbackQcoh
    {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (hK : ∀ i : ℤ,
      SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          (c := ComplexShape.up ℤ) i).obj K)) :
    ∀ i : ℤ,
      SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
          (c := ComplexShape.up ℤ) i).obj
          ((Sheaf.ringedToposTotalLeftPullback
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing Y.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hY)).obj K)) := by
  intro i
  obtain ⟨I, U, J, V, hUcov, hVcov, hUaff, hV⟩ :=
    stacks08F4AffineCoverWithLifts g hX hY
  refine SheafOfModules.QuasicoherentData.isQuasicoherent
    (C := AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (J := etaleTopology Y.toSchPseudofunctor)
    (R := TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor))
    { I := J
      X := V
      coversTop := hVcov
      presentation := fun j =>
        let i₀ := (hV j).2.choose
        let hsec := (hV j).2.choose_spec
        (stacks08F4AffineChartPresentation g hX hY (U i₀) (hUaff i₀)
          (V j) (hV j).1 hsec.some K hK i).some }

end HodgeAtoms.Stack

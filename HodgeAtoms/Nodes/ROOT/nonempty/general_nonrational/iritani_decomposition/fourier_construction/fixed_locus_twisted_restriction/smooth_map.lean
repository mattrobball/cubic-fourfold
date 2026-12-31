module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.paste_second
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_unit
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ringed_source.api

public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "R" a:arg => SimplicialSpaceEtaleSite.structureSheaf a

/-- The comparison on the smooth coefficient for two presentations with a
common base chart. Its value is the mate of the site pullback comparison. -/
noncomputable abbrev bigJFixed_smooth_map
    {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (τ : StackInGroupoids.Hom Y X)
    {I J A A' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (ε : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) (R I))
    (ε' : RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor) (R J))
    (p : RingedToposMorphism (R I) (R J))
    (e : RingedToposMorphism.Iso (ε.comp p) ((inducedEtaleRingedToposMorphism τ hX hY).comp ε'))
    (F : RingedToposMorphism (R A) (R I)) (F' : RingedToposMorphism (R A') (R J))
    (q : A' ⟶ A) (d : RingedToposMorphism.Iso (F.comp p) ((Ringed q).comp F'))
    (ha : A' = A) (hq : HEq q (𝟙 A))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A))))
    (L' : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A'))))
    (hl : HEq L' L) :
    (dmStackDerivedPullback τ hX hY).obj
      ((unboundedTotalDirectImage ε).obj ((ringedToposTotalLeftPullback _ _ F).obj L)) ⟶
      (unboundedTotalDirectImage ε').obj ((ringedToposTotalLeftPullback _ _ F').obj L') := by
  subst A'
  have hq' := eq_of_heq hq
  have hl' := eq_of_heq hl
  subst q L'
  let iq := (bigJFixed_site_unit A).choose
  let σ := ringedToposIsoSymm (d.trans ((ringedToposCompWhiskerFirstIso iq F').trans
    (RingedToposMorphism.leftUnitor F')))
  let γ := (ringedToposPastedPullbackComp F p F' σ).hom.app L
  let θ := ringedToposDerivedPullbackSquareIso ε ε' (inducedEtaleRingedToposMorphism τ hX hY) p e
  let K := (ringedToposTotalLeftPullback _ _ F).obj L
  exact (derivedPullbackDirectImageAdjunction _ _ ε').derivedAdj.homEquiv _ _
    (θ.hom.app _ ≫ (ringedToposTotalLeftPullback _ _ p).map
      ((derivedPullbackDirectImageAdjunction _ _ ε).derivedAdj.counit.app K) ≫ γ)

end HodgeAtoms.Stack

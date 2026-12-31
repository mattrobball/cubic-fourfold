module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq

public section

set_option autoImplicit false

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

/-- **The smooth coefficient comparison under a 2-isomorphism of the source map.** Replace
the map `τ` of Deligne–Mumford stacks by an isomorphic map `τ'`, and the isomorphism `e` of
the augmentation square by `e` followed by the whiskering `c` of the induced isomorphism of
ringed topos maps. Then the comparison for `τ'` is the comparison for `τ` preceded by the
inverse of the derived pullback comparison of the 2-isomorphism. -/
theorem bigJFixed_smooth_map_two_cell
    {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {τ τ' : StackInGroupoids.Hom Y X}
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := X.toSchPseudofunctor)) τ τ')
    {I J A A' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (ε : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) (R I))
    (ε' : RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor) (R J))
    (p : RingedToposMorphism (R I) (R J))
    (e : RingedToposMorphism.Iso (ε.comp p) ((inducedEtaleRingedToposMorphism τ hX hY).comp ε'))
    (c : RingedToposMorphism.Iso ((inducedEtaleRingedToposMorphism τ hX hY).comp ε')
      ((inducedEtaleRingedToposMorphism τ' hX hY).comp ε'))
    (hc : c.toGeometricIso.alpha = Functor.isoWhiskerRight
      (etaleRingedToposTwoCellIso hX hY α).toGeometricIso.alpha ε'.geometric.L)
    (F : RingedToposMorphism (R A) (R I)) (F' : RingedToposMorphism (R A') (R J))
    (q : A' ⟶ A) (d : RingedToposMorphism.Iso (F.comp p) ((Ringed q).comp F'))
    (ha : A' = A) (hq : HEq q (𝟙 A))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A))))
    (L' : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A'))))
    (hl : HEq L' L) :
    bigJFixed_smooth_map hX hY τ' ε ε' p (e.trans c) F F' q d ha hq L L' hl =
      (dmEtaleDerivedTwoMorphism hX hY α).inv.app
          ((unboundedTotalDirectImage ε).obj ((ringedToposTotalLeftPullback _ _ F).obj L)) ≫
        bigJFixed_smooth_map hX hY τ ε ε' p e F F' q d ha hq L L' hl := by
  subst ha
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hl
  have hη₁ := ringedToposTotalLeftPullback_coherence.{1}.2.1
    (inducedEtaleRingedToposMorphism τ hX hY)
  have hη₂ := ringedToposTotalLeftPullback_coherence.{1}.2.1
    (inducedEtaleRingedToposMorphism τ' hX hY)
  let _ := hη₁.choose
  let _ := hη₁.choose_spec
  let _ := hη₂.choose
  let _ := hη₂.choose_spec
  have key : ∀ (τ₀ : StackInGroupoids.Hom Y X)
      (e₀ : RingedToposMorphism.Iso (ε.comp p)
        ((inducedEtaleRingedToposMorphism τ₀ hX hY).comp ε')),
      bigJFixed_smooth_map hX hY τ₀ ε ε' p e₀ F F' (𝟙 A') d rfl HEq.rfl L' L' HEq.rfl =
        (derivedPullbackDirectImageAdjunction _ _ ε').derivedAdj.homEquiv _ _
          ((ringedToposDerivedPullbackSquareIso ε ε'
              (inducedEtaleRingedToposMorphism τ₀ hX hY) p e₀).hom.app _ ≫
            (ringedToposTotalLeftPullback _ _ p).map
              ((derivedPullbackDirectImageAdjunction _ _ ε).derivedAdj.counit.app
                ((ringedToposTotalLeftPullback _ _ F).obj L')) ≫
            (ringedToposPastedPullbackComp F p F' (ringedToposIsoSymm (d.trans
              ((ringedToposCompWhiskerFirstIso (bigJFixed_site_unit A').choose F').trans
                (RingedToposMorphism.leftUnitor F'))))).hom.app L') := fun _ _ => rfl
  refine (key τ' (e.trans c)).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hY α).inv.app _ ≫ z)
    (key τ e).symm)
  rw [dmEtaleDerivedTwoMorphism_eq]
  refine Eq.trans (congrArg _ ?_) (Adjunction.homEquiv_naturality_left
    (adj := (derivedPullbackDirectImageAdjunction _ _ ε').derivedAdj)
    (f := (totalPullbackTwoMorphismComparison.{1} (etaleRingedToposTwoCellIso hX hY α)).inv.app _)
    (g := _))
  exact (congrArg (· ≫ _) (bigJFixed_square_two_cell ε ε' _ _ p e
    (etaleRingedToposTwoCellIso hX hY α) c hc _)).trans (Category.assoc _ _ _)

/-- **The same, for data given up to equality.** The comparison for `τ'` with a second
source map `p₂`, augmentation isomorphism `e₂`, base map `q₂` and square `d₂` which are equal
to those for `τ` (the augmentation isomorphism after the whiskering `c`) is the comparison
for `τ` preceded by the inverse of the derived pullback comparison of the 2-isomorphism. -/
theorem bigJFixed_smooth_map_two_cell_heq
    {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {τ τ' : StackInGroupoids.Hom Y X}
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := X.toSchPseudofunctor)) τ τ')
    {I J A A' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (ε : RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor) (R I))
    (ε' : RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor) (R J))
    (p₁ p₂ : RingedToposMorphism (R I) (R J)) (hp : p₁ = p₂)
    (e₁ : RingedToposMorphism.Iso (ε.comp p₁)
      ((inducedEtaleRingedToposMorphism τ hX hY).comp ε'))
    (e₂ : RingedToposMorphism.Iso (ε.comp p₂)
      ((inducedEtaleRingedToposMorphism τ' hX hY).comp ε'))
    (c : RingedToposMorphism.Iso ((inducedEtaleRingedToposMorphism τ hX hY).comp ε')
      ((inducedEtaleRingedToposMorphism τ' hX hY).comp ε'))
    (hc : c.toGeometricIso.alpha = Functor.isoWhiskerRight
      (etaleRingedToposTwoCellIso hX hY α).toGeometricIso.alpha ε'.geometric.L)
    (he : HEq e₂ (e₁.trans c))
    (F : RingedToposMorphism (R A) (R I)) (F' : RingedToposMorphism (R A') (R J))
    (q₁ q₂ : A' ⟶ A) (hq : q₁ = q₂)
    (d₁ : RingedToposMorphism.Iso (F.comp p₁) ((Ringed q₁).comp F'))
    (d₂ : RingedToposMorphism.Iso (F.comp p₂) ((Ringed q₂).comp F')) (hd : HEq d₂ d₁)
    (ha : A' = A) (hq₁ : HEq q₁ (𝟙 A)) (hq₂ : HEq q₂ (𝟙 A))
    (L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A))))
    (L' : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (R A'))))
    (hl : HEq L' L) :
    bigJFixed_smooth_map hX hY τ' ε ε' p₂ e₂ F F' q₂ d₂ ha hq₂ L L' hl =
      (dmEtaleDerivedTwoMorphism hX hY α).inv.app
          ((unboundedTotalDirectImage ε).obj ((ringedToposTotalLeftPullback _ _ F).obj L)) ≫
        bigJFixed_smooth_map hX hY τ ε ε' p₁ e₁ F F' q₁ d₁ ha hq₁ L L' hl := by
  subst hp
  subst hq
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hd
  exact bigJFixed_smooth_map_two_cell hX hY α ε ε' p₁ e₁ c hc F F' q₁ _ ha hq₁ L L' hl

end HodgeAtoms.Stack

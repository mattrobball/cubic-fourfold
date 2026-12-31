module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dm_triangle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

/-- On a correspondence over the prestable stack the differential from the
second leg, restricted to the base term, factors through the first leg. -/
theorem bigJFixed_graph_factor
    {X B W : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hW : IsDeligneMumford W)
    {g : St X ⟶ St B} {h : St B ⟶ St (schemeStack S)}
    {G : RelativeDmCotangentPresentation g} {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (p q : St W ⟶ St X) (c : p ≫ g ≅ q ≫ g)
    (e : p ≫ (g ≫ h) ≅ (p ≫ (g ≫ h)) ≫ 𝟙 _)
    (d : q ≫ (g ≫ h) ≅ (p ≫ (g ≫ h)) ≫ 𝟙 _) :
    let P := dmStackDerivedPullback p hX hW
    let Q := dmStackDerivedPullback q hX hW
    ∃ (L : RelativeDmCotangentPresentation (p.vcomp (g.vcomp h)))
      (a : Q.obj U.pullback ⟶ P.obj (J.cotangentObject hX hS)),
      Q.map U.first ≫ (RelativeDmCotangentDescent hX hW hS hS _ _ q (𝟙 _) d J L).val =
      a ≫ (RelativeDmCotangentDescent hX hW hS hS _ _ p (𝟙 _) e J L).val := by
  intro P Q
  have := dmStackDerivedPullback_additive q hX hW
  obtain ⟨V,v,hv,hs⟩ := hX.exists_etale_atlas
  let A : SmoothAtlas (St X) := ⟨V,v,isRepresentableWith_smooth_of_etale hv,hs⟩
  obtain ⟨K,L,T,r,tri⟩ := bigJFixed_dm_triangle hW hX hS p (g.vcomp h) A hv e
  have ii : (dmCotangentIdentitySquareIso hW hS _ L L).inv = 𝟙 _ := by
    rw [← Category.comp_id (Iso.inv _), Iso.inv_comp_eq, dmCotangentIdentitySquareIso_self, Category.comp_id]
  rw [ii, Category.id_comp] at tri
  have sq := relativeDmCotangentChangeBaseMap_baseChange_square hX hW hB hX.isAlgebraicStack
    hS hS _ _ g p h (g.vcomp h) _ _ q g (𝟙 _) (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)).symm
    c.symm d J L G _ U.chartComparison T.chartComparison
  have low : Triangle.mk U.first
      (relativeDmCotangentChangeBaseMap h _ U.chartComparison hX hB hS)
      U.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have hl := U.distinguished
    rw [U.middle_eq,U.boundary_eq] at hl
    exact hl
  have hz : U.first ≫ relativeDmCotangentChangeBaseMap h _ U.chartComparison hX hB hS = 0 :=
    comp_distTriang_mor_zero₁₂ _ low
  let D := (RelativeDmCotangentDescent hX hW hS hS _ _ q (𝟙 _) d J L).val
  obtain ⟨a,ha⟩ := Triangle.coyoneda_exact₂ _ tri (Q.map U.first ≫ D) (by
    change (Q.map U.first ≫ D) ≫ relativeDmCotangentChangeBaseMap _ _ T.chartComparison _ _ _ = 0
    unfold D Q
    rw [Category.assoc, ← sq, ← Category.assoc, ← Functor.map_comp,
      hz, Functor.map_zero, zero_comp])
  let i := P.mapIso (dmCotangentIdentitySquareIso hX hS _ K J)
  refine ⟨L, a ≫ i.hom, ?_⟩
  rw [Category.assoc]
  refine ha.trans (congrArg (a ≫ ·) ?_)
  exact (dmStackDerivedPullback_map_identitySquareIso_comp hX hW hS hS _ _ p (𝟙 _) e K J L).symm

end HodgeAtoms

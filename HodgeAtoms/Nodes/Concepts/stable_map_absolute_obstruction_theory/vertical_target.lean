module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_presentation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre

public section

namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

set_option backward.isDefEq.respectTransparency false in
/-- Identify the smooth transitivity term on identity scheme atlases with the
derived pullback of the small étale cotangent complex. -/
theorem verticalBasePullbackIso
    {X : StackInGroupoids.{0}} {B S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hB : IsDeligneMumford (schemeStack B))
    (hS : IsDeligneMumford (schemeStack S))
    (g : StackInGroupoids.Hom X (schemeStack B))
    (h : StackInGroupoids.Hom (schemeStack B) (schemeStack S))
    (P : RelativeDmCotangentPresentation g)
    (A : RelativeDmCotangentPresentation (g.vcomp h))
    (hb : P.base = schemeStackSmoothAtlas B) (hs : A.base = schemeStackSmoothAtlas S)
    (t : StackCotangentTransitivityForComposite g h hX hB.isAlgebraicStack
      hS.isAlgebraicStack P A)
    (proj : IsIso (smoothPullbackToCotangentPullback hX hB.isAlgebraicStack
      hS.isAlgebraicStack P A t.chartComparison t.atlasLift)) :
    Nonempty ((dmStackDerivedPullback g hB hX).obj (dmEtaleCotangentComplex h hB hS) ≅
      t.pullback) := by
  let K : RelativeDmCotangentPresentation h :=
    ⟨A.base, P.base, t.chartComparison.baseMap, t.chartComparison.baseComm,
      bigJFixed_target_presentation h A.base P.base hs hb _ _⟩
  let cell := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g).symm
  have pts := relativeCechSquareMaps_hasPoints hB.isAlgebraicStack hX.isAlgebraicStack
    (𝟙 (schemeStack B).toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable (schemeStack B)) (stackIdentity_isRepresentable X)
    g g cell P.base P.source P.chartMap P.chartComm
  obtain ⟨δ, _⟩ := relativeCechSquareAugmentationComparison_exists hB hX
    hB.isAlgebraicStack hX.isAlgebraicStack (𝟙 (schemeStack B).toSchPseudofunctor)
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable (schemeStack B))
      (stackIdentity_isRepresentable X) g g cell P.base P.source P.chartMap P.chartComm pts
  obtain ⟨z, _⟩ := smoothRelativeCotangentPullbackIso hX hB hS.isAlgebraicStack P K
    (presentationCechMap hX hB.isAlgebraicStack P) δ
  let m := asIso (smoothPullbackToCotangentPullback hX hB.isAlgebraicStack
        hS.isAlgebraicStack P A t.chartComparison t.atlasLift)
  let l := (dmStackDerivedPullback g hB hX).mapIso (dmCotangentPresentationIso hB hS h K) ≪≫ z
  refine ⟨l ≪≫ ?_ ≪≫ m.symm ≪≫ eqToIso t.pullback_eq.symm⟩
  apply eqToIso
  dsimp only [cechDerivedPullbackToDm, Functor.comp_obj, ringedToposCotangentComplex,
    K, presentationCechMap, smoothAtlasCechMap]

set_option backward.isDefEq.respectTransparency false in
/-- For a target above a scheme base, transitivity gives a triangle whose
second arrow is precisely the descended identity-square comparison, for
any chosen absolute presentation and any model of the base cotangent. -/
theorem verticalTargetCotangentTriangle
    {X : StackInGroupoids.{0}} {B S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hB : IsDeligneMumford (schemeStack B))
    (hS : IsDeligneMumford (schemeStack S))
    (g : StackInGroupoids.Hom X (schemeStack B))
    (h : StackInGroupoids.Hom (schemeStack B) (schemeStack S))
    (P : RelativeDmCotangentPresentation g)
    (A H : RelativeDmCotangentPresentation (g.vcomp h))
    (hb : P.base = schemeStackSmoothAtlas B) (hs : A.base = schemeStackSmoothAtlas S)
    (t : StackCotangentTransitivityForComposite g h hX hB.isAlgebraicStack
      hS.isAlgebraicStack P A)
    (proj : IsIso (smoothPullbackToCotangentPullback hX hB.isAlgebraicStack
      hS.isAlgebraicStack P A t.chartComparison t.atlasLift))
    {L : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (schemeStack B).toSchPseudofunctor)))}
    (k : L ≅ dmEtaleCotangentComplex h hB hS) :
    let q := (dmDerivedPullbackIdentityIso X hX).inv.app
        (H.cotangentObject hX hS.isAlgebraicStack) ≫
      (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hB.isAlgebraicStack
        (g.vcomp h) g (𝟙 _) h (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h))
        H P).val
    ∃ (a : (dmStackDerivedPullback g hB hX).obj L ⟶ H.cotangentObject hX hS.isAlgebraicStack)
      (w : P.cotangentObject hX hB.isAlgebraicStack ⟶
        ((dmStackDerivedPullback g hB hX).obj L)⟦(1 : ℤ)⟧),
      Triangle.mk a q w ∈ distTriang _ := by
  intro q
  obtain ⟨i₀⟩ := verticalBasePullbackIso hX hB hS g h P A hb hs t proj
  let i := (dmStackDerivedPullback g hB hX).mapIso k ≪≫ i₀
  let j := dmCotangentIdentitySquareIso hX hS.isAlgebraicStack (g.vcomp h) H A
  let u := relativeDmCotangentChangeBaseMap h _ t.chartComparison hX
    hB.isAlgebraicStack hS.isAlgebraicStack
  have tr : Triangle.mk t.first u t.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have ht := t.distinguished
    rw [t.middle_eq, t.boundary_eq] at ht
    exact ht
  have eq : j.hom ≫ u = q := by
    have ch := dmStackDerivedPullback_map_identitySquareIso_comp hX hX
      hS.isAlgebraicStack hB.isAlgebraicStack (g.vcomp h) g (𝟙 _) h
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)) H A P
    have nat := (dmDerivedPullbackIdentityIso X hX).inv.naturality j.hom
    dsimp only [Functor.id_map] at nat
    dsimp only [u, q]
    rw [relativeDmCotangentChangeBaseMap_eq_descent, ← Category.assoc, nat,
      Category.assoc]
    exact congrArg ((dmDerivedPullbackIdentityIso X hX).inv.app
      (H.cotangentObject hX hS.isAlgebraicStack) ≫ ·) ch
  refine ⟨i.hom ≫ t.first ≫ j.inv, t.transitivity ≫ i.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ tr _ (Triangle.isoMk _ _ i j (Iso.refl _) ?_ ?_ ?_)⟩
  · simp
  · simpa using eq.symm
  · simp

end HodgeAtoms.Stack

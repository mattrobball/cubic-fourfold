module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- The first map of the source triangle on the corrected atlas, in
the coordinates used to compare the two boundaries. -/
theorem bigJFixed_site_first
    {X B S : StackInGroupoids.{0}} {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {G : RelativeDmCotangentPresentation g} {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J) :
    let P := U.chartComparison
    let t := smoothAtlasCechMap h hB hS J.base G.base P.baseMap P.baseComm
    let d := presentationCechMap hX hB G
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX

    let D := ringedToposTotalLeftPullback _ _ (Ringed d)
    let R := unboundedTotalDirectImage ε
    let L := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS J.base G.base
      P.baseMap P.baseComm)
    let c := DerivedCategory.Q.map (smoothRelativeCotangentOnCech.toCotangent h hB hS J.base
      G.base P.baseMap P.baseComm)
    let A := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech S hS J.base)
    let i := RingedToposMorphism.inverseImageCompositionComparison (Ringed t).geometric (Ringed d).geometric
    let κ : D.obj (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} (Ringed t).structureMap)) ⟶
        ringedToposCotangentComplex.{1} ((Ringed t).comp (Ringed d)) :=
      ringedToposCotangentMap (Ringed t).structureMap ((Ringed t).comp (Ringed d)).structureMap
      (Ringed d) (i.inv.app A) (by
        change _ = i.inv.app A ≫ i.hom.app A ≫ _ ≫ _
        simp)
    ∃ k : U.pullback = R.obj (D.obj L),
      U.first ≫ dmCotangentToCechComposite hX hB hS G J P = eqToHom k ≫ R.map (D.map c ≫ κ) := by
  intro P t d ε D R L c A i κ
  refine ⟨U.pullback_eq, ?_⟩
  have hc := U.canonical
  unfold IsCanonicalCotangentTransitivity at hc
  have he := hc.1
  apply (cancel_epi (eqToHom U.pullback_eq.symm)).mp
  rw [← Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, R.map_comp]
  exact he
end HodgeAtoms.Stack

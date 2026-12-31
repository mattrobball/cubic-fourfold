module
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_cover_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_cotangent_section

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "dm" X:arg => schemeStack_isDeligneMumford X

/-- On any smooth chart, the cotangent presentation and its derived pullback
are given by the ordinary differential sheaf and its pullback in degree zero. -/
theorem bigJFixed_smoothChartPullback {Y S : Scheme.{0}} (p : Y ⟶ S) [Smooth p]
    (U : RelativeDmCotangentPresentation (schemeStackMap p)) :
    let M := dmBaseDifferentials (dm Y) (schemeStackMap p)
    let K := U.cotangentObject (dm Y) (dm S).isAlgebraicStack
    Nonempty (K ≅ (DerivedCategory.singleFunctor _ 0).obj M) ∧
    ∀ {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (g : StackInGroupoids.Hom X (schemeStack Y)),
      Nonempty ((dmStackDerivedPullback g (dm Y) hX).obj K ≅
        (DerivedCategory.singleFunctor _ 0).obj ((dmModulePullback g (dm Y) hX).obj M)) := by
  intro M K
  obtain ⟨a₀⟩ := differentials_iso_dmEtaleCotangentComplex p
  let a := a₀ ≪≫ dmCotangentPresentationIso (dm Y) (dm S) _ U
  refine ⟨⟨a.symm⟩, ?_⟩
  intro X hX g
  let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g (dm Y) hX) 0 M
  have : IsIso β := ((smoothEtaleCotangentComparison p (dm Y) (dm S)).2.2 hX g).1
  rw [dmModulePullback_def]
  exact ⟨((asIso β).symm ≪≫ (dmStackDerivedPullback g (dm Y) hX).mapIso a).symm⟩

end HodgeAtoms

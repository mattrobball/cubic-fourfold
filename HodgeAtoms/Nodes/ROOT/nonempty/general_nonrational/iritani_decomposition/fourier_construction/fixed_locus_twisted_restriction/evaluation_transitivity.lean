module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.source.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.etale_source
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_comparison

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
/-- Cotangent transitivity at evaluation, with identity atlas on the
ground scheme and the chosen smooth atlas on the target. -/
theorem bigJFixed_evaluation_transitivity
    {X Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsAlgebraicStack Y)
    (hS : IsAlgebraicStack (schemeStack S))
    (g : StackInGroupoids.Hom X Y) (h : StackInGroupoids.Hom Y (schemeStack S))
    (a : SmoothAtlas Y.toSchPseudofunctor) :
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hX hY a
    ∃ A : RelativeDmCotangentPresentation (g.vcomp h),
      A.base = schemeStackSmoothAtlas S ∧
      Nonempty (StackCotangentTransitivityForComposite g h hX hY hS I A) := by
  intro I
  let H := hX.exists_etale_atlas
  obtain ⟨l, ⟨el⟩⟩ := ofSmoothAtlas_source_factor g hX hY a
  obtain ⟨A, ha, k, ⟨ek⟩⟩ := exists_etaleSourcePresentation (g.vcomp h)
    H.choose_spec.choose H.choose_spec.choose_spec.1 H.choose_spec.choose_spec.2
  have e : ofPresheafHom (yoneda.map (l ≫ k)) ≫ A.source.map ≅ I.source.map := by
    rw [Functor.map_comp]
    let d : ofPresheafHom (yoneda.map l ≫ yoneda.map k) ≅
        ofPresheafHom (yoneda.map l) ≫ ofPresheafHom (yoneda.map k) :=
      Pseudofunctor.ofPresheafMapComp (yoneda.map l) (yoneda.map k)
    exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d A.source.map ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ ek ≪≫ el
  obtain ⟨P⟩ := exists_presentationMap_to_scheme g h I A ha (l ≫ k) e
  exact ⟨A, ha, stackCotangentTransitivity_of_lift hX hY hS I A P
    (isSmoothAtlasLift_schemeStack h A.base I.base ha P.baseMap P.baseComm)⟩

end HodgeAtoms

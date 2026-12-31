module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.source.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.etale_source
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_comparison

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- For the relative stable-map obstruction theory there is an absolute cotangent presentation equipped with a compatible map of presentations whose comparison of base atlases is a smooth lift. -/
theorem stableMapAbsolutePresentation_lift
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (baseDim : ℤ) (M : StackOver S)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (eComm : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (ρ.vcomp q))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift) :
    ∃ (A : RelativeDmCotangentPresentation (p.vcomp D.b))
      (P : RelativeDmCotangentPresentationMap (X := M.X) (S := schemeStack S)
        (X' := M.X) (S' := B) A D.pot.presentation (𝟙 M.X.toSchPseudofunctor) D.b
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p.vcomp D.b))),
      IsSmoothAtlasLift D.b A.base D.pot.presentation.base P.baseMap P.baseComm := by
  let H := D.hM.exists_etale_atlas
  obtain ⟨l, ⟨el⟩⟩ := stableMapRelativePOTData_source_factor y baseDim M p q π ρ eComm D
  obtain ⟨A, ha, k, ⟨ek⟩⟩ := exists_etaleSourcePresentation (p.vcomp D.b)
    H.choose_spec.choose H.choose_spec.choose_spec.1 H.choose_spec.choose_spec.2
  have e : ofPresheafHom (yoneda.map (l ≫ k)) ≫ A.source.map ≅ D.pot.presentation.source.map := by
    rw [Functor.map_comp]
    let d : ofPresheafHom (yoneda.map l ≫ yoneda.map k) ≅
        ofPresheafHom (yoneda.map l) ≫ ofPresheafHom (yoneda.map k) :=
      Pseudofunctor.ofPresheafMapComp (yoneda.map l) (yoneda.map k)
    exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d A.source.map ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ ek ≪≫ el
  obtain ⟨P⟩ := exists_presentationMap_to_scheme p D.b D.pot.presentation A ha (l ≫ k) e
  exact ⟨A, P, isSmoothAtlasLift_schemeStack D.b A.base D.pot.presentation.base ha P.baseMap P.baseComm⟩

end HodgeAtoms.Stack

module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapAbsoluteTransitivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.source.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.etale_source
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On the universal stable-map square the relative presentation admits an absolute presentation with the identity ground atlas and a canonical transitivity triangle. -/
theorem bigJFixed_marked_atlas
    (Y : SmoothProjectiveComplexVariety)
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ)))) :
    ∀ {B C : StackInGroupoids.{0}} (g : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3)
        (stableMapDMRealization Y n β) g q (TauCeti.Stack.twoFiberProduct.fst g q)
        (TauCeti.Stack.twoFiberProduct.snd g q) (twoFibreProductComm g q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F)),
      HEq D.b (sliceToBase (prestableCurveStack n (Spec (.of ℂ)))) →
      ∃ (hf : (stableMapDMRealization Y n β).toBase = g.vcomp D.b)
        (pF : RelativeDmCotangentPresentation (stableMapDMRealization Y n β).toBase),
        pF.base = schemeStackSmoothAtlas (Spec (.of ℂ)) ∧
        Nonempty (StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
          D.pot.presentation (hf ▸ pF)) := by
  intro B C g q D _
  obtain ⟨e⟩ := D.valid.2.2.1
  have hf : (stableMapDMRealization Y n β).toBase = g.vcomp D.b :=
    (hom_schemeStack_eq_of_iso e).symm
  let M := stableMapDMRealization Y n β
  let p := g
  let H := D.hM.exists_etale_atlas
  obtain ⟨l, ⟨el⟩⟩ := stableMapRelativePOTData_source_factor Y.structureMap ((n : ℤ) - 3) M g q _ _ _ D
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
  have hP := isSmoothAtlasLift_schemeStack D.b A.base D.pot.presentation.base ha P.baseMap P.baseComm
  have lift : ∀ (f : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
      (schemeStack (Spec (.of ℂ)))) (e : f = g.vcomp D.b),
      ∃ pF : RelativeDmCotangentPresentation f,
        pF.base = schemeStackSmoothAtlas (Spec (.of ℂ)) ∧
        Nonempty (StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
          D.pot.presentation (e ▸ pF)) := by
    intro f e
    subst f
    exact ⟨A, ha, stackCotangentTransitivity_of_lift D.hM D.hB hS D.pot.presentation A P hP⟩
  exact ⟨hf, lift _ hf⟩

end HodgeAtoms

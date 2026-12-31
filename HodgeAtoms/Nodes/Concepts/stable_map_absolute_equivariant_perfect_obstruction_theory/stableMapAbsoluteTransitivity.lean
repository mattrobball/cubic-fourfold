module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.stable_map_universal_square_mono_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.absolute_presentation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport.lift.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On the universal stable-map square the relative presentation admits an absolute presentation with a canonical transitivity triangle. -/
theorem stableMapAbsoluteTransitivity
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
        Nonempty (StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
          D.pot.presentation (hf ▸ pF)) := by
  intro B C g q D _
  obtain ⟨e⟩ := D.valid.2.2.1
  have hf : (stableMapDMRealization Y n β).toBase = g.vcomp D.b :=
    (hom_schemeStack_eq_of_iso e).symm
  obtain ⟨A, P, hP⟩ := stableMapAbsolutePresentation_lift Y.structureMap ((n : ℤ) - 3)
    (stableMapDMRealization Y n β) g q _ _ _ D
  have lift : ∀ (f : StackInGroupoids.Hom (stableMapDMRealization Y n β).X
      (schemeStack (Spec (.of ℂ)))) (e : f = g.vcomp D.b),
      ∃ pF : RelativeDmCotangentPresentation f,
        Nonempty (StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
          D.pot.presentation (e ▸ pF)) := by
    intro f e
    subst f
    exact ⟨A, stackCotangentTransitivity_of_lift D.hM D.hB hS D.pot.presentation A P hP⟩
  exact ⟨hf, lift _ hf⟩

end HodgeAtoms

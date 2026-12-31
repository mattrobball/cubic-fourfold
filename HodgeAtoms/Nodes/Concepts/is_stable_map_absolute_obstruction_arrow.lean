module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import TauCeti.CategoryTheory.Grothendieck.Section

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Identify the supplied ambient stack with the Kontsevich realization before
testing the arrow. Transport acts on the entire dependent arrow predicate. -/
@[blueprint "is_stable_map_absolute_obstruction_arrow"]
def IsStableMapAbsoluteObstructionArrow (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {M : StackOver (Spec (.of ℂ))} (hM : IsDeligneMumford M.X) (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (E : RelativePerfectObstructionTheory M.toBase hM hS) : Prop :=
  let Pred (Z : StackOver (Spec (.of ℂ))) := ∀ (hZ : IsDeligneMumford Z.X)
    (h : IsAlgebraicStack (schemeStack (Spec (.of ℂ)))), RelativePerfectObstructionTheory Z.toBase hZ h → Prop
  let original := stableMapDMRealization Y n β
  let mark : Pred original := by
    intro hM hS E
    let transport {f f' : StackInGroupoids.Hom original.X (schemeStack (Spec (.of ℂ)))}
        (eqn : f = f') (P : RelativeDmCotangentPresentation f) :
        (eqn ▸ P : RelativeDmCotangentPresentation f').cotangentObject hM hS =
          P.cotangentObject hM hS := by cases eqn; rfl
    exact stableMapUniversalSquareWith Y n β (some (fun {B C} g q =>
      let U := twoFibreProductStack g q
      let π : StackInGroupoids.Hom U original.X := TauCeti.Stack.twoFiberProduct.fst g q
      let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd g q
      ∃ (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3)
          original g q π ρ (twoFibreProductComm g q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F))
        (hf : original.toBase = g.vcomp D.b)
        (trans : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
          D.pot.presentation (hf ▸ E.presentation))
        (abs : StableMapAbsoluteObstructionTheory g D.b original.toBase hf D.hM D.hB hS D.pot E.presentation trans)
        (j : DerivedCategory.Q.obj E.resolution ≅ abs.homotopyFiber.fiber),
        HEq D.b (sliceToBase (prestableCurveStack n (Spec (.of ℂ)))) ∧
        E.morphism = j.hom ≫ abs.morphism ≫ eqToHom (transport hf E.presentation)))
  ∃ e : M = stableMapDMRealization Y n β,
    (Eq.mp (congrArg Pred e.symm) mark) hM hS E

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support.square_extra

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

/-- To prove a property of every absolute obstruction theory of the stable-map stack, it is enough
to prove it for the ones built, on the stable-map stack itself, as the homotopy fibre of a relative
theory over the base of a universal square. -/
theorem IsStableMapAbsoluteObstructionArrow.elim_homotopyFiber
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {M : StackOver (Spec (.of ℂ))} {hM : IsDeligneMumford M.X}
    {hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ)))}
    {E : RelativePerfectObstructionTheory M.toBase hM hS}
    (hArrow : IsStableMapAbsoluteObstructionArrow Y n β hM hS E)
    (P : ∀ (Z : StackOver (Spec (.of ℂ))) (hZ : IsDeligneMumford Z.X),
      RelativePerfectObstructionTheory Z.toBase hZ hS → Prop)
    (h : ∀ (hZ : IsDeligneMumford (stableMapDMRealization Y n β).X)
      (E' : RelativePerfectObstructionTheory (stableMapDMRealization Y n β).toBase hZ hS)
      {B C : StackInGroupoids.{0}}
      (g : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B)
      (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) g q
        (TauCeti.Stack.twoFiberProduct.fst g q) (TauCeti.Stack.twoFiberProduct.snd g q)
        (twoFibreProductComm g q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F))
      (hf : (stableMapDMRealization Y n β).toBase = g.vcomp D.b)
      (trans : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
        D.pot.presentation (hf ▸ E'.presentation))
      (abs : StableMapAbsoluteObstructionTheory g D.b (stableMapDMRealization Y n β).toBase hf
        D.hM D.hB hS D.pot E'.presentation trans),
      Nonempty (DerivedCategory.Q.obj E'.resolution ≅ abs.homotopyFiber.fiber) →
        P (stableMapDMRealization Y n β) hZ E') :
    P M hM E := by
  unfold IsStableMapAbsoluteObstructionArrow at hArrow
  obtain ⟨e, hA⟩ := hArrow
  subst e
  refine stableMapUniversalSquareWith_extra_elim _ hA ?_
  rintro B C g q ⟨D, hf, trans, abs, j, _⟩
  exact h hM E g q D hf trans abs ⟨j⟩

end HodgeAtoms

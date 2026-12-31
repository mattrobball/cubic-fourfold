module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
import all HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.absolute_arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- `IsStableMapAbsoluteObstructionArrow` is invariant under replacing the resolution by an
isomorphic object in the derived category with the same cotangent presentation and compatible
obstruction morphism. -/
theorem IsStableMapAbsoluteObstructionArrow.of_iso
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {M : StackOver (Spec (.of ℂ))} {hM : IsDeligneMumford M.X}
    {hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ)))}
    {E E' : RelativePerfectObstructionTheory M.toBase hM hS}
    (hArrow : IsStableMapAbsoluteObstructionArrow Y n β hM hS E)
    (hPres : E'.presentation = E.presentation)
    (e : DerivedCategory.Q.obj E'.resolution ≅ DerivedCategory.Q.obj E.resolution)
    (hMorph : E'.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation M.toBase =>
      P.cotangentObject hM hS) hPres) = e.hom ≫ E.morphism) :
    IsStableMapAbsoluteObstructionArrow Y n β hM hS E' := by
  unfold IsStableMapAbsoluteObstructionArrow at hArrow
  obtain ⟨hM_eq, hA⟩ := hArrow
  subst hM_eq
  dsimp only [Eq.mp] at hA
  have ⟨_, hOut⟩ := stableMapAbsoluteArrow_of_marking Y n β hM hS (W := PUnit.{1}) (fun _ => E') (by
    rw [stableMapUniversalSquareWith_eq] at hA ⊢
    obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq,
      hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hprop⟩ := hA
    obtain ⟨D, hf, trans, abs, j, hb, hEmorph⟩ := hprop
    refine ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq,
      hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp,
      D, hf, E.presentation, trans, abs, PUnit.unit, hPres, e ≪≫ j, hb, ?_⟩
    rw [hMorph, hEmorph, Iso.trans_hom, Category.assoc])
  exact hOut

end HodgeAtoms

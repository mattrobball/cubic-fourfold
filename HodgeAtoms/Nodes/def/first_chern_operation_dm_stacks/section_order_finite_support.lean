module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child1
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child2_charts
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child2_separates
public import Mathlib.Topology.LocallyFinsupp

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Only finitely many integral closed substacks `D` of the normalization source `a.source` have
nonzero section order `sectionOrder Y W a M s hs D`. -/
@[blueprint "def.first_chern_operation_dm_stacks.section_order_finite_support"]
theorem sectionOrder_finite_support
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M) :
    Set.Finite {D : IntegralClosedSubstack a.source | sectionOrder Y W a M s hs D ≠ 0} := by
  classical
  obtain ⟨U0, p0, hEt0, hSurj0, hNo0⟩ := sectionOrderFiniteSupport_child1 Y W a
  obtain ⟨n, c₀, hC, d, hd, c, ψ, hU, hP, hX, hPoint, hψeq⟩ :=
    sectionOrderFiniteSupport_child2_charts Y W a M s hs U0 p0 hEt0 hSurj0 hNo0
  haveI : ∀ j, IsIntegral (c₀ j).etale.U := fun j => (c₀ j).etale.hIntegral
  haveI : ∀ j, IsLocallyNoetherian (c₀ j).etale.U := fun j => (c₀ j).etale.hLocallyNoetherian
  haveI : ∀ j, CompactSpace (c₀ j).etale.U := hC
  -- Finite scheme supports: each algebraic cycle has finite support on a quasi-compact scheme.
  have hfin : ∀ j, (Function.support (d j)).Finite := fun j => (d j).finite_support
  -- The sigma finite set as a finite union of the piece supports.
  have hfinSigma : Set.Finite (⋃ j : Fin n,
      (fun x : (c₀ j).etale.U => (⟨j, x⟩ : Σ j : Fin n, (c₀ j).etale.U)) ''
        {x : (c₀ j).etale.U | d j x ≠ 0}) := by
    apply Set.finite_iUnion
    intro j
    have hfib : Set.Finite {x : (c₀ j).etale.U | d j x ≠ 0} := by
      simpa [Function.support] using hfin j
    exact hfib.image _
  -- A chart point determines its integral closed substack by descent.
  have hψinj : Function.Injective ψ := by
    intro D D' hDD'
    apply sectionOrderFiniteSupport_child2_separates Y W a M s hs D D' (c D) (c D')
    have hpoint :
        dmFiniteTypeProperStacks.pointOfScheme a.source.X (c D).etale.U (c D).etale.p (c D).etale.u =
          dmFiniteTypeProperStacks.pointOfScheme a.source.X (c D').etale.U (c D').etale.p (c D').etale.u := by
      calc
        _ = dmFiniteTypeProperStacks.pointOfScheme a.source.X (c₀ (ψ D).1).etale.U
              (c₀ (ψ D).1).etale.p (ψ D).2 := hPoint D
        _ = dmFiniteTypeProperStacks.pointOfScheme a.source.X (c₀ (ψ D').1).etale.U
              (c₀ (ψ D').1).etale.p (ψ D').2 := by
          exact congrArg
            (fun z : Σ j : Fin n, (c₀ j).etale.U =>
              dmFiniteTypeProperStacks.pointOfScheme a.source.X (c₀ z.1).etale.U
                (c₀ z.1).etale.p z.2) hDD'
        _ = _ := (hPoint D').symm
    exact hpoint
  -- The support injects into the finite sigma set.
  have hsupp : Set.Finite {D : IntegralClosedSubstack a.source |
      sectionOrder Y W a M s hs D ≠ 0} := by
    have himage : Set.MapsTo ψ {D : IntegralClosedSubstack a.source |
          sectionOrder Y W a M s hs D ≠ 0} (⋃ j : Fin n,
        (fun x : (c₀ j).etale.U => (⟨j, x⟩ : Σ j : Fin n, (c₀ j).etale.U)) ''
          {x : (c₀ j).etale.U | d j x ≠ 0}) := by
      intro D hD
      have heq : sectionOrder Y W a M s hs D = d (ψ D).1 (ψ D).2 := hψeq D
      have hne : d (ψ D).1 (ψ D).2 ≠ 0 := by
        rw [← heq]
        exact hD
      apply Set.mem_iUnion.mpr
      exact ⟨(ψ D).1, ⟨(ψ D).2, hne, rfl⟩⟩
    exact Set.Finite.of_injOn himage (Set.injOn_of_injective hψinj) hfinSigma
  exact hsupp

end HodgeAtoms.Stack.IntegralSubstack

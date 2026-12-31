module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
public import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.ClassRule
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.stacks_cap
import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClassTensor
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree

/-! # The first Chern cap depends only on the isomorphism class -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms.Chow

open StacksHomotopyBridge

universe u

/-- An invertible module, trivial of rank one on an open cover, is invertible in the sense of the
Stacks project. -/
theorem stacks_isInvertible_of_isInvertible {X : Scheme.{u}} (L : X.Modules)
    (hL : SheafOfModules.isInvertible X L) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := by
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L 1 := by
    obtain ⟨q, hq⟩ := hL.exists_isInvertible
    refine ⟨q, hq.isLocallyFreeData, fun i => ?_⟩
    have : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    have : Nonempty (q.generators i).I := hq.basisNonempty i
    let : Unique (q.generators i).I :=
      { default := Classical.arbitrary _, uniq := fun j => Subsingleton.elim j _ }
    exact ⟨Equiv.ofUnique _ _⟩
  have : Stacks.Ample.IsInvertibleModule X L :=
    (Stacks.InvertibleRankOneScheme.isInvertibleModule_iff_isFiniteLocallyFreeOfRank_one X L).mpr
      inferInstance
  exact Stacks.AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule _

/-- Isomorphic invertible modules have the same first Chern cap on cycles. -/
theorem cyclesChernCap_congr (k : Type u) [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (L N : X.Modules) [hL : SheafOfModules.isInvertible X L] [hN : SheafOfModules.isInvertible X N]
    (e : L ≅ N) {n : ℤ} (α : cyclesOfDimension X (n + 1)) :
    cyclesChernCap k L α = cyclesChernCap k N α := by
  have := stacks_isInvertible_of_isInvertible L hL
  have := stacks_isInvertible_of_isInvertible N hN
  apply (tauCeti_chowEquiv (X ↘ Spec (.of k)) n).injective
  exact (tauCeti_chowEquiv_cyclesChernCap_ofInvertible k L α).trans
    ((Stacks.Chow.firstChernClassCapOfInvertible_congr _ _ _ L N e _).trans
      (tauCeti_chowEquiv_cyclesChernCap_ofInvertible k N α).symm)

end HodgeAtoms.Chow

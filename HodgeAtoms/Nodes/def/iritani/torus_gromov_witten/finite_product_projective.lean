module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.projective_bridge
import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import StacksFrontier.AlgebraicGeometry.Chow.SplittingPrinciple.TowerProjective
import StacksFrontier.CategoryTheory.Abelian.SmallSubcategory.AbelianOnly
import TauCeti.CategoryTheory.Monoidal.Cartesian.Pi

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

/-- Finite products of projective schemes over a common base are projective over it. -/
theorem isProjective_finiteProduct {S : Scheme.{0}} {ι : Type} [Fintype ι]
    (X : ι → Over S) (hX : ∀ i, AlgebraicGeometry.IsProjective (X i).hom) :
    AlgebraicGeometry.IsProjective (∏ᶜ X).hom := by
  have transport {A B : Over S} (e : A ≅ B) (h : AlgebraicGeometry.IsProjective B.hom) :
      AlgebraicGeometry.IsProjective A.hom := by
    rw [← Over.w e.hom]
    exact isProjective_comp_iso ((Over.forget S).mapIso e) h
  have aux (n : ℕ) (Y : Fin n → Over S)
      (h : ∀ i, AlgebraicGeometry.IsProjective (Y i).hom) :
      AlgebraicGeometry.IsProjective (∏ᶜ Y).hom := by
    induction n with
    | zero =>
      apply transport ((Stacks.isTerminalPiOfIsEmpty Y).uniqueUpToIso Over.mkIdTerminal)
      exact (isProjective_iff_isProjectiveMorphism (𝟙 S)).mpr
        (Stacks.AlgebraicGeometry.isProjectiveMorphism_id S)
    | succ n ih =>
      let B := ∏ᶜ fun i : Fin n => Y i.succ
      have hB : AlgebraicGeometry.IsProjective B.hom :=
        ih (fun i => Y i.succ) (fun i => h i.succ)
      have hpb := isPullback_overTensor (Y 0) B
      have hp := ((isProjective_iff_isProjectiveMorphism _).mp (h 0)).baseChange B.hom
      have hs := isProjective_comp_iso hpb.isoPullback
        ((isProjective_iff_isProjectiveMorphism _).mpr hp)
      rw [hpb.isoPullback_hom_snd] at hs
      apply transport (piFinSuccIso Y)
      rw [← Over.w (snd (Y 0) B)]
      exact isProjective_comp hs hB
  exact transport (Pi.reindex (Fintype.equivFin ι).symm X).symm
    (aux _ _ (fun i => hX ((Fintype.equivFin ι).symm i)))

end HodgeAtoms

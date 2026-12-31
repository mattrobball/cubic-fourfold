module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Relative
public import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishingImmersion
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.RegularImmersionGysinComposition
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
public import StacksFrontier.AlgebraicGeometry.Modules.FiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.ConormalComparison.DefiningIdealConormalBridge
import StacksFrontier.AlgebraicGeometry.ConormalSequenceRight.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.TwoImmersionsConormalExact
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.EtaleDescent
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimConormalRank
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DirectSum
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.EpiIso
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Abelian.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)

/-- The conormal sequence of a branch inclusion. -/
theorem qrrCoverConormalSequence {X V Z : Scheme.{0}} (p : X ⟶ V)
    (inc : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion inc]
    (hr : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularClosedImmersionOfCodim inc 2)
    (hu : AlgebraicGeometry.FormallyUnramified (inc ≫ p))
    (L R : Z.Modules) (hL : IsFiniteLocallyFreeOfRank.{0, 0, 0} L 1)
    (hR : IsFiniteLocallyFreeOfRank.{0, 0, 0} R 1)
    (d : (Scheme.Modules.pullback inc).obj
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p) ⟶ R ⊞ L)
    (hd : Epi d) :
    ∃ T : ShortComplex Z.Modules, T.ShortExact ∧
      Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{0, 0, 0} (R := Z.ringCatSheaf) T.X₁ ∧
      Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{0, 0, 0} (R := Z.ringCatSheaf) T.X₂ ∧
      Stacks.FiniteLocallyFree.IsFiniteLocallyFree.{0, 0, 0} (R := Z.ringCatSheaf) T.X₃ ∧
      Nonempty (T.X₂ ≅ Stacks.Chow.conormalModule inc) ∧ Nonempty (T.X₁ ≅ R) ∧
      Nonempty (T.X₃ ≅ L) := by
  haveI hbips : HasBinaryBiproducts Z.Modules := inferInstance
  haveI hbip : HasBinaryBiproduct R L := inferInstance
  haveI := hL
  haveI := hR
  haveI hCon : IsFiniteLocallyFreeOfRank.{0, 0, 0} (Stacks.Conormal.conormalSheaf inc) 2 :=
    hr.isFiniteLocallyFreeOfRank_conormalModule inc
  haveI hRL := @Stacks.Chow.isFiniteLocallyFreeOfRank_biprod Z R L 1 1 hR hL
  haveI : Epi (Stacks.ConormalSequenceRight.conormalDifferential inc p) :=
    Stacks.ConormalSequenceRight.epi_conormalDifferential_of_isZero inc p
      (Stacks.AlgebraicGeometry.isZero_relativeDifferentials_of_formallyUnramified _ hu)
  haveI hdiffd : Epi (Stacks.ConormalSequenceRight.conormalDifferential inc p ≫ d) :=
    CategoryTheory.epi_comp' inferInstance hd
  haveI hcomp : Epi ((Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge inc).inv ≫
      Stacks.ConormalSequenceRight.conormalDifferential inc p ≫ d) :=
    CategoryTheory.epi_comp' inferInstance hdiffd
  have hiso := @Stacks.AlgebraicGeometry.SheafOfModules.isIso_of_epi_of_isFiniteLocallyFreeOfRank
    Z _ _ ((Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge inc).inv ≫
      Stacks.ConormalSequenceRight.conormalDifferential inc p ≫ d) hcomp 2 hCon hRL
  refine ⟨ShortComplex.mk (biprod.inl : R ⟶ R ⊞ L) (biprod.snd : R ⊞ L ⟶ L) (by simp),
    (ShortComplex.Splitting.ofHasBinaryBiproduct R L).shortExact,
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree R 1,
    @Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
      _ _ _ _ _ _ (@biprod Z.Modules _ _ R L hbip) (1 + 1) hRL,
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree L 1,
    ⟨(@CategoryTheory.asIso _ _ _ _
      ((Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge inc).inv ≫
        Stacks.ConormalSequenceRight.conormalDifferential inc p ≫ d) hiso).symm⟩,
    ⟨Iso.refl R⟩, ⟨Iso.refl L⟩⟩

end HodgeAtoms

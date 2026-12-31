module

public import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_singular
public import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_cancel
import HodgeAtoms.Nodes.def.qrr_flow.grr.residue_quotient
import StacksFrontier.AlgebraicGeometry.Picard.DiagonalFibreDivisor
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.LocalizedChernCompositionCartier
import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteType
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.BundleBaseChangeTwist
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

public section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry (relativeSingularIdeal)
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open Stacks.AlgebraicGeometry.RegularIdealSheaf
namespace HodgeAtoms

local notation "Ω(" f ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials f

/-- If the singular subscheme pulls back to the marking of a smooth branch,
every line quotient of the restricted differentials is isomorphic to the
branch differentials, provided the differential map is surjective. -/
theorem qrrCoverResidue_cartier {X V B Z : Scheme.{0}} (p : X ⟶ V)
    [LocallyOfFinitePresentation p] (k : B ⟶ X) (g : B ⟶ Z)
    [SmoothOfRelativeDimension 1 g] [IsSeparated g] (s : Z ⟶ B) (hs : s ≫ g = 𝟙 Z)
    (t : Z ⟶ (relativeSingularIdeal p).subscheme)
    (pb : IsPullback t s (relativeSingularIdeal p).subschemeι k)
    (d : (Scheme.Modules.pullback k).obj Ω(p) ⟶ Ω(g)) [Epi d]
    (N : B.Modules) (hN : IsFiniteLocallyFreeOfRank.{0,0,0} N 1)
    (e : (Scheme.Modules.pullback k).obj Ω(p) ⟶ N) [Epi e] : Nonempty (Ω(g) ≅ N) := by
  let D := Ω(p)
  let E := (Scheme.Modules.pullback k).obj D
  have : D.IsQuasicoherent := Stacks.AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentials p
  have : D.IsFiniteType := Stacks.AlgebraicGeometry.Scheme.Hom.isFiniteType_relativeDifferentials p
  have : E.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback k D
  have : E.IsFiniteType := Stacks.AlgebraicGeometry.SheafOfModules.pullback_isFiniteType k.toLRSHom.toShHom D
  have hI : IsRegularClosedImmersionOfCodim (Stacks.AlgebraicGeometry.fittingIdeal E 1).subschemeι 1 := by
    apply Stacks.Chow.isRegularClosedImmersionOfCodim_one_of_isEffectiveCartierDivisor
    have he := Stacks.Divisors.ker_eq_comap_of_isPullback pb.flip
    rw [Scheme.IdealSheafData.ker_subschemeι] at he ⊢
    change s.ker = (Stacks.AlgebraicGeometry.fittingIdeal D 1).comap k at he
    rw [Stacks.AlgebraicGeometry.fittingIdeal_comap] at he
    rw [show Stacks.AlgebraicGeometry.fittingIdeal E 1 = s.ker from he.symm]
    exact Stacks.Hilbert.isEffectiveCartierDivisor_ker_section s hs
  exact qrrCoverResidue_quotient hI
    (Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials g 1) hN d e

end HodgeAtoms

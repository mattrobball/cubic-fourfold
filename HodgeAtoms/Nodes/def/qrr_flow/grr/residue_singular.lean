module

public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import StacksFrontier.AlgebraicGeometry.Topologies.BlowUpSquares.Shrinking
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FiniteType
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.BundleBaseChangeTwist
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.LocalBasisSections
import StacksFrontier.AlgebraicGeometry.CoherentFinite.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.fittingIdeal_stacks_eq_tauCeti

public section
open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)

namespace HodgeAtoms

/-- A test on which the relative differentials surject onto a bundle
of rank two factors through the first Fitting subscheme. -/
theorem qrrCoverResidue_singular {X V Z : Scheme.{0}} (p : X ⟶ V)
    [LocallyOfFinitePresentation p] (inc : Z ⟶ X) (N : Z.Modules)
    (hN : IsFiniteLocallyFreeOfRank.{0,0,0} N 2)
    (e : (Scheme.Modules.pullback inc).obj (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p)
      ⟶ N) [Epi e] : Stacks.AlgebraicGeometry.relativeSingularIdeal p ≤ inc.ker := by
  let D := Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p
  let E := (Scheme.Modules.pullback inc).obj D
  have : D.IsQuasicoherent := Stacks.AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentials p
  have : D.IsFiniteType := Stacks.AlgebraicGeometry.Scheme.Hom.isFiniteType_relativeDifferentials p
  have : E.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback inc D
  have : E.IsFiniteType := Stacks.AlgebraicGeometry.SheafOfModules.pullback_isFiniteType inc.toLRSHom.toShHom D
  have := hN.isFiniteLocallyFree
  have : N.IsFiniteType := Stacks.AlgebraicGeometry.CoherenceCriteria.isFiniteType_of_isFiniteLocallyFree N
  have : N.IsQuasicoherent := Stacks.Chow.isQuasicoherent_of_isFiniteLocallyFree _
  rw [Stacks.AlgebraicGeometry.le_ker_iff_comap_eq_bot]
  change (Stacks.AlgebraicGeometry.fittingIdeal D 1).comap inc = ⊥
  rw [Stacks.AlgebraicGeometry.fittingIdeal_comap]
  have cover (x : Z) : ∃ W : Z.affineOpens, x ∈ W.val ∧
      Nonempty (Module.Basis (Fin 2) Γ(Z,W.val) Γ(N,W.val)) := by
    obtain ⟨U,hx,hU⟩ := Stacks.Chow.exists_forall_isAffineOpen_basis_sections N 2 x
    obtain ⟨W,hW,hxW,hw⟩ := exists_isAffineOpen_mem_and_subset hx
    exact ⟨⟨W,hW⟩, hxW, hU W hW hw⟩
  choose W hx hW using cover
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top W
    (top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩) fun x => ?_
  let U := (W x).val
  obtain ⟨b⟩ := hW x
  have : Module.Free Γ(Z,U) Γ(N,U) := Module.Free.of_basis b
  have : Nontrivial Γ(Z,U) := (Z.presheaf.germ U x (hx x)).hom.domain_nontrivial
  have := Stacks.AlgebraicGeometry.CoherentFinite.finite_sections E (W x).property
  have := Stacks.AlgebraicGeometry.CoherentFinite.finite_sections N (W x).property
  have hn : Module.finrank Γ(Z,U) Γ(N,U) = 2 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have he := Scheme.Modules.Hom.appₗ_surjective_of_epi_of_isAffineOpen
    (show E ⟶ N from e) U (W x).property
  change (Stacks.AlgebraicGeometry.fittingIdeal E 1).ideal (W x) = ⊥
  rw [Stacks.AlgebraicGeometry.fittingIdeal_ideal]
  apply bot_unique
  exact (Stack.fittingIdeal_stacks_eq_tauCeti (R := Γ(Z,U)) (M := Γ(E,U)) 1).le.trans
    ((TauCeti.fittingIdeal_le_of_surjective he 1).trans
      (TauCeti.fittingIdeal_eq_bot_of_lt_finrank (by rw [hn]; decide)).le)

end HodgeAtoms

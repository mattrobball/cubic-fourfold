module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_L1_fibre
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The direct image of the marking line bundle of a genus-zero pointed prestable family is a
finite locally free sheaf of constant rank 2. -/
theorem markingPushforward_FixedRank {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n)
    (hgenus : HodgeAtoms.Stack.GenusZero P.toBase) :
    Nonempty (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank S 2) := by
  obtain ⟨⟨hF, hrank⟩, -, -⟩ := pushforward_markingSectionLineBundle P i hgenus
  exact ⟨⟨⟨_, hF⟩, hrank⟩⟩

/-- **L1c (3): affine frames for the direct image of the marking line bundle.** For a genus-zero
pointed prestable family `P` over `S` and any point `s` of `S`, there is an affine open
neighbourhood `U` of `s` over which the module of sections of `π_* O_F(σ)` is free of rank 2 with
a basis indexed by `Fin 2`. -/
theorem exists_affine_basis_pushforward_markingSectionLineBundle {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) (i : Fin n)
    (hgenus : HodgeAtoms.Stack.GenusZero P.toBase) (s : S) :
    ∃ (U : S.Opens), IsAffineOpen U ∧ s ∈ U ∧
      Nonempty (Module.Basis (Fin 2) Γ(S, U)
        Γ((Scheme.Modules.pushforward P.toBase).obj (markingSectionLineBundle P i).obj, U)) := by
  obtain ⟨⟨hF, hrank⟩, -, -⟩ := pushforward_markingSectionLineBundle P i hgenus
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank S 2 := ⟨⟨_, hF⟩, hrank⟩
  obtain ⟨U, hU, hsU, -, hb⟩ :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_basis_sections
      E (W := ⊤) trivial
  exact ⟨U, hU, hsU, hb⟩

end HodgeAtoms

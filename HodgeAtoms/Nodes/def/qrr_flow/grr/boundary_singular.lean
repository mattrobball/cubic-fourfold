module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.pushout_marking_singular
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

set_option linter.style.haveILetI false in
/-- In an ordered fibre cut over an algebraically closed field, the glued node point,
the image of the distinguished marking of the first curve, is not a smooth point of
the third curve. -/
theorem qrrNodeNotSmooth
    {K : Type} [Field K] [IsAlgClosed K] {n m k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    {D : PointedPrestableFamily (Spec (.of K)) k}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r) (s : Spec (.of K)) :
    l (P.marking a s) ∉ D.toBase.smoothLocus := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have h := a.isLt; omega⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have h := b.isLt; omega⟩
  haveI : PrestableFamily D.toBase := D.prestableFamily
  haveI : SyntomicOfRelativeDimension 1 D.toBase := PrestableFamily.syntomic D.toBase
  haveI : LocallyOfFinitePresentation D.toBase :=
    SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 D.toBase
  have hP : (P.reindex (Equiv.swap (Fin.last n') a).toEmbedding).marking (Fin.last n') =
      P.marking a := by
    rw [PointedPrestableFamily.reindex_marking, Equiv.toEmbedding_apply,
      Equiv.swap_apply_left]
  have hQ : (Q.reindex (Equiv.swap (Fin.last m') b).toEmbedding).marking (Fin.last m') =
      Q.marking b := by
    rw [PointedPrestableFamily.reindex_marking, Equiv.toEmbedding_apply,
      Equiv.swap_apply_left]
  have hpo : IsPushout
      ((P.reindex (Equiv.swap (Fin.last n') a).toEmbedding).marking (Fin.last n'))
      ((Q.reindex (Equiv.swap (Fin.last m') b).toEmbedding).marking (Fin.last m'))
      l r := by
    rw [hP, hQ]
    exact c.po
  have hi : l ≫ D.toBase =
      (P.reindex (Equiv.swap (Fin.last n') a).toEmbedding).toBase := c.left
  have hj : r ≫ D.toBase =
      (Q.reindex (Equiv.swap (Fin.last m') b).toEmbedding).toBase := c.right
  rw [← hP]
  exact notMem_smoothLocus_of_isPushout_marking
    (P.reindex (Equiv.swap (Fin.last n') a).toEmbedding)
    (Q.reindex (Equiv.swap (Fin.last m') b).toEmbedding)
    (X := D.total) (fX := D.toBase) (i := l) (j := r) hpo hi hj s

end HodgeAtoms

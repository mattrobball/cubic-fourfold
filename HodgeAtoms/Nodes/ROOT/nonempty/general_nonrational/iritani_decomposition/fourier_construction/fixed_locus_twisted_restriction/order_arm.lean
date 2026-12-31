module
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
import TauCeti.GroupTheory.Perm.Fin
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Order a stable branch by an arbitrary enumeration of its inputs
while keeping the attaching point as its final marking. -/
theorem bigJFixed_order_arm {V T : Scheme.{0}} {q : V ⟶ T} {n k : ℕ}
    (P : PrestableMap q (n+1)) (h : P.IsStableMap) (e : Fin k ≃ Fin n) :
    ∃ τ : Fin (k+1) ≃ Fin (n+1), τ (Fin.last k) = Fin.last n ∧
      (∀ a, τ a.castSucc = (e a).castSucc) ∧ (P.reindex τ.toEmbedding).IsStableMap := by
  have eq : k = n := Fin.equiv_iff_eq.mp ⟨e⟩
  subst k
  let τ := Equiv.Perm.snocFin (Fin.last n) e
  refine ⟨τ,Equiv.Perm.snocFin_last _ _,?_,isStableMap_reindex_perm P τ h⟩
  intro a
  rw [Equiv.Perm.snocFin_castSucc,Fin.succAbove_last]
end HodgeAtoms

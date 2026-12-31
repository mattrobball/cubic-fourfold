module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.jacobian.block_change

public section
namespace HodgeAtoms
open BlowupCoefficientRings

/-- Transfer an invertible Laurent matrix to two families of rows expressed in
new bases by comparing every Laurent coefficient in the two vector spaces. -/
theorem iritaniJacobianBasis {d : ℤ} {S : Type} [CommRing S] [Algebra ℂ S]
    {G : ℤ → Submodule ℂ S} (p : LaurentCompletionPresentation ℂ 2 d S G)
    {K L X Z I J B V W : Type} [Fintype K] [Fintype L] [Fintype X] [Fintype Z]
    [Fintype I] [Fintype J] [DecidableEq K] [DecidableEq X] [DecidableEq Z]
    [DecidableEq I] [DecidableEq J] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (M : Matrix K K S) (hM : IsUnit M) (i : K ≃ L) (e : (X ⊕ (B × Z)) ≃ K)
    (P : Module.Basis I ℂ V) (U : Module.Basis X ℂ V)
    (Q : Module.Basis J ℂ W) (T : Module.Basis Z ℂ W)
    (A : I → L → S) (C : B → J → L → S)
    (ha : ∀ β m n, (∑ l, p.coefficient m n (A l (i β)) • P l) =
      ∑ x, p.coefficient m n (M (e (.inl x)) β) • U x)
    (hc : ∀ b β m n, (∑ l, p.coefficient m n (C b l (i β)) • Q l) =
      ∑ y, p.coefficient m n (M (e (.inr (b,y))) β) • T y) :
    Function.Bijective fun v : L → S =>
      ((fun l => ∑ α, A l α * v α), (fun b l => ∑ α, C b l α * v α)) := by
  refine bijective_of_iritani_block_change M hM i e (P.toMatrix U) (U.toMatrix P)
    (P.toMatrix_mul_toMatrix_flip U) (U.toMatrix_mul_toMatrix_flip P)
    (Q.toMatrix T) (T.toMatrix Q) (Q.toMatrix_mul_toMatrix_flip T)
    (T.toMatrix_mul_toMatrix_flip Q) A C ?_ ?_
  · exact fun l β => iritaniJacobianBlockExpansion p P U (fun a => A a (i β))
      (fun x => M (e (.inl x)) β) (ha β) l
  · exact fun b l β => iritaniJacobianBlockExpansion p Q T (fun a => C b a (i β))
      (fun y => M (e (.inr (b,y))) β) (hc b β) l

end HodgeAtoms

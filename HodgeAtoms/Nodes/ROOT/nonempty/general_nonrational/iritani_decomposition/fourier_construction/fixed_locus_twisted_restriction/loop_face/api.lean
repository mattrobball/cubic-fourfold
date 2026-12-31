module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_face
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_face
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_cell
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
open HodgeAtoms.DmSquare
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)
theorem bigJFixed_loop_leg_eq {N S Q Z Y T R : StackInGroupoids.{0}}
    {v : St N ⟶ St S} {p : St Q ⟶ St S} {w : St Z ⟶ St Y} {s : St T ⟶ St R}
    {n : St Z ⟶ St N} {b : St Y ⟶ St S} {r : St Q ⟶ St N} {t : St T ⟶ St Q}
    {j : St T ⟶ St Z} {φ : St R ⟶ St Y}
    (ρ : r ≫ v ≅ p ≫ 𝟙 _) (e : n ≫ v ≅ w ≫ b) (ν : t ≫ r ≅ j ≫ n)
    (c : j ≫ w ≅ s ≫ φ) : ∀ V x,
      cellAt (bigJFixed_loop_leg ρ e ν c).hom V x =
        cellAt ρ.inv V (fib[t,V].obj x) ≫ fib[v,V].map (cellAt ν.hom V x) ≫
        cellAt e.hom V (fib[j,V].obj x) ≫ fib[b,V].map (cellAt c.hom V x) := by
  intro V x
  unfold bigJFixed_loop_leg
  simp only [cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,
    Iso.symm_hom,Iso.trans_inv]
  erw [Category.id_comp,Category.id_comp,Category.id_comp,Category.comp_id]
  have h : cellAt ((ρ_ p).inv ≫ ρ.inv) V (fib[t,V].obj x) = cellAt ρ.inv V (fib[t,V].obj x) :=
    Category.id_comp _
  rw [h]
  rfl
end HodgeAtoms.Stack

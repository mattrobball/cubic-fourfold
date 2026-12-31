module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.over_of_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.fiberwise_equiv_two_cartesian_square
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem forgettingCone_squareOver
    {S : Scheme.{0}} {N M B C : StackOver S}
    (g : StackOver.Hom N M)
    (p : StackInGroupoids.Hom M.X B.X) (π : StackInGroupoids.Hom C.X B.X)
    (hp : Nonempty ((p ≫ B.toBase : M.X.toSchPseudofunctor ⟶
        (schemeStack S).toSchPseudofunctor) ≅ M.toBase))
    (hπ : Nonempty ((π ≫ B.toBase : C.X.toSchPseudofunctor ⟶
        (schemeStack S).toSchPseudofunctor) ≅ C.toBase))
    (k : N.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct p π)
    (hk : ∀ T : Scheme.{0}, (k.app ⟨op T⟩).toFunctor.IsEquivalence)
    (l : k ≫ TauCeti.Stack.twoFiberProduct.fst p π ≅ g.left) :
    ∃ (d : StackOver.Hom N C) (r : k ≫ TauCeti.Stack.twoFiberProduct.snd p π ≅ d.left)
      (e : (g.left ≫ p : N.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ d.left ≫ π),
      l.hom ▷ p ≫ e.hom =
        (α_ k (TauCeti.Stack.twoFiberProduct.fst p π) p).hom ≫
          k ◁ (twoFibreProductComm p π).hom ≫
          (α_ k (TauCeti.Stack.twoFiberProduct.snd p π) π).inv ≫ r.hom ▷ π ∧
      ∃ square : TwoCartesianSquare p π,
        square.apex = N.X.toSchPseudofunctor ∧ HEq square.fst g.left ∧
        HEq square.snd d.left ∧ HEq square.comm e := by
  obtain ⟨d₀, r, e, hcell, hs⟩ := fiberwiseEquiv_twoCartesianSquare
    (StackInGroupoids.isGroupoid_obj M.X) (StackInGroupoids.isGroupoid_obj B.X)
    (StackInGroupoids.isGroupoid_obj C.X) p π k (fun T => hk T.as.unop) g.left l
  obtain ⟨ep⟩ := hp
  obtain ⟨eπ⟩ := hπ
  let P : StackOver.Hom M B := Over.homMk (show M.X ⟶ B.X from p)
    (HodgeAtoms.hom_schemeStack_eq_of_iso (X := M.X) ep)
  let Q : StackOver.Hom C B := Over.homMk (show C.X ⟶ B.X from π)
    (HodgeAtoms.hom_schemeStack_eq_of_iso (X := C.X) eπ)
  let a : StackOver.Hom N B := Over.homMk (g.left ≫ P.left)
    ((Category.assoc (obj := StackInGroupoids) g.left P.left B.toBase).trans
      ((congrArg (fun z => g.left ≫ z) (Over.w P)).trans (Over.w g)))
  obtain ⟨d, hd⟩ := forgettingRightLeg_over (M := N) (B := B) (C := C) a Q d₀ e
  subst d₀
  exact ⟨d, r, e, hcell, hs⟩

end HodgeAtoms.Stack

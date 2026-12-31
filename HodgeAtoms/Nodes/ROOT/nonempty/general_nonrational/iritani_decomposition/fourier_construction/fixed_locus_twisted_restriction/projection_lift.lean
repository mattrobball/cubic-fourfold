module
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option quotPrecheck false
local notation "P[" G "," A "]" => (groupSchemeActionProduct G A).X
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X

set_option backward.isDefEq.respectTransparency false in
/-- Lift the comparison on the moduli projection while fixing the group
coordinate. The compatibility on the scheme base is automatic. -/
theorem bigJFixed_projection_lift {S : Scheme.{0}} (G : Over S) (M : StackOver S)
    {U W : StackInGroupoids.{0}} (w : StackInGroupoids.Hom U W)
    (k : StackInGroupoids.Hom U P[G,M]) (j : StackInGroupoids.Hom W P[G,M])
    (r : StackInGroupoids.Hom U M.X) (τ : StackInGroupoids.Hom W M.X)
    (c : Cell(U,M.X;w.vcomp τ,r))
    (jp : Cell(U,M.X;k.vcomp pr[G,M],r)) (ep : Cell(W,M.X;j.vcomp pr[G,M],τ))
    (h : k.vcomp (actFst (G := G) M.toBase) =
      (w.vcomp j).vcomp (actFst (G := G) M.toBase)) :
    ∃ α : Cell(U,P[G,M];k,w.vcomp j),
      jp = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) α (pr[G,M]) ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) w j (pr[G,M]) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c := by
  let b := Bicategory.associator (B := SchPseudofunctor.{0}) w j (pr[G,M]) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w ep ≪≫ c
  let d : Cell(U,schemeStack G.left;k.vcomp (actFst (G := G) M.toBase),
      (w.vcomp j).vcomp (actFst (G := G) M.toBase)) := eqToIso h
  let e := jp ≪≫ b.symm
  let p := (schemeOverStack G).toBase
  refine ⟨TauCeti.Stack.twoFiberProduct.isoMk p M.toBase (φ := k) (ψ := w.vcomp j)
    d e (schemeStack_twoCell_eq _ _ _ _ _), ?_⟩
  apply Iso.ext
  change jp.hom = TauCeti.Stack.twoFiberProduct.homMk p M.toBase (φ := k) (ψ := w.vcomp j)
    d.hom e.hom (schemeStack_twoCell_eq _ _ _ _ _) ▷ TauCeti.Stack.twoFiberProduct.snd p M.toBase ≫ b.hom
  erw [TauCeti.Stack.twoFiberProduct.homMk_whiskerRight_snd]
  rw [show e.hom = jp.hom ≫ b.inv from rfl, Category.assoc, b.inv_hom_id, Category.comp_id]
end HodgeAtoms.Stack

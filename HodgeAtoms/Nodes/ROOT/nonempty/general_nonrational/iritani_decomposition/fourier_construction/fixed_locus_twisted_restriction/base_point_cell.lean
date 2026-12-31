module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.action_product_cell
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open DmSquare

local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Use the given group point on the prestable base and lift the comparison
to its action product, preserving the specified projection on every fibre. -/
theorem bigJFixed_base_point_cell {S : Scheme.{0}} (G : Over S) (t : Over.mk (𝟙 S) ⟶ G)
    (B : StackOver S) {M T Q : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom M B.X) (p : StackInGroupoids.Hom T M)
    (r : StackInGroupoids.Hom T (groupSchemeActionProduct G B).X)
    (j : StackInGroupoids.Hom Q T) (τ : StackInGroupoids.Hom Q M)
    (f : StackInGroupoids.Hom Q B.X)
    (h : (j.vcomp r).vcomp (actFst (G := G) B.toBase) =
      f.vcomp (B.toBase.vcomp (schemeStackMap t.left)))
    (ep : Cell[Q,M;j.vcomp p,τ])
    (c : Cell[Q,B.X;τ.vcomp g,f.vcomp (Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor)])
    (cp : Cell[T,B.X;p.vcomp g,r.vcomp (groupSchemeActionProjectionPseudofunctor G B)]) :
    let P := groupSchemeActionProjectionPseudofunctor G B
    ∃ (i : StackInGroupoids.Hom B.X (groupSchemeActionProduct G B).X)
      (β : Cell[B.X,B.X;i.vcomp P,Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor])
      (b : Cell[Q,(groupSchemeActionProduct G B).X;j.vcomp r,f.vcomp i]),
      i.vcomp (actFst (G := G) B.toBase) = B.toBase.vcomp (schemeStackMap t.left) ∧
      ∀ V x, cellAt cp.hom V ((j.app V).toFunctor.obj x) ≫
        (P.app V).toFunctor.map (cellAt b.hom V x) ≫ cellAt β.hom V ((f.app V).toFunctor.obj x) =
        (g.app V).toFunctor.map (cellAt ep.hom V x) ≫ cellAt c.hom V x := by
  intro P
  obtain ⟨i,hi,hfst⟩ := bigJFixed_point_section B G t
  let β : Cell[B.X,B.X;i.vcomp P,Pseudofunctor.StrongTrans.id B.X.toSchPseudofunctor] :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := B.X.toSchPseudofunctor)
      (G := B.X.toSchPseudofunctor)) _ _ hi
  have hf : (j.vcomp r).vcomp (actFst (G := G) B.toBase) =
      (f.vcomp i).vcomp (actFst (G := G) B.toBase) := by
    exact h.trans ((congrArg (fun k => f.vcomp k) hfst.symm).trans
      (Category.assoc (obj := StackInGroupoids.{0}) f i (actFst (G := G) B.toBase)).symm)
  let d := Pseudofunctor.StrongTrans.associator j r P ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j cp.symm ≪≫
    (Pseudofunctor.StrongTrans.associator j p g).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ep g ≪≫ c ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f β.symm ≪≫
    (Pseudofunctor.StrongTrans.associator f i P).symm
  obtain ⟨b,hb⟩ := exists_actionProductCell G B (j.vcomp r) (f.vcomp i) hf d
  refine ⟨i, β, b, hfst, ?_⟩
  intro V x
  have cp₀ : cellAt cp.hom V ((j.app V).toFunctor.obj x) ≫
      cellAt cp.inv V ((j.app V).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun v => cellAt v V ((j.app V).toFunctor.obj x)) cp.hom_inv_id
  have hb₀ : cellAt β.inv V ((f.app V).toFunctor.obj x) ≫
      cellAt β.hom V ((f.app V).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun v => cellAt v V ((f.app V).toFunctor.obj x)) β.inv_hom_id
  erw [← cellAt_whiskerRightIso_hom b P V x, hb]
  simp only [d, cellAt_trans_hom, cellAt_whiskerLeftIso_hom, cellAt_whiskerRightIso_hom,
    Iso.symm_hom, cellAt_associator_inv]
  erw [cellAt_associator_hom j r P V x, cellAt_associator_inv f i P V x, Category.id_comp,
    Category.id_comp, Category.comp_id, Category.assoc, Category.assoc, Category.assoc,
    ← Category.assoc (cellAt cp.hom V _), cp₀, Category.id_comp, hb₀, Category.comp_id]
  rfl

end HodgeAtoms

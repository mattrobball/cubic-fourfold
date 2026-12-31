module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_paste
import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Normalize a Cartesian curve cell at a section by a prescribed
identification in the total space and retain the base comparison. -/
theorem bigJFixed_test_normalized_projection {A B C D : StackInGroupoids.{u}}
    {p : St[B] ⟶ St[D]} {l : St[C] ⟶ St[D]} {v : St[A] ⟶ St[B]} {s : St[A] ⟶ St[C]}
    {c : v ≫ p ≅ s ≫ l}
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p l v s c)
    (δ : St[C] ⟶ St[A]) (q : δ ≫ s ≅ 𝟙 _) (w : St[C] ⟶ St[B]) (η : δ ≫ v ≅ w) :
    ∃ d : v ≫ p ≅ s ≫ (w ≫ p),
      IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) p (w ≫ p) v s d ∧
      (∀ V x, cellAt d.hom V ((δ.app V).toFunctor.obj x) ≫
        ((w ≫ p).app V).toFunctor.map (cellAt q.hom V x) =
          (p.app V).toFunctor.map (cellAt η.hom V x)) ∧
      ∃ e : l ≅ w ≫ p, ∀ V x, cellAt d.hom V x =
        cellAt c.hom V x ≫ cellAt e.hom V ((s.app V).toFunctor.obj x) := by
  let e : l ≅ w ≫ p := (λ_ l).symm ≪≫ (q.symm ▷ᵢ l) ≪≫ (α_ δ s l) ≪≫
    (δ ◁ᵢ c.symm) ≪≫ (α_ δ v p).symm ≪≫ (η ▷ᵢ p)
  obtain ⟨d,hd,H⟩ := bigJFixed_test_bottom h e
  refine ⟨d,hd,(fun V x => ?_),e,H⟩
  erw [H,Category.assoc,← (e.hom.as.app V).toNatTrans.naturality (cellAt q.hom V x)]
  have hq : cellAt q.hom V x ≫ cellAt q.inv V x = 𝟙 _ := by
    exact congrArg (fun z => cellAt z V x) q.hom_inv_id
  have hc : cellAt c.hom V ((δ.app V).toFunctor.obj x) ≫
      cellAt c.inv V ((δ.app V).toFunctor.obj x) = 𝟙 _ := by
    exact congrArg (fun z => cellAt z V ((δ.app V).toFunctor.obj x)) c.hom_inv_id
  simp only [e,cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,
    Iso.symm_hom]
  erw [Category.id_comp, Category.id_comp, Category.id_comp,← Category.assoc ((l.app V).toFunctor.map (cellAt q.hom V x)),
    ← Functor.map_comp,hq,CategoryTheory.Functor.map_id,Category.id_comp,← Category.assoc,hc,Category.id_comp]
  rfl
end HodgeAtoms.Stack

module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.square_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.vertical_total
public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)
universe u
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Transport the unit along the chart square. On each object the comparison is
the inverse unit marking followed by the inverse chart cell. -/
theorem mixedChartTotalArrow {P Q X Z : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {v : P ⟶ Z} {f : Z ⟶ Q} {p : P ⟶ X} {k : X ⟶ Q}
    (γ : v ≫ f ≅ p ≫ k) {C D : Type*} [Category* C] [Category* D]
    (I : X.CoGrothendieck ⥤ C) (W : Q.CoGrothendieck ⥤ D) (Φ : C ⥤ D)
    (eK : map k ⋙ W ≅ I ⋙ Φ) :
    ∃ α : (map p ⋙ I) ⋙ Φ ≅ map v ⋙ map f ⋙ W, ∀ x,
      ∃ κ : W.obj ((map k).obj ((map p).obj x)) ⟶ W.obj ((map f).obj ((map v).obj x)),
        κ ≫ W.map (coGrothendieckCellComponent γ x) = 𝟙 _ ∧
        α.hom.app x = eK.inv.app ((map p).obj x) ≫ κ := by
  let θ : map v ⋙ map f ≅ map p ⋙ map k :=
    NatIso.ofComponents (fun x => asIso (coGrothendieckCellComponent γ x))
      (fun m => coGrothendieckCellComponent_naturality γ m)
  let ψ := Functor.isoWhiskerRight θ W
  refine ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (map p) eK.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ ψ.symm ≪≫ Functor.associator _ _ _, ?_⟩
  intro x
  refine ⟨ψ.inv.app x, ψ.inv_hom_id_app x, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app,
    Category.id_comp, Category.comp_id]
  rfl

/-- An isomorphism of diagrams over the underlying test schemes commutes
with their projection markings. -/
theorem mixedVerticalComparison {P : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B C : P.CoGrothendieck ⥤ Scheme.{u}}
    (i : B ≅ Pseudofunctor.CoGrothendieck.forget P)
    (j : C ≅ Pseudofunctor.CoGrothendieck.forget P) (a : B ≅ C) (x : P.CoGrothendieck) :
    a.hom.app x ≫ j.hom.app x = i.hom.app x := by
  have h : i.inv.app x ≫ a.hom.app x ≫ j.hom.app x = 𝟙 x.base :=
    forget_auto_trivial P (i.symm ≪≫ a ≪≫ j) x
  rw [← cancel_epi (i.inv.app x), h, i.inv_hom_id_app]
  rfl
end HodgeAtoms.Stack

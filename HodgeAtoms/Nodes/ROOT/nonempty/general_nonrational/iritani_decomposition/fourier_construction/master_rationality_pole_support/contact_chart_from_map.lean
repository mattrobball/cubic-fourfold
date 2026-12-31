module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry
theorem contact_chart_from_map {U V X : Scheme.{0}} {n : ℕ} (h : U = V)
    (Z : PointedPrestableFamily U n) (m : Z.total ⟶ X)
    (P : PointedPrestableFamily V n) (f : P.total ⟶ X) (hP : HEq P Z) (hf : HEq f m)
    {F : Scheme.{0}ᵒᵖ ⥤ Type} (b : F ⟶ yoneda.obj V) (t : Fin n → (yoneda.obj V ⟶ F))
    (i : yoneda.obj Z.total ≅ F)
    (hi : i.hom ≫ b = yoneda.map Z.toBase ≫ yoneda.map (eqToHom h))
    (ht : ∀ j, yoneda.map (Z.marking j) ≫ i.hom = yoneda.map (eqToHom h) ≫ t j) :
    ∃ e : F ≅ yoneda.obj P.total, e.hom ≫ yoneda.map P.toBase = b ∧
      (∀ j, yoneda.map (P.marking j) ≫ e.inv = t j) ∧
      ∀ {D : Scheme.{0}} (φ : D ⟶ P.total) (p : D ⟶ Z.total),
        yoneda.map φ ≫ e.inv = yoneda.map p ≫ i.hom → φ ≫ f = p ≫ m := by
  subst V
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hf
  simp only [eqToHom_refl, yoneda.map_id, Category.id_comp, Category.comp_id] at hi ht
  refine ⟨i.symm, ?_, ht, ?_⟩
  · rw [← hi, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · intro D φ p hp
    have e : φ = p := yoneda.map_injective ((cancel_mono i.hom).mp hp)
    rw [e]

end HodgeAtoms.Stack

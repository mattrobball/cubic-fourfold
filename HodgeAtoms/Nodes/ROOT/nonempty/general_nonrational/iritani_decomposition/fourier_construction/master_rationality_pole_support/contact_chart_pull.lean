module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry
theorem contact_chart_pull {U V : Scheme.{0}} {n : ℕ} (χ : U ≅ V)
    (Z : PointedPrestableFamily U n) (R : PointedPrestableFamily V n)
    {F : Scheme.{0}ᵒᵖ ⥤ Type} (b : F ⟶ yoneda.obj V)
    (i : yoneda.obj Z.total ≅ F) (l : F ≅ yoneda.obj R.total)
    (hi : i.hom ≫ b = yoneda.map Z.toBase ≫ yoneda.map χ.hom)
    (hl : l.hom ≫ yoneda.map R.toBase = b) :
    ∃ k : R.total ⟶ Z.total, k ≫ Z.toBase = R.toBase ≫ χ.inv ∧
      ∀ {G : Scheme.{0}ᵒᵖ ⥤ Type} {P Q : Scheme.{0}} (j : yoneda.obj P ≅ G)
        (e : G ≅ yoneda.obj Q) (a : F ⟶ G) (p : Z.total ⟶ P) (φ : R.total ⟶ Q),
        yoneda.map p ≫ j.hom = i.hom ≫ a →
        l.hom ≫ yoneda.map φ = a ≫ e.hom →
        yoneda.map φ ≫ e.inv = yoneda.map (k ≫ p) ≫ j.hom := by
  let k := yoneda.preimage (l.inv ≫ i.inv)
  have hk : yoneda.map k = l.inv ≫ i.inv := yoneda.map_preimage _
  refine ⟨k, ?_, ?_⟩
  · apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, hk]
    apply (cancel_mono (yoneda.map χ.hom)).mp
    simp only [Category.assoc, ← hi, Iso.inv_hom_id_assoc, ← hl, ← yoneda.map_comp χ.inv,
      Iso.inv_hom_id, yoneda.map_id, Category.comp_id]
  · intro G P Q j e a p φ hp hf
    rw [yoneda.map_comp, hk, Category.assoc, hp, Category.assoc, Iso.inv_hom_id_assoc]
    apply (cancel_epi l.hom).mp
    rw [← Category.assoc, hf, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack

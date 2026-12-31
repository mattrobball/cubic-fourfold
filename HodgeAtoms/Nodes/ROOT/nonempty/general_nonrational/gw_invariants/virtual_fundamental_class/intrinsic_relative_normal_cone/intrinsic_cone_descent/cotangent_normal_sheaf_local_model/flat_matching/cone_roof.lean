module
public import Mathlib.Algebra.Homology.Embedding.TruncGE
public import StacksFrontier.Homology.Injectives.Ext.SpectralSequenceIntoIndependence
public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

universe w u

theorem exists_mappingCone_truncation_roof {E : Type u} [Category.{w} E] [Abelian E]
    [HasDerivedCategory.{w} E] {X G Y K : CochainComplex E ℤ}
    (p : X ⟶ G) (v : X ⟶ Y) [QuasiIso p] :
    let φ := biprod.lift p v
    let H := CochainComplex.mappingCone φ
    let jY : Y ⟶ H := biprod.inr ≫ CochainComplex.mappingCone.inr φ
    ∀ jS : K ⟶ H.truncGE (-1), IsIso (DerivedCategory.Q.map jS) →
      ∃ c : DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj K,
        IsIso (DerivedCategory.Q.map jY) ∧
        c ≫ DerivedCategory.Q.map jS =
          DerivedCategory.Q.map jY ≫ DerivedCategory.Q.map (H.πTruncGE (-1)) := by
  intro φ H jY jS hi
  have h : QuasiIso jY := Stacks.Injectives.quasiIso_biprod_inr_comp_mappingCone_inr p v
  let r := DerivedCategory.Q.map jY ≫ DerivedCategory.Q.map (H.πTruncGE (-1))
  exact ⟨r ≫ inv (DerivedCategory.Q.map jS),
    (DerivedCategory.isIso_Q_map_iff_quasiIso E jY).2 h, by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

end HodgeAtoms.Stack

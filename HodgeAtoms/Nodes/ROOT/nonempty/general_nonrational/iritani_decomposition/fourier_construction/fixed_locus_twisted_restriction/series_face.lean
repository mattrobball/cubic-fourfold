module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_triangle

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack


/-- Under the chosen duality on sections, the marked transitivity
square identifies the middle arrow and transports relative equivariance. -/
theorem bigJFixed_series_face {C : Type*} [Category* C] {V W H S G T : C}
    (Θ : V ≅ W) (r : V ⟶ H) (b : H ⟶ S) (j : S ≅ T) (c : H ⟶ G) (t : G ⟶ T)
    (d : V ⟶ V) (u : W ⟶ W) (l : G ⟶ G)
    (ht : b ≫ j.hom = c ≫ t) (hu : d ≫ Θ.hom = Θ.hom ≫ u) :
    let ψ := Θ.inv ≫ r ≫ c
    (r ≫ b) ≫ j.hom = Θ.hom ≫ ψ ≫ t ∧
      (d ≫ r ≫ c = (r ≫ c) ≫ l → u ≫ ψ = ψ ≫ l) := by
  intro ψ
  constructor
  · unfold ψ
    rw [Category.assoc,ht,← Category.assoc Θ.hom, Iso.hom_inv_id_assoc,Category.assoc]
  · intro h
    apply (cancel_epi Θ.hom).mp
    unfold ψ
    rw [← Category.assoc,← hu,Category.assoc,Iso.hom_inv_id_assoc,h,
      ← Category.assoc Θ.hom,Iso.hom_inv_id_assoc]

end HodgeAtoms.Stack

module

public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone

public section
open CategoryTheory CochainComplex CochainComplex.HomComplex CochainComplex.mappingCone
namespace HodgeAtoms

/-- A correction through the connecting map and the target inclusion can be
absorbed into the homotopy of the original square. -/
theorem coneSpecialization_coneAdd {B : Type*} [Category* B] [Abelian B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
    {a : K ⟶ X} {b : L ⟶ Y} (H : Homotopy (f ≫ b) (a ≫ d)) (t : K⟦(1 : ℤ)⟧ ⟶ Y) :
    ∃ H' : Homotopy (f ≫ b) (a ≫ d), mapOfHomotopy H' =
      mapOfHomotopy H + (show mappingCone f ⟶ K⟦(1 : ℤ)⟧ from (triangle f).mor₃) ≫ t ≫ inr d := by
  let z := (inl f).comp (Cochain.ofHom ((show mappingCone f ⟶ K⟦(1 : ℤ)⟧ from (triangle f).mor₃) ≫ t)) (add_zero (-1))
  have hz : δ (-1) 0 z = 0 := by
    unfold z
    rw [δ_comp_zero_cochain _ _ _ (by decide), δ_inl, ← Cochain.ofHom_comp]
    simp
  let c := Cochain.equivHomotopy _ _ H
  have hc : Cochain.ofHom (f ≫ b) = δ (-1) 0 (c.val + z) + Cochain.ofHom (a ≫ d) := by
    rw [δ_add, hz, add_zero]
    exact c.property
  refine ⟨(Cochain.equivHomotopy _ _).symm ⟨_, hc⟩, ?_⟩
  ext n
  apply mappingCone.ext_from _ (n+1) n rfl
  · simp [Preadditive.comp_add, Preadditive.add_comp, Cochain.equivHomotopy, c,
      Cochain.ofHomotopy, z, add_assoc]
  · simp [Preadditive.comp_add]

end HodgeAtoms

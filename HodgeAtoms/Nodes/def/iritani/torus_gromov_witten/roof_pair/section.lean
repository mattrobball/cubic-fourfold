module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.descend

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

/-- Descend the second projection and the graph section through the mixed torsor. -/
theorem roofProductSection {S : Scheme.{u}} {G H U V B C W : Over S}
    [GrpObj G] [GrpObj H] [ModObj G U] [ModObj H V] [ModObj G (U ⊗ V)]
    {π : U ⟶ B} {ρ : V ⟶ C} {w : U ⊗ V ⟶ W}
    [IsFppfGTorsor (G := G) π] [IsFppfGTorsor (G := H) ρ]
    [IsFppfGTorsor (G := G) w]
    {p : G ⟶ H} {i : U ⟶ V} {j : B ⟶ C} {q : W ⟶ B}
    (hi : (p ⊗ₘ i) ≫ γ[H,V] = γ[G,U] ≫ i) (hj : i ≫ ρ = π ≫ j)
    (hq : w ≫ q = fst U V ≫ π)
    (ha : γ[G,U ⊗ V] = lift (G ◁ fst U V ≫ γ[G,U])
      (G ◁ snd U V ≫ p ▷ V ≫ γ[H,V])) :
    ∃ (r : W ⟶ C) (σ : B ⟶ W), snd U V ≫ ρ = w ≫ r ∧
      lift (𝟙 U) i ≫ w = π ≫ σ ∧ σ ≫ q = 𝟙 B ∧ σ ≫ r = j := by
  have hr : (p ⊗ₘ snd U V) ≫ γ[H,V] = γ[G,U ⊗ V] ≫ snd U V := by
    rw [ha, lift_snd, tensorHom_def'_assoc]
  obtain ⟨r,hr,-⟩ := torsor_map_of_equivariant (πU := w) (πV := ρ) hr
  have he : (𝟙 G ⊗ₘ lift (𝟙 U) i) ≫ γ[G,U ⊗ V] = γ[G,U] ≫ lift (𝟙 U) i := by
    rw [ha, id_tensorHom]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, ← whiskerLeft_comp_assoc, whiskerLeft_id,
        Category.id_comp, Category.comp_id]
    · rw [Category.assoc, lift_snd, ← whiskerLeft_comp_assoc, lift_snd,
        ← tensorHom_def'_assoc, hi, Category.assoc, lift_snd]
  obtain ⟨σ,hσ,-⟩ := torsor_map_of_equivariant (πU := π) (πV := w) he
  refine ⟨r,σ,hr,hσ,?_,?_⟩
  · obtain ⟨_,_,hu⟩ := torsor_map_of_equivariant (πU := π) (πV := π)
      (p := 𝟙 G) (i := 𝟙 U) (by simp)
    exact (hu (σ ≫ q) (by dsimp only; rw [← Category.assoc, ← hσ, Category.assoc, hq, lift_fst_assoc])).trans
      (hu (𝟙 B) (by simp)).symm
  · obtain ⟨_,_,hu⟩ := torsor_map_of_equivariant (πU := π) (πV := ρ) hi
    exact (hu (σ ≫ r) (by dsimp only; rw [← Category.assoc, ← hσ, Category.assoc, ← hr, lift_snd_assoc])).trans
      (hu j hj).symm

end HodgeAtoms.Stack

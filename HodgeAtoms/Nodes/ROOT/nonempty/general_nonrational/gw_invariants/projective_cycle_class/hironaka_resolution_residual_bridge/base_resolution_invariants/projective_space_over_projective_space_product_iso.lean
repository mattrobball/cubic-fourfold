module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public section

open CategoryTheory Limits AlgebraicGeometry ProjectiveSpace

namespace HodgeAtoms

@[blueprint "projective_space_over_projective_space_product_iso"]
theorem projectiveSpace_over_projectiveSpace_product_iso
    (Z : Scheme) (d m : ℕ) :
    ∃ e : ProjectiveSpace (Fin (d + 1)) (ProjectiveSpace (Fin (m + 1)) Z) ≅
        pullback (ProjectiveSpace.toBase (Fin (d + 1)) Z)
          (ProjectiveSpace.toBase (Fin (m + 1)) Z),
      e.hom ≫ pullback.fst (ProjectiveSpace.toBase (Fin (d + 1)) Z)
          (ProjectiveSpace.toBase (Fin (m + 1)) Z) ≫
          ProjectiveSpace.toBase (Fin (d + 1)) Z =
        ProjectiveSpace.toBase (Fin (d + 1)) (ProjectiveSpace (Fin (m + 1)) Z) ≫
          ProjectiveSpace.toBase (Fin (m + 1)) Z := by
  let g := ProjectiveSpace.toBase (Fin (m + 1)) Z
  let iso : pullback (ProjectiveSpace.toBase (Fin (d + 1)) Z) g ≅
      ProjectiveSpace (Fin (d + 1)) (ProjectiveSpace (Fin (m + 1)) Z) :=
    (Limits.pullbackSymmetry
        (Limits.pullback.fst (Limits.terminal.from Z) (Limits.terminal.from _)) g).trans
      ((Limits.pullbackRightPullbackFstIso
          (Limits.terminal.from Z) (Limits.terminal.from _) g).trans
        (Limits.pullback.congrHom (terminal.comp_from g) rfl))
  have hiso : iso.hom ≫ ProjectiveSpace.toBase (Fin (d + 1)) (ProjectiveSpace (Fin (m + 1)) Z) =
      pullback.snd (ProjectiveSpace.toBase (Fin (d + 1)) Z) g := by
    change ((Limits.pullbackSymmetry
        (Limits.pullback.fst (Limits.terminal.from Z) (Limits.terminal.from _)) g).hom ≫
      (Limits.pullbackRightPullbackFstIso (Limits.terminal.from Z) (Limits.terminal.from _) g).hom ≫
      (Limits.pullback.congrHom (terminal.comp_from g) rfl).hom) ≫
        Limits.pullback.fst (Limits.terminal.from (ProjectiveSpace (Fin (m + 1)) Z))
          (Limits.terminal.from _) =
      Limits.pullback.snd
        (Limits.pullback.fst (Limits.terminal.from Z) (Limits.terminal.from _)) g
    simp only [Category.assoc, Limits.pullback.congrHom_hom,
      Limits.pullback.map, Limits.pullback.lift_fst, Category.comp_id,
      Limits.pullbackRightPullbackFstIso_hom_fst, Limits.pullbackSymmetry_hom_comp_fst]
  refine ⟨iso.symm, ?_⟩
  rw [pullback.condition, ← hiso]
  simp only [Iso.symm_hom, Iso.inv_hom_id_assoc, Category.assoc]

end HodgeAtoms

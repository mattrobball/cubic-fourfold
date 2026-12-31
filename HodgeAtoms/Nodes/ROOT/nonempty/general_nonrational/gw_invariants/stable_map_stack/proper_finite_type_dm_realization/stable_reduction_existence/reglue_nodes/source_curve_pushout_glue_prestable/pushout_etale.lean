module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Pushout.InducedSmooth

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- The map of pushouts induced by two étale maps compatible with the closed immersions is
étale (Stacks Project, Tag 0CYY). -/
theorem A1 {Z X Y Z' X' Y' : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {i' : Z' ⟶ X'}
    {j' : Z' ⟶ Y'} {h : Z' ⟶ Z} {f : X' ⟶ X} {g : Y' ⟶ Y}
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion i'] [IsClosedImmersion j']
    [Etale f] [Etale g] (hX : IsPullback i' h f i) (hY : IsPullback j' h g j)
    (w : i' ≫ f ≫ pushout.inl i j = j' ≫ g ≫ pushout.inr i j) :
    Etale (pushout.desc (f ≫ pushout.inl i j) (g ≫ pushout.inr i j) w) := by
  let σ : Stacks.AlgebraicGeometry.CompatiblePushoutMorphismSituation.{u} :=
    { Z := Z
      X := X
      Y := Y
      X' := X'
      Y' := Y'
      i := i
      j := j
      f := f
      g := g
      φ := hX.isoPullback.symm ≪≫ hY.isoPullback
      φ_over := by
        simp [Iso.trans_hom, Iso.symm_hom, IsPullback.isoPullback_hom_snd,
          IsPullback.isoPullback_inv_snd] }
  have hσ : Etale σ.induced :=
    (Stacks.AlgebraicGeometry.etale_induced_iff σ).mpr ⟨‹Etale f›, ‹Etale g›⟩
  have e1 : hX.isoPullback.hom ≫ σ.toX' = i' ≫ 𝟙 X' := by
    simp [σ, Stacks.AlgebraicGeometry.CompatiblePushoutMorphismSituation.toX',
      IsPullback.isoPullback_hom_fst]
  have e2 : hX.isoPullback.hom ≫ σ.toY' = j' ≫ 𝟙 Y' := by
    simp [σ, Stacks.AlgebraicGeometry.CompatiblePushoutMorphismSituation.toY',
      IsPullback.isoPullback_hom_fst, Iso.hom_inv_id_assoc]
  let ε : pushout i' j' ⟶ σ.sourcePushout :=
    pushout.map i' j' σ.toX' σ.toY' (𝟙 X') (𝟙 Y') hX.isoPullback.hom e1 e2
  have hε : IsIso ε := by
    dsimp [ε]
    infer_instance
  have key : ε ≫ σ.induced =
      pushout.desc (f ≫ pushout.inl i j) (g ≫ pushout.inr i j) w := by
    apply pushout.hom_ext
    · rw [← Category.assoc]
      conv_lhs => rw [show ε = pushout.desc (𝟙 X' ≫ pushout.inl σ.toX' σ.toY')
        (𝟙 Y' ≫ pushout.inr σ.toX' σ.toY') _ from rfl]
      rw [pushout.inl_desc]
      simp only [Category.id_comp]
      rw [Stacks.AlgebraicGeometry.CompatiblePushoutMorphismSituation.inl_comp_induced σ]
      exact (pushout.inl_desc _ _ _).symm
    · rw [← Category.assoc]
      conv_lhs => rw [show ε = pushout.desc (𝟙 X' ≫ pushout.inl σ.toX' σ.toY')
        (𝟙 Y' ≫ pushout.inr σ.toX' σ.toY') _ from rfl]
      rw [pushout.inr_desc]
      simp only [Category.id_comp]
      rw [Stacks.AlgebraicGeometry.CompatiblePushoutMorphismSituation.inr_comp_induced σ]
      exact (pushout.inr_desc _ _ _).symm
  rw [← key]
  infer_instance

end HodgeAtoms.Stack


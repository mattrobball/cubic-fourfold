module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api

public section
namespace HodgeAtoms
open CategoryTheory DerivedCategory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Factor a descended map on the original presentation after composing
with the comparison on a common refinement. -/
theorem bigJFixed_middle_refine {W X A C D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hX : IsDeligneMumford X)
    (hA : IsAlgebraicStack A) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St A} {u : St D ⟶ St A} {c : St C ⟶ St X} {h : St C ⟶ St D}
    {η : c ≫ p ≅ h ≫ u}
    (hc : IsTwoCartesianWithCell p u c h η) (g : St W ⟶ St C)
    {P : RelativeDmCotangentPresentation p} {R : RelativeDmCotangentPresentation h}
    {L T : RelativeDmCotangentPresentation (g ≫ h)}
    (H : RelativeDmCotangentPresentationMap P R c u η)
    (I : RelativeDmCotangentPresentationMap R T g (𝟙 _)
      (Iso.refl (g ≫ h) ≪≫ (ρ_ (g ≫ h)).symm))
    (J : RelativeDmCotangentPresentationMap L T (𝟙 _) (𝟙 _)
      ((λ_ (g ≫ h)) ≪≫ (ρ_ (g ≫ h)).symm)) :
    let e := (α_ g c p) ≪≫ Bicategory.whiskerLeftIso g η ≪≫ (α_ g h u).symm
    let α := (RelativeDmCotangentDescent hX hW hA hD p (g ≫ h) (g ≫ c) u e P L).val
    let B := I.cotangentPullbackToDm hC hW hD hD
    let r := (dmDerivedPullbackIdentityIso W hW).inv.app (L.cotangentObject hW hD)
    ∃ i : _ ⟶ B.1, i ≫ B.2 = α ≫ r ≫ J.cotangentMap hW hW hD hD ∧
      IsIso ((homologyFunctor _ 0).map i) ∧ Epi ((homologyFunctor _ (-1)).map i) := by
  intro e α B r
  obtain ⟨i,hi,hi₀,hi₁⟩ := bigJFixed_middle_factor hX hC hW hA hD hD H I hc
  refine ⟨i,hi.trans ?_,hi₀,hi₁⟩
  let e' := (α_ g c p) ≪≫ Bicategory.whiskerLeftIso g η ≪≫ (α_ g h u).symm ≪≫
    Bicategory.whiskerRightIso (Iso.refl (g ≫ h) ≪≫ (ρ_ (g ≫ h)).symm) u ≪≫
    (α_ (g ≫ h) (𝟙 (St D)) u)
  have compat : e' ≪≫ Bicategory.whiskerLeftIso (g ≫ h) (λ_ u) = e := by
    apply Iso.ext
    ext Z z
    simp [e',e]
  have ref := relativeDmCotangentDescent_refinement (g ≫ c) (𝟙 _ ≫ u) e' P L hX hW hA hD T (I.comp H) J
  rw [relativeDmCotangentDescent_val_congr_bottom (g ≫ c) (𝟙 _ ≫ u) e' P L hX hW hA hD compat] at ref
  exact ref.symm

end HodgeAtoms

module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The action of a loop on relative cotangents commutes with change of
base when the loop on the composite is obtained by whiskering. -/
theorem bigJFixed_loop_change {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (q : St X ⟶ St D) (γ : St D ⟶ St C) (η : q ≅ q)
    (G : RelativeDmCotangentPresentation (q ≫ γ)) (R : RelativeDmCotangentPresentation q)
    (u : RelativeDmCotangentPresentationMap G R (𝟙 (St X)) γ (λ_ (q ≫ γ))) :
    let i := dmDerivedPullbackIdentityIso X hX
    let t := (λ_ (q ≫ γ)) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ (q ≫ γ)).symm
    let e := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let B := i.inv.app (G.cotangentObject hX hC) ≫
      (RelativeDmCotangentDescent hX hX hC hC _ _ (𝟙 _) (𝟙 _) t G G).val
    let A := i.inv.app (R.cotangentObject hX hD) ≫
      (RelativeDmCotangentDescent hX hX hD hD _ _ (𝟙 _) (𝟙 _) e R R).val
    let d := relativeDmCotangentChangeBaseMap γ _ u hX hD hC
    B ≫ d = d ≫ A := by
  intro i t e B A d
  let a := λ_ (q ≫ γ)
  let j := 𝟙 (St X)
  let θ := Iso.refl (j ≫ j)
  let β := (λ_ γ) ≪≫ (ρ_ γ).symm
  have hc := relativeDmCotangentDescent_comp_eq_comp hX hX hX hX hC hD hC hD
    (f := q ≫ γ) (f₁ := q) (f₂ := q ≫ γ) (f₃ := q)
    (g₁ := j) (h₁ := γ) (k₁ := j) (l₁ := 𝟙 _)
    (g₂ := j) (h₂ := 𝟙 _) (k₂ := j) (l₂ := γ)
    (e₁ := a) (e₁' := e) (e₂ := t) (e₂' := a)
    θ β (by
      apply Iso.ext
      simp only [θ, j, β, a, t, e, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory) G R G R
  unfold θ at hc
  rw [dmEtaleDerivedTwoMorphism_refl_app,Category.id_comp] at hc
  have he := (cancel_epi ((dmDerivedPullbackCompIso j j hX hX hX).hom.app
    (G.cotangentObject hX hC))).mp hc
  unfold B A d
  rw [relativeDmCotangentChangeBaseMap_eq_descent]
  simp only [Category.assoc]
  have h₁ := i.inv.naturality (RelativeDmCotangentDescent hX hX hC hC _ _ (𝟙 _) (𝟙 _) t G G).val
  have h₂ := i.inv.naturality (RelativeDmCotangentDescent hX hX hC hD _ _ (𝟙 _) γ a G R).val
  simp only [Functor.id_map] at h₁ h₂
  rw [reassoc_of% h₁,reassoc_of% h₂]
  exact congrArg (fun f => i.inv.app _ ≫ i.inv.app _ ≫ f) he.symm

end HodgeAtoms.Stack

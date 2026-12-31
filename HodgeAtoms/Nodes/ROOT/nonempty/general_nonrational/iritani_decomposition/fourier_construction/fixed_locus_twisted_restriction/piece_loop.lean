module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasting
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.pasted_cell
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.transfer
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Restrict first over the original base, then change base along the given cell. -/
theorem bigJFixed_piece_loop_factor {M X C D : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hX : IsDeligneMumford X)
    (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St M ⟶ St C} {q : St X ⟶ St D} {g : St X ⟶ St M} {γ : St D ⟶ St C}
    (d : g ≫ p ≅ q ≫ γ)
    (P : RelativeDmCotangentPresentation p)
    (G : RelativeDmCotangentPresentation (g ≫ p)) (R : RelativeDmCotangentPresentation q) :
    (RelativeDmCotangentDescent hM hX hC hD p q g γ d P R).val =
      (RelativeDmCotangentDescent hM hX hC hC p (g ≫ p) g (𝟙 _) ((ρ_ (g ≫ p)).symm) P G).val ≫
        bigJFixed_loop_map hX hC hD γ ((λ_ (g ≫ p)) ≪≫ d) G R := by
  let i := dmDerivedPullbackIdentityIso X hX
  let t := (ρ_ (g ≫ p)).symm
  let e := (λ_ q) ≪≫ (ρ_ q).symm
  let a := (λ_ (g ≫ p)) ≪≫ d
  let j := 𝟙 (St X)
  let θ := Iso.refl (j ≫ g)
  let β := (λ_ γ) ≪≫ (ρ_ γ).symm
  have hc := relativeDmCotangentDescent_comp_eq_comp hM hX hX hX hC hD hC hD
    (f := p) (f₁ := q) (f₂ := g ≫ p) (f₃ := q)
    (g₁ := g) (h₁ := γ) (k₁ := j) (l₁ := 𝟙 _)
    (g₂ := g) (h₂ := 𝟙 _) (k₂ := j) (l₂ := γ)
    (e₁ := d) (e₁' := e) (e₂ := t) (e₂' := a)
    θ β (by
      apply Iso.ext
      simp only [θ, j, β, a, t, e, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
        whiskerRightIso_hom, whiskerLeftIso_hom]
      bicategory) P R G R
  unfold θ at hc
  rw [dmEtaleDerivedTwoMorphism_refl_app,Category.id_comp] at hc
  have he := (cancel_epi ((dmDerivedPullbackCompIso g j hM hX hX).hom.app
    (P.cotangentObject hM hC))).mp hc
  have hid : (RelativeDmCotangentDescent hX hX hD hD q q j (𝟙 _) e R R).val =
      i.hom.app (R.cotangentObject hX hD) := by
    have e0 := (HodgeAtoms.vcomp_id_eq_id_vcomp q).symm
    unfold e
    rw [unitors_eqToIso q e0]
    exact relativeDmCotangentDescent_id_eqToIso hX hD e0 R
  rw [hid] at he
  rw [bigJFixed_loop_map_eq]
  have h₁ := i.inv.naturality (RelativeDmCotangentDescent hM hX hC hC p (g ≫ p) g (𝟙 _) t P G).val
  have h₂ := i.inv.naturality (RelativeDmCotangentDescent hM hX hC hD p q g γ d P R).val
  simp only [Functor.id_map] at h₁ h₂
  have H := congrArg (fun f => i.inv.app _ ≫ f) he
  erw [← reassoc_of% h₁, ← reassoc_of% h₂, Iso.inv_hom_id_app, Category.comp_id] at H
  exact H


/-- Intertwined loops induce commuting cotangent comparisons over the two bases. -/
theorem bigJFixed_piece_loop_comm {Q B D : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    {f : St Q ⟶ St B} {q : St Q ⟶ St D} {γ : St D ⟶ St B}
    (d : f ≅ q ≫ γ) (η : q ≅ q) (v : f ≅ f)
    (h : d ≪≫ whiskerRightIso η γ = v ≪≫ d)
    (G : RelativeDmCotangentPresentation f) (R : RelativeDmCotangentPresentation q) :
    bigJFixed_loop_map hQ hB hB (𝟙 _) ((λ_ f) ≪≫ v ≪≫ (ρ_ f).symm) G G ≫
      bigJFixed_loop_map hQ hB hD γ ((λ_ f) ≪≫ d) G R =
    bigJFixed_loop_map hQ hB hD γ ((λ_ f) ≪≫ d) G R ≫
      bigJFixed_loop_map hQ hD hD (𝟙 _) ((λ_ q) ≪≫ η ≪≫ (ρ_ q).symm) R R := by
  refine bigJFixed_loop_square hQ hB hB hD hD _ _ _ _ ((ρ_ γ) ≪≫ (λ_ γ).symm) ?_ G G R R
  apply Iso.ext
  have he := congrArg Iso.hom h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at he ⊢
  calc
    _ = (λ_ f).hom ≫ (d.hom ≫ η.hom ▷ γ) ≫ q ◁ (λ_ γ).inv := by bicategory
    _ = _ := by rw [he]; bicategory

end HodgeAtoms.Stack

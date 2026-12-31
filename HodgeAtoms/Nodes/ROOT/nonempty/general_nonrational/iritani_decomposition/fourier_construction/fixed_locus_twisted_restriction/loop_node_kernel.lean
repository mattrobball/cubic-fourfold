module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_triangle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_mono
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pretriangulated DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
/-- Factorization through the chart cotangent descends to the node locus. -/
theorem bigJFixed_loop_node_factor {N X S Q : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hX : IsDeligneMumford X) (hQ : IsDeligneMumford Q)
    (hS : IsAlgebraicStack S) (v : St N ⟶ St S)
    (n : St X ⟶ St N) (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (z : St Q ⟶ St X) (E : RelativeDmCotangentPresentation v)
    (P : RelativeDmCotangentPresentation (n ≫ v)) (B : RelativeDmCotangentPresentation ((z ≫ n) ≫ v))
    {K : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (St Q))))} (k : K ⟶ B.cotangentObject hQ hS)
    (hr : ∃ r, k = r ≫ (RelativeDmCotangentDescent hX hQ hS hS (n ≫ v) ((z ≫ n) ≫ v)
      z (𝟙 _) ((α_ z n v).symm ≪≫ (ρ_ _).symm) P B).val) :
    ∃ r, k = r ≫ (RelativeDmCotangentDescent hN hQ hS hS v ((z ≫ n) ≫ v) (z ≫ n) (𝟙 _)
      (ρ_ ((z ≫ n) ≫ v)).symm E B).val := by
  obtain ⟨r,hr⟩ := hr
  have hi := relativeDmCotangent_etale_isIso hN hX hS v n hn E P
  let L := (dmDerivedPullbackCompIso n z hN hX hQ).app (E.cotangentObject hN hS) ≪≫
    (dmStackDerivedPullback z hX hQ).mapIso (@asIso _ _ _ _ _ hi)
  refine ⟨r ≫ L.inv, ?_⟩
  have hc := relativeDmCotangentDescent_comp hN hX hQ hS hS hS (e := (ρ_ (n ≫ v)).symm)
    (e' := (α_ z n v).symm ≪≫ (ρ_ _).symm) E P B
  have hd := relativeDmCotangentDescent_val_congr_bottom (z ≫ n) (𝟙 _) (ρ_ ((z ≫ n) ≫ v)).symm E B
    hN hQ hS hS (β := (λ_ (𝟙 (St S))).symm)
    (e' := (α_ z n v) ≪≫ whiskerLeftIso z (ρ_ (n ≫ v)).symm ≪≫
      (α_ z (n ≫ v) (𝟙 _)).symm ≪≫ whiskerRightIso ((α_ z n v).symm ≪≫ (ρ_ _).symm) (𝟙 _) ≪≫
      α_ ((z ≫ n) ≫ v) (𝟙 _) (𝟙 _)) (by apply Iso.ext; simp only [Iso.trans_hom,
        Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,comp_whiskerRight]; bicategory)
  rw [hd,hc,Category.assoc]
  rw [hr, ← Category.assoc ((dmDerivedPullbackCompIso n z hN hX hQ).hom.app _)]
  exact (congrArg (fun x => r ≫ x) (L.inv_hom_id_assoc _)).symm

/-- On a smooth chart the image of the conormal factors through the pulled
chart cotangent. Thus the loop scalar can be tested on that image. -/
theorem bigJFixed_loop_node_kernel {N X S D C Q : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hQ : IsDeligneMumford Q) (hX : IsDeligneMumford X) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack S) (hC : IsAlgebraicStack C)
    {v : St N ⟶ St S} {n : St X ⟶ St N} {p : St X ⟶ St D} {γ : St D ⟶ St C} {h : St S ⟶ St C}
    (e : p ≫ γ ≅ (n ≫ v) ≫ h) (hs : IsRepresentableWith (HoldsViaSome @Smooth) h)
    {q : St Q ⟶ St D} (z : St Q ⟶ St X) (c : z ≫ p ≅ q)
    (G : RelativeDmCotangentPresentation (q ≫ γ)) (R : RelativeDmCotangentPresentation q)
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (E : RelativeDmCotangentPresentation v)
    (P : RelativeDmCotangentPresentation (n ≫ v))
    (u : RelativeDmCotangentPresentationMap G R (𝟙 (St Q)) γ (λ_ (q ≫ γ)))
    {K : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (St Q))))}
    (k : K ⟶ G.cotangentObject hQ hC) (δ : R.cotangentObject hQ hD ⟶ K⟦(1 : ℤ)⟧)
    (W : Triangle.mk k (relativeDmCotangentChangeBaseMap γ _ u hQ hD hC) δ ∈ distTriang _) :
    let H := homologyFunctor (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (St Q)))) (-1)
    let b := (λ_ (q ≫ γ)) ≪≫ whiskerRightIso c.symm γ ≪≫ (α_ z p γ) ≪≫
      whiskerLeftIso z e ≪≫ (α_ z (n ≫ v) h).symm ≪≫ whiskerRightIso (α_ z n v).symm h
    ∃ B : RelativeDmCotangentPresentation ((z ≫ n) ≫ v),
      let f := bigJFixed_loop_map hQ hC hS h b G B
      let l := (RelativeDmCotangentDescent hN hQ hS hS v ((z ≫ n) ≫ v) (z ≫ n) (𝟙 _)
        (ρ_ _).symm E B).val
      Mono (H.map f) ∧ ∃ r, k ≫ f = r ≫ l := by
  intro H b
  obtain ⟨B,I,j,Z⟩ := bigJFixed_loop_triangle hQ hX hS z (α_ z n v).symm P
  refine ⟨B, ?_, ?_⟩
  · rw [bigJFixed_loop_map_eq]
    exact verticalRelativeCotangentMono hQ hC hS h b G B hs
  rw [relativeDmCotangentChangeBaseMap_eq_descent] at W
  let a := (λ_ q) ≪≫ c.symm
  let t := (λ_ ((z ≫ n) ≫ v)) ≪≫ (α_ z n v)
  have hc := bigJFixed_loop_square hQ hC hD hS hX.isAlgebraicStack
    (λ_ (q ≫ γ)) a b t e (by
      apply Iso.ext
      simp only [a,b,t,Iso.trans_hom,Iso.symm_hom,Iso.symm_inv,whiskerRightIso_hom,
        whiskerLeftIso_hom,comp_whiskerRight]
      bicategory) G R B I
  rw [bigJFixed_loop_map_eq hQ hC hD, bigJFixed_loop_map_eq hQ hS hX.isAlgebraicStack] at hc
  exact bigJFixed_loop_node_factor hN hX hQ hS v n hn z E P B _
    (bigJFixed_loop_image W Z _ _ hc.symm)

end HodgeAtoms.Stack

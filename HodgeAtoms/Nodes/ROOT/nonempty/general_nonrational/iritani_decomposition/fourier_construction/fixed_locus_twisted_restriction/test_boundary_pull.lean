module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

open Bicategory

/-- Pulling a projection comparison back by the diagonal gives the
specified comparison with a single pullback isomorphism for all bases. -/
theorem bigJFixed_test_boundary_pull {Q W : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hW : IsDeligneMumford W)
    (x : St W ⟶ St Q) (δ : St Q ⟶ St W) (θ : δ ≫ x ≅ 𝟙 _ ≫ 𝟙 _) :
    let F := dmStackDerivedPullback x hQ hW
    let H := dmStackDerivedPullback δ hW hQ
    ∃ i : F ⋙ H ≅ 𝟭 _,
    ∀ {A D : StackInGroupoids.{0}}
    (hA : IsAlgebraicStack A) (hD : IsAlgebraicStack D)
    (u : St D ⟶ St A)
    (p : St Q ⟶ St A) (m : St W ⟶ St D) (k : St Q ⟶ St D)
    (a : x ≫ p ≅ m ≫ u) (c : δ ≫ m ≅ k ≫ 𝟙 _) (e : 𝟙 _ ≫ p ≅ k ≫ u)
    (β : 𝟙 _ ≫ u ≅ u ≫ 𝟙 _)
    (_hc : whiskerRightIso θ p ≪≫ (α_ (𝟙 (St Q)) (𝟙 (St Q)) p ≪≫
        whiskerLeftIso (𝟙 (St Q)) (λ_ p ≪≫ (ρ_ p).symm) ≪≫
        (α_ (𝟙 (St Q)) p (𝟙 (St A))).symm ≪≫ whiskerRightIso e (𝟙 (St A)) ≪≫
        α_ k u (𝟙 (St A))) =
      (α_ δ x p ≪≫ whiskerLeftIso δ a ≪≫ (α_ δ m u).symm ≪≫
        whiskerRightIso c u ≪≫ α_ k (𝟙 (St D)) u) ≪≫ whiskerLeftIso k β)
    (P : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation m)
    (L : RelativeDmCotangentPresentation k),
      H.map (RelativeDmCotangentDescent hQ hW hA hD p m x u a P R).val ≫
        (RelativeDmCotangentDescent hW hQ hD hD m k δ (𝟙 _) c R L).val =
      i.hom.app (P.cotangentObject hQ hA) ≫ bigJFixed_loop_map hQ hA hD u e P L := by
  intro F H
  let j := 𝟙 (St Q)
  let v := dmDerivedPullbackIdentityIso Q hQ
  let B := dmStackDerivedPullback j hQ hQ
  let i := (dmDerivedPullbackCompIso x δ hQ hW hQ).symm ≪≫ dmEtaleDerivedTwoMorphism hQ hQ θ ≪≫
    dmDerivedPullbackCompIso j j hQ hQ hQ ≪≫ Functor.isoWhiskerRight v B ≪≫ B.leftUnitor ≪≫ v
  refine ⟨i,?_⟩
  intro A D hA hD u p m k a c e β hc P R L
  let t := (λ_ p) ≪≫ (ρ_ p).symm
  have h := relativeDmCotangentDescent_comp_eq_comp hQ hW hQ hQ hA hD hA hD
    (e₁ := a) (e₁' := c) (e₂ := t) (e₂' := e) θ β hc P R P L
  have h₀ := (relativeDmCotangent_pasting hQ hQ hQ hA hA hA j (𝟙 _) j (𝟙 _) t t P P P).1
  rw [bigJFixed_loop_map_eq, ← Category.assoc, show i.hom.app _ ≫ v.inv.app _ = _ from
    (show i.hom.app (P.cotangentObject hQ hA) ≫ v.inv.app _ =
      (dmDerivedPullbackCompIso x δ hQ hW hQ).inv.app _ ≫
      (dmEtaleDerivedTwoMorphism hQ hQ θ).hom.app _ ≫
      (dmDerivedPullbackCompIso j j hQ hQ hQ).hom.app _ ≫ B.map (v.hom.app _) by
        simp [i,B,j]
        apply (cancel_mono (v.hom.app (P.cotangentObject hQ hA))).mp
        exact (v.hom.naturality (v.hom.app _)).symm)]
  rw [Category.assoc, Category.assoc, Category.assoc]
  apply (cancel_epi ((dmDerivedPullbackCompIso x δ hQ hW hQ).hom.app (P.cotangentObject hQ hA))).mp
  rw [Iso.hom_inv_id_app_assoc]
  rw [h₀] at h
  exact h
end HodgeAtoms.Stack


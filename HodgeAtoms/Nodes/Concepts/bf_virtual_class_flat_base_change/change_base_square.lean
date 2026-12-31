module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackRightUnit
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.cotangent_square_algebra
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

section Cells

variable {𝓑 : Type*} [Bicategory 𝓑] {X' X B B' : 𝓑}

/-- Restrict to `X'` a 2-isomorphism of `q : X ⟶ B` with the composite of `p : X ⟶ B'` and `r : B' ⟶ B`. -/
abbrev restrictBaseCell (g : X' ⟶ X) (q : X ⟶ B) (p : X ⟶ B') (r : B' ⟶ B) (a : 𝟙 X ≫ q ≅ p ≫ r) :
    𝟙 X' ≫ g ≫ q ≅ (g ≫ p) ≫ r :=
  λ_ (g ≫ q) ≪≫ Bicategory.whiskerLeftIso g ((λ_ q).symm ≪≫ a) ≪≫ (α_ g p r).symm

/-- The two ways of pasting the restricted 2-isomorphism agree. -/
theorem restrictBaseCell_paste (g : X' ⟶ X) (q : X ⟶ B) (p : X ⟶ B') (r : B' ⟶ B) (a : 𝟙 X ≫ q ≅ p ≫ r) :
    Bicategory.whiskerRightIso (ρ_ g ≪≫ (λ_ g).symm) q ≪≫
        (α_ (𝟙 X') g q ≪≫ Bicategory.whiskerLeftIso (𝟙 X') (ρ_ (g ≫ q)).symm ≪≫
          (α_ (𝟙 X') (g ≫ q) (𝟙 B)).symm ≪≫ Bicategory.whiskerRightIso (restrictBaseCell g q p r a) (𝟙 B) ≪≫
          α_ (g ≫ p) r (𝟙 B)) =
      (α_ g (𝟙 X) q ≪≫ Bicategory.whiskerLeftIso g a ≪≫ (α_ g p r).symm ≪≫
          Bicategory.whiskerRightIso (ρ_ (g ≫ p)).symm r ≪≫ α_ (g ≫ p) (𝟙 B') r) ≪≫
        Bicategory.whiskerLeftIso (g ≫ p) (λ_ r ≪≫ (ρ_ r).symm) := by
  ext
  simp only [restrictBaseCell, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom]
  bicategory

end Cells

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Let `q : X ⟶ B` factor through `r : B' ⟶ B` as `p : X ⟶ B'` followed by `r`, and let `g : X' ⟶ X` be a map. The cotangent
map from `q` to `p` and that from `g ≫ q` to `g ≫ p` form a commutative square with the pull-back
maps along `g`. -/
theorem relativeDmCotangentDescent_changeBase_square
    {X X' B B' : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B')
    (q : St X ⟶ St B) (p : St X ⟶ St B') (r : St B' ⟶ St B) (a : (𝟙 (St X)) ≫ q ≅ p ≫ r) (g : St X' ⟶ St X)
    (A : RelativeDmCotangentPresentation q) (A' : RelativeDmCotangentPresentation p)
    (T : RelativeDmCotangentPresentation (g ≫ q)) (T' : RelativeDmCotangentPresentation (g ≫ p)) :
    (dmStackDerivedPullback g hX hX').map
        ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hB) ≫
          (RelativeDmCotangentDescent hX hX hB hB' q p (𝟙 (St X)) r a A A').val) ≫
        (RelativeDmCotangentDescent hX hX' hB' hB' p (g ≫ p) g (𝟙 (St B'))
          (Bicategory.rightUnitor (a := St X') (b := St B') (g ≫ p)).symm A' T').val =
      (RelativeDmCotangentDescent hX hX' hB hB q (g ≫ q) g (𝟙 (St B))
          (Bicategory.rightUnitor (a := St X') (b := St B) (g ≫ q)).symm A T).val ≫
        (dmDerivedPullbackIdentityIso X' hX').inv.app (T.cotangentObject hX' hB) ≫
          (RelativeDmCotangentDescent hX' hX' hB hB' (g ≫ q) (g ≫ p) (𝟙 (St X')) r
            (restrictBaseCell g q p r a) T T').val := by
  let K₁ := A.cotangentObject hX hB
  let uX := dmDerivedPullbackIdentityIso X hX
  let uX' := dmDerivedPullbackIdentityIso X' hX'
  let Lg := dmStackDerivedPullback g hX hX'
  let θ : g ≫ 𝟙 (St X) ≅ 𝟙 (St X') ≫ g := Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm
  let θ₂ : 𝟙 (St X') ≫ g ≅ g ≫ 𝟙 (St X) := Bicategory.leftUnitor g ≪≫ (Bicategory.rightUnitor g).symm
  have h₁ := relativeDmCotangentDescent_comp_eq_comp hX hX hX' hX' hB hB' hB hB'
      (f := q) (f₁ := p) (f₂ := g ≫ q) (f₃ := g ≫ p)
      (g₁ := 𝟙 (St X)) (h₁ := r) (k₁ := g) (l₁ := 𝟙 (St B'))
      (g₂ := g) (h₂ := 𝟙 (St B)) (k₂ := 𝟙 (St X')) (l₂ := r)
      (e₁ := a) (e₁' := (Bicategory.rightUnitor (a := St X') (b := St B') (g ≫ p)).symm)
      (e₂ := (Bicategory.rightUnitor (a := St X') (b := St B) (g ≫ q)).symm)
      (e₂' := restrictBaseCell g q p r a)
      θ (Bicategory.leftUnitor r ≪≫ (Bicategory.rightUnitor r).symm) (restrictBaseCell_paste g q p r a) A A' T T'
  have ht : (dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ ≫
      (dmEtaleDerivedTwoMorphism hX hX' θ).hom.app K₁ = 𝟙 _ := by
    have h := dmEtaleDerivedTwoMorphism_trans_app hX hX' θ₂ θ K₁
    have hrefl : θ₂ ≪≫ θ = Iso.refl _ := by
      ext
      simp [θ, θ₂]
    rw [hrefl, dmEtaleDerivedTwoMorphism_refl_app] at h
    exact h.symm
  have h₂ : ∀ {Z} (x y : _ ⟶ Z), x = (dmEtaleDerivedTwoMorphism hX hX' θ).hom.app K₁ ≫ y →
      y = (dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ ≫ x := fun x y h => by
    rw [h, ← Category.assoc, ht]
    exact (Category.id_comp _).symm
  have hinv : (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor g).symm).hom.app K₁ =
      (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor g)).inv.app K₁ := by
    have h := dmEtaleDerivedTwoMorphism_trans_app hX hX' (Bicategory.rightUnitor g).symm (Bicategory.rightUnitor g) K₁
    rw [Iso.symm_self_id, dmEtaleDerivedTwoMorphism_refl_app] at h
    exact (Iso.comp_hom_eq_id ((dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor g)).app K₁)).mp h.symm
  have hc : uX'.inv.app (Lg.obj K₁) ≫ (dmDerivedPullbackCompIso g (𝟙 (St X')) hX hX' hX').inv.app K₁ ≫
      (dmEtaleDerivedTwoMorphism hX hX' θ₂).hom.app K₁ ≫
      (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').hom.app K₁ = Lg.map (uX.inv.app K₁) := by
    have htwo := dmEtaleDerivedTwoMorphism_trans_app hX hX' (Bicategory.leftUnitor g) (Bicategory.rightUnitor g).symm K₁
    have hL : (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.leftUnitor g)).hom.app K₁ =
        (dmDerivedPullbackCompIso g (𝟙 (St X')) hX hX' hX').hom.app K₁ ≫ uX'.hom.app (Lg.obj K₁) := by
      have h := congrArg (fun e => e.hom.app K₁) (dmEtaleDerivedPullbackLeftUnit hX hX' g)
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
      change _ = _ ≫ uX'.hom.app (Lg.obj K₁) ≫ 𝟙 _ at h
      rw [Category.comp_id] at h
      exact h
    have hR : (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor g)).inv.app K₁ =
        Lg.map (uX.inv.app K₁) ≫ (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX').inv.app K₁ := by
      have h := congrArg (fun e => e.inv.app K₁) (dmEtaleDerivedPullbackRightUnit hX hX' g)
      simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
        Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Category.id_comp] at h
      exact h
    rw [htwo, hinv, hL, hR]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  exact cotangent_comm_algebra Lg (dmStackDerivedPullback (𝟙 (St X)) hX hX) (dmStackDerivedPullback (𝟙 (St X')) hX' hX')
    (dmStackDerivedPullback (𝟙 (St X') ≫ g) hX hX') (dmStackDerivedPullback (g ≫ 𝟙 (St X)) hX hX') uX uX'
    (dmDerivedPullbackCompIso g (𝟙 (St X')) hX hX' hX') (dmDerivedPullbackCompIso (𝟙 (St X)) g hX hX hX')
    (dmEtaleDerivedTwoMorphism hX hX' θ₂) _ _ _ _ (h₂ _ _ h₁) hc

end HodgeAtoms.Stack

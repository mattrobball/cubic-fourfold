module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.thin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.augmentation_two_cells.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions.api
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u



set_option backward.isDefEq.respectTransparency false in
/-- Rearranged comparison of the two restrictions of a lift `p` along `d₀` and
`d₁`: the inverse naturality along `d₁` followed by the naturality along `d₀`
equals the `d₁` comparison chain, the inverse transport along the equality of
underlying maps, and the inverse `d₀` comparison chain. -/
private theorem rcspbHw2 {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {U E : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a U W) (d₀ d₁ : E ⟶ U)
    (hedge : (relativeCechEtalePullbackRepresentable hS f hf a W).map d₀.op p =
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d₁.op p) :
    (relativeCechEtaleAugmentationNaturality hS f hf a d₁).symm ≪≫
        relativeCechEtaleAugmentationNaturality hS f hf a d₀ =
      (Bicategory.whiskerLeftIso (ofPresheafHom d₁.hom.left.hom) p.comparison ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (show (ofPresheafHom d₁.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
              ofPresheafHom (d₁.hom.left ≫ p.liftedMap).hom from
            (CategoryTheory.Pseudofunctor.ofPresheafMapComp d₁.hom.left.hom
              p.liftedMap.hom).symm) W.v) ≪≫
      (eqToIso (congrArg (fun k : E.obj.left ⟶ W.V => ofPresheafHom k.hom ≫ W.v)
        (congrArg relativeCechEtaleLift.liftedMap hedge))).symm ≪≫
      ((Bicategory.whiskerLeftIso (ofPresheafHom d₀.hom.left.hom) p.comparison ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (show (ofPresheafHom d₀.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
              ofPresheafHom (d₀.hom.left ≫ p.liftedMap).hom from
            (CategoryTheory.Pseudofunctor.ofPresheafMapComp d₀.hom.left.hom
              p.liftedMap.hom).symm) W.v)).symm := by
  have hcmp := relativeCechEtaleLift_comparison_congr hS f hf a hedge
    (congrArg relativeCechEtaleLift.liftedMap hedge)
  rw [relativeCechEtalePullbackRepresentable_map_comparison,
    relativeCechEtalePullbackRepresentable_map_comparison] at hcmp
  calc (relativeCechEtaleAugmentationNaturality hS f hf a d₁).symm ≪≫
        relativeCechEtaleAugmentationNaturality hS f hf a d₀
      = (relativeCechEtaleAugmentationNaturality hS f hf a d₁).symm ≪≫
          ((relativeCechEtaleAugmentationNaturality hS f hf a d₀ ≪≫
            (Bicategory.whiskerLeftIso (ofPresheafHom d₀.hom.left.hom) p.comparison ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (show (ofPresheafHom d₀.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
            ofPresheafHom (d₀.hom.left ≫ p.liftedMap).hom from
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp d₀.hom.left.hom
            p.liftedMap.hom).symm) W.v)) ≪≫
          eqToIso (congrArg (fun k : E.obj.left ⟶ W.V => ofPresheafHom k.hom ≫ W.v)
      (congrArg relativeCechEtaleLift.liftedMap hedge))) ≪≫
          (eqToIso (congrArg (fun k : E.obj.left ⟶ W.V => ofPresheafHom k.hom ≫ W.v)
      (congrArg relativeCechEtaleLift.liftedMap hedge))).symm ≪≫
          ((Bicategory.whiskerLeftIso (ofPresheafHom d₀.hom.left.hom) p.comparison ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (show (ofPresheafHom d₀.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
            ofPresheafHom (d₀.hom.left ≫ p.liftedMap).hom from
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp d₀.hom.left.hom
            p.liftedMap.hom).symm) W.v)).symm := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
          Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    _ = (relativeCechEtaleAugmentationNaturality hS f hf a d₁).symm ≪≫
          (relativeCechEtaleAugmentationNaturality hS f hf a d₁ ≪≫
            (Bicategory.whiskerLeftIso (ofPresheafHom d₁.hom.left.hom) p.comparison ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (show (ofPresheafHom d₁.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
            ofPresheafHom (d₁.hom.left ≫ p.liftedMap).hom from
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp d₁.hom.left.hom
            p.liftedMap.hom).symm) W.v)) ≪≫
          (eqToIso (congrArg (fun k : E.obj.left ⟶ W.V => ofPresheafHom k.hom ≫ W.v)
      (congrArg relativeCechEtaleLift.liftedMap hedge))).symm ≪≫
          ((Bicategory.whiskerLeftIso (ofPresheafHom d₀.hom.left.hom) p.comparison ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (show (ofPresheafHom d₀.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
            ofPresheafHom (d₀.hom.left ≫ p.liftedMap).hom from
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp d₀.hom.left.hom
            p.liftedMap.hom).symm) W.v)).symm := by
        rw [hcmp]
    _ = (Bicategory.whiskerLeftIso (ofPresheafHom d₁.hom.left.hom) p.comparison ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (show (ofPresheafHom d₁.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
            ofPresheafHom (d₁.hom.left ≫ p.liftedMap).hom from
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp d₁.hom.left.hom
            p.liftedMap.hom).symm) W.v) ≪≫
          (eqToIso (congrArg (fun k : E.obj.left ⟶ W.V => ofPresheafHom k.hom ≫ W.v)
      (congrArg relativeCechEtaleLift.liftedMap hedge))).symm ≪≫
          ((Bicategory.whiskerLeftIso (ofPresheafHom d₀.hom.left.hom) p.comparison ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso
        (show (ofPresheafHom d₀.hom.left.hom ≫ ofPresheafHom p.liftedMap.hom) ≅
            ofPresheafHom (d₀.hom.left ≫ p.liftedMap).hom from
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp d₀.hom.left.hom
            p.liftedMap.hom).symm) W.v)).symm := by
        simp


/-- WhiskerLeft of an `eqToHom` is the `eqToHom` of the whiskered equality. -/
private theorem rcspbWhiskerLeftEqToHom {P Q R : SchPseudofunctor.{u}} (f : P ⟶ Q)
    {Z Z' : Q ⟶ R} (h : Z = Z') :
    Bicategory.whiskerLeft f (eqToHom h) =
    eqToHom (congrArg (fun T : Q ⟶ R => f ≫ T) h) := by
  cases h
  rw [show eqToHom (congrArg (fun T : Q ⟶ R => f ≫ T) rfl) = 𝟙 _ from rfl]
  simp only [eqToHom_refl, Bicategory.whiskerLeft_id]

/-- Transport of a whiskered 2-cell along an equality of whiskering 1-cells. -/
private theorem rcspbEqToHomWhiskerLeft {P Q R : SchPseudofunctor.{u}}
    {f₁ f₂ : P ⟶ Q} (h : f₁ = f₂) {Z Z' : Q ⟶ R} (η : Z ⟶ Z') :
    eqToHom (congrArg (fun T : P ⟶ Q => T ≫ Z) h) ≫ Bicategory.whiskerLeft f₂ η =
    Bicategory.whiskerLeft f₁ η ≫ eqToHom (congrArg (fun T : P ⟶ Q => T ≫ Z') h) := by
  cases h
  rw [show eqToHom (congrArg (fun T : P ⟶ Q => T ≫ Z) rfl) = 𝟙 _ from rfl,
    show eqToHom (congrArg (fun T : P ⟶ Q => T ≫ Z') rfl) = 𝟙 _ from rfl]
  simp only [Category.id_comp, Category.comp_id]

/-- The forward morphism of the inverse of an `eqToIso` is `eqToHom` of the
symmetric equality. -/
private theorem rcspbEqToIsoSymmHom {P Q : SchPseudofunctor.{u}} {Z Z' : P ⟶ Q}
    (h : Z = Z') :
    (eqToIso h).inv = eqToHom h.symm := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Cast along an equality of chart morphisms is precomposition with the
corresponding `eqToIso` of underlying presheaf compositions. -/
private theorem rcspbCastForm {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {C C' : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {k k' : C'.obj.left ⟶ C.obj.left} (hk : k = k')
    (β : ofPresheafHom k.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
      relativeCechEtaleObjectAugmentation hS f hf a C') :
    cast (congrArg (fun t : C'.obj.left ⟶ C.obj.left =>
      ofPresheafHom t.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
      relativeCechEtaleObjectAugmentation hS f hf a C') hk) β =
    eqToIso (congrArg
      (fun T : (ofAlgSpace C'.obj.left).toSchPseudofunctor ⟶
        (ofAlgSpace C.obj.left).toSchPseudofunctor =>
        T ≫ relativeCechEtaleObjectAugmentation hS f hf a C)
      (congrArg (fun k : C'.obj.left ⟶ C.obj.left => ofPresheafHom k.hom) hk.symm)) ≪≫ β := by
  cases hk
  exact (Iso.refl_trans β).symm

section SplitLiftTwoCells

open Bicategory

variable {B : Type*} [Bicategory B] {E U W X : B}

/-- In a bicategory, let `κ : A ≅ π ≫ v` identify a 1-cell out of `U` with one factoring through
`π : U ⟶ W`, and let `σ` be a section of `π`. Then two pullback 2-cells along `d₀, d₁ : E ⟶ U`
which agree after `κ`, restricted along `g : U ⟶ E` with `g ≫ d₀ ≅ 𝟙` and `g ≫ d₁ ≅ π ≫ σ`,
compose to the 2-cell obtained from `κ` along `π ≫ σ`. -/
private theorem rcspbSplitTwoCell (d₀ d₁ : E ⟶ U) (g : U ⟶ E) (π : U ⟶ W) (σ : W ⟶ U)
    (A : U ⟶ X) (AE : E ⟶ X) (v : W ⟶ X)
    (thin : ∀ {h k : U ⟶ W} (x y : h ⟶ k), x = y)
    (ε₀ : g ≫ d₀ ≅ 𝟙 U) (ε₁ : g ≫ d₁ ≅ π ≫ σ) (ε₂ : σ ≫ π ≅ 𝟙 W) (ε₃ : d₁ ≫ π ≅ d₀ ≫ π)
    (κ : A ≅ π ≫ v) (n₀ : AE ≅ d₀ ≫ A) (n₁ : AE ≅ d₁ ≫ A)
    (h1 : n₁.inv ≫ n₀.hom = d₁ ◁ κ.hom ≫ (α_ d₁ π v).inv ≫ ε₃.hom ▷ v ≫ (α_ d₀ π v).hom ≫
      d₀ ◁ κ.inv) :
    ε₁.inv ▷ A ≫ (α_ g d₁ A).hom ≫ g ◁ n₁.inv ≫ g ◁ n₀.hom ≫ (α_ g d₀ A).inv ≫ ε₀.hom ▷ A ≫
        (λ_ A).hom =
      (α_ π σ A).hom ≫ π ◁ (σ ◁ κ.hom ≫ (α_ σ π v).inv ≫ ε₂.hom ▷ v ≫ (λ_ v).hom) ≫ κ.inv := by
  have hA : (α_ π σ π).hom ≫ π ◁ ε₂.hom ≫ (ρ_ π).hom =
      ε₁.inv ▷ π ≫ (α_ g d₁ π).hom ≫ g ◁ ε₃.hom ≫ (α_ g d₀ π).inv ≫ ε₀.hom ▷ π ≫ (λ_ π).hom :=
    thin _ _
  calc _ = ε₁.inv ▷ A ≫ (α_ g d₁ A).hom ≫ g ◁ (n₁.inv ≫ n₀.hom) ≫ (α_ g d₀ A).inv ≫
          ε₀.hom ▷ A ≫ (λ_ A).hom := by simp
    _ = ε₁.inv ▷ A ≫ (g ≫ d₁) ◁ κ.hom ≫ (α_ (g ≫ d₁) π v).inv ≫
          ((α_ g d₁ π).hom ≫ g ◁ ε₃.hom ≫ (α_ g d₀ π).inv) ▷ v ≫ (α_ (g ≫ d₀) π v).hom ≫
          (g ≫ d₀) ◁ κ.inv ≫ ε₀.hom ▷ A ≫ (λ_ A).hom := by rw [h1]; bicategory
    _ = (π ≫ σ) ◁ κ.hom ≫ (α_ (π ≫ σ) π v).inv ≫
          (ε₁.inv ▷ π ≫ (α_ g d₁ π).hom ≫ g ◁ ε₃.hom ≫ (α_ g d₀ π).inv ≫ ε₀.hom ▷ π ≫
            (λ_ π).hom) ▷ v ≫ κ.inv := by
          rw [← whisker_exchange_assoc ε₁.inv κ.hom, whisker_exchange_assoc ε₀.hom κ.inv]
          bicategory
    _ = (π ≫ σ) ◁ κ.hom ≫ (α_ (π ≫ σ) π v).inv ≫
          ((α_ π σ π).hom ≫ π ◁ ε₂.hom ≫ (ρ_ π).hom) ▷ v ≫ κ.inv := by rw [hA]
    _ = _ := by bicategory

/-- `rcspbSplitTwoCell` for composites which are only equal to the chosen 1-cells: every
comparison is the invertible 2-cell of an equality of 1-cells. -/
private theorem rcspbSplitTwoCell_of_eq (d₀ d₁ : E ⟶ U) (g : U ⟶ E) (π : U ⟶ W) (σ : W ⟶ U)
    (A : U ⟶ X) (AE : E ⟶ X) (v : W ⟶ X)
    (thin : ∀ {h k : U ⟶ W} (x y : h ⟶ k), x = y)
    {gd₀ gd₁ πσ iU : U ⟶ U} {σπ iW : W ⟶ W} {dπ₀ dπ₁ : E ⟶ W}
    (c₀ : gd₀ = g ≫ d₀) (t₀ : gd₀ = iU) (iU' : 𝟙 U = iU)
    (c₁ : gd₁ = g ≫ d₁) (t₁ : gd₁ = πσ) (c₂ : πσ = π ≫ σ)
    (c₃ : σπ = σ ≫ π) (t₃ : σπ = iW) (iW' : 𝟙 W = iW)
    (q₀ : d₀ ≫ π ≅ dπ₀) (q₁ : d₁ ≫ π ≅ dπ₁) (t : dπ₀ = dπ₁)
    (κ : A ≅ π ≫ v) (n₀ : AE ≅ d₀ ≫ A) (n₁ : AE ≅ d₁ ≫ A)
    (h1 : n₁.symm ≪≫ n₀ =
      (whiskerLeftIso d₁ κ ≪≫ (α_ d₁ π v).symm ≪≫ whiskerRightIso q₁ v) ≪≫
        (eqToIso (congrArg (· ≫ v) t)).symm ≪≫
        (whiskerLeftIso d₀ κ ≪≫ (α_ d₀ π v).symm ≪≫ whiskerRightIso q₀ v).symm) :
    eqToIso (congrArg (· ≫ A) t₁.symm) ≪≫ whiskerRightIso (eqToIso c₁) A ≪≫ α_ g d₁ A ≪≫
        whiskerLeftIso g n₁.symm ≪≫ whiskerLeftIso g n₀ ≪≫ (α_ g d₀ A).symm ≪≫
        eqToIso (congrArg (· ≫ A) c₀.symm) ≪≫ eqToIso (congrArg (· ≫ A) t₀) ≪≫
        eqToIso (congrArg (· ≫ A) iU'.symm) ≪≫ λ_ A =
      whiskerRightIso (eqToIso c₂) A ≪≫ α_ π σ A ≪≫
        whiskerLeftIso π (whiskerLeftIso σ κ ≪≫ (α_ σ π v).symm ≪≫
          whiskerRightIso (eqToIso c₃.symm) v ≪≫ eqToIso (congrArg (· ≫ v) t₃) ≪≫
          whiskerRightIso (eqToIso iW'.symm) v ≪≫ λ_ v) ≪≫ κ.symm := by
  subst t₀ t₁ t₃ t iU' iW'
  have h2 := congrArg Iso.hom h1
  have := rcspbSplitTwoCell d₀ d₁ g π σ A AE v thin (eqToIso c₀.symm) (eqToIso (c₁.symm.trans c₂))
    (eqToIso c₃.symm) (q₁ ≪≫ q₀.symm) κ n₀ n₁ (by simpa using h2)
  subst c₂
  apply Iso.ext
  simpa [eqToHom_whiskerRight] using this

end SplitLiftTwoCells

set_option backward.isDefEq.respectTransparency false in
/-- The `d₁` cast identity for the split pullback 2-cells: after composing with
`g`, the `d₁` composite augmentation 2-cell agrees with the factorised 2-cell
through `p` and `σ`. The agreement of the two restrictions of `p` along `d₀`
and `d₁` supplies the comparison that makes this true. -/
private theorem rcspbHeq1 {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    {U E : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (p : relativeCechEtaleLift hS f hf a U W) (d₀ d₁ : E ⟶ U)
    (σ : W.V ⟶ U.obj.left) (g : U.obj.left ⟶ E.obj.left)
    (hσ : σ ≫ p.liftedMap = 𝟙 W.V) (hg0 : g ≫ d₀.hom.left = 𝟙 U.obj.left)
    (hg1 : g ≫ d₁.hom.left = p.liftedMap ≫ σ)
    (hedge : (relativeCechEtalePullbackRepresentable hS f hf a W).map d₀.op p =
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d₁.op p)
    (αg : ofPresheafHom g.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a E ≅
      relativeCechEtaleObjectAugmentation hS f hf a U)
    (hαg : αg =
      Bicategory.whiskerLeftIso _ (relativeCechEtaleAugmentationNaturality hS f hf a d₀) ≪≫
        (Bicategory.associator _ _ _).symm ≪≫
        eqToIso (congrArg (· ≫ relativeCechEtaleObjectAugmentation hS f hf a U)
          (ofPresheafHom_comp_algSpace g.hom d₀.hom.left.hom).symm) ≪≫
        eqToIso (congrArg (· ≫ relativeCechEtaleObjectAugmentation hS f hf a U)
          (congrArg (fun k : U.obj.left ⟶ U.obj.left => ofPresheafHom k.hom) hg0)) ≪≫
        eqToIso (congrArg (· ≫ relativeCechEtaleObjectAugmentation hS f hf a U)
          strongTrans_id_ofPresheafHom_algSpace.symm) ≪≫
        Bicategory.leftUnitor _) :
    cast (congrArg (fun t : U.obj.left ⟶ U.obj.left =>
      ofPresheafHom t.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a U ≅
      relativeCechEtaleObjectAugmentation hS f hf a U) hg1)
      (rcspbAlphaComp hS f hf a d₁.hom.left g (rcspbAlphaSite hS f hf a d₁) αg) =
      rcspbAlphaFactor hS f hf a p σ (rcspbBetaP hS f hf a p σ hσ) := by
  rw [rcspbCastForm hS f hf a hg1, rcspbAlphaComp_eq, rcspbAlphaSite_eq, rcspbAlphaFactor_eq,
    rcspbBetaP_eq, hαg]
  exact rcspbSplitTwoCell_of_eq (ofPresheafHom d₀.hom.left.hom) (ofPresheafHom d₁.hom.left.hom)
    (ofPresheafHom g.hom) (ofPresheafHom p.liftedMap.hom) (ofPresheafHom σ.hom)
    (relativeCechEtaleObjectAugmentation hS f hf a U)
    (relativeCechEtaleObjectAugmentation hS f hf a E) W.v rcspbAlgSpaceThin
    (ofPresheafHom_comp_algSpace g.hom d₀.hom.left.hom)
    (congrArg (fun k : U.obj.left ⟶ U.obj.left => ofPresheafHom k.hom) hg0)
    strongTrans_id_ofPresheafHom_algSpace
    (ofPresheafHom_comp_algSpace g.hom d₁.hom.left.hom)
    (congrArg (fun k : U.obj.left ⟶ U.obj.left => ofPresheafHom k.hom) hg1)
    (ofPresheafHom_comp_algSpace p.liftedMap.hom σ.hom)
    (ofPresheafHom_comp_algSpace σ.hom p.liftedMap.hom)
    (congrArg (fun k : W.V ⟶ W.V => ofPresheafHom k.hom) hσ)
    strongTrans_id_ofPresheafHom_algSpace _ _
    (congrArg (fun k : E.obj.left ⟶ W.V => ofPresheafHom k.hom)
      (congrArg relativeCechEtaleLift.liftedMap hedge))
    p.comparison (relativeCechEtaleAugmentationNaturality hS f hf a d₀)
    (relativeCechEtaleAugmentationNaturality hS f hf a d₁) (rcspbHw2 hS f hf a p d₀ d₁ hedge)

/-- Along a split lift, pullback of sections of a pulled-back sheaf of types
along the section and along its graph splits the two restriction maps. -/
@[blueprint "relative_cech_lift_sections_split"]
theorem relativeCechLiftSectionsSplit
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let ε := relativeCotangentAugmentation hS f hf a hX
    let L := ε.geometric.L
    let R := ε.geometric.R
    let η := ε.geometric.adj.unit.app F
    ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (U E : SimplicialSpaceEtaleSite D) (p : relativeCechEtaleLift hS f hf a U W)
      (d₀ d₁ : E ⟶ U) (σ : W.V ⟶ U.obj.left) (g : U.obj.left ⟶ E.obj.left),
      σ ≫ p.liftedMap = 𝟙 W.V → g ≫ d₀.hom.left = 𝟙 U.obj.left →
      g ≫ d₁.hom.left = p.liftedMap ≫ σ →
      (relativeCechEtalePullbackRepresentable hS f hf a W).map d₀.op p =
        (relativeCechEtalePullbackRepresentable hS f hf a W).map d₁.op p →
      ∃ (s : (L.obj F).obj.obj (op U) → F.obj.obj (op W))
        (r : (L.obj F).obj.obj (op E) → (L.obj F).obj.obj (op U)),
        (∀ x, s (relativeCechChartEv hS f hf a hX F p (η.hom.app (op W) x)) = x) ∧
        (∀ y, r ((L.obj F).obj.map d₀.op y) = y) ∧
        (∀ y, r ((L.obj F).obj.map d₁.op y) =
          relativeCechChartEv hS f hf a hX F p (η.hom.app (op W) (s y))) := by
  intro D ε L R η W U E p d₀ d₁ σ g hσ hg0 hg1 hedge
  obtain ⟨pb, tr, sb, htr_map, hpb_ev, hpb_comp, hpb_id, hpb_site, hsb_id, hpb_factor⟩ :=
    relativeCechChartSectionPullback hS f hf a hX F
  set αg : ofPresheafHom g.hom ≫
      relativeCechEtaleObjectAugmentation hS f hf a E ≅
      relativeCechEtaleObjectAugmentation hS f hf a U :=
    (Bicategory.whiskerLeftIso _ (relativeCechEtaleAugmentationNaturality hS f hf a d₀)) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      eqToIso (congrArg (· ≫ relativeCechEtaleObjectAugmentation hS f hf a U)
        (ofPresheafHom_comp_algSpace g.hom d₀.hom.left.hom).symm) ≪≫
      eqToIso (congrArg (· ≫ relativeCechEtaleObjectAugmentation hS f hf a U)
        (congrArg (fun k : U.obj.left ⟶ U.obj.left => ofPresheafHom k.hom) hg0)) ≪≫
      eqToIso (congrArg (· ≫ relativeCechEtaleObjectAugmentation hS f hf a U)
        strongTrans_id_ofPresheafHom_algSpace.symm) ≪≫
      Bicategory.leftUnitor _ with hαg
  have transport_pb : ∀ {C C' : SimplicialSpaceEtaleSite D}
      {k k' : C'.obj.left ⟶ C.obj.left} (hk : k = k')
      {α : ofPresheafHom k.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
        relativeCechEtaleObjectAugmentation hS f hf a C'}
      {α' : ofPresheafHom k'.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
        relativeCechEtaleObjectAugmentation hS f hf a C'}
      (hα : cast (congrArg (fun t : C'.obj.left ⟶ C.obj.left =>
        ofPresheafHom t.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
        relativeCechEtaleObjectAugmentation hS f hf a C') hk) α = α')
      (y : (L.obj F).obj.obj (op C)), pb k α y = pb k' α' y := by
    intro C C' k k' hk α α' hα y
    cases hk
    exact congrArg (fun β => pb k β y) hα
  set_option backward.isDefEq.respectTransparency false in
  have cast_form : ∀ {C C' : SimplicialSpaceEtaleSite D}
      {k k' : C'.obj.left ⟶ C.obj.left} (hk : k = k')
      (β : ofPresheafHom k.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
        relativeCechEtaleObjectAugmentation hS f hf a C'),
      cast (congrArg (fun t : C'.obj.left ⟶ C.obj.left =>
        ofPresheafHom t.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C ≅
        relativeCechEtaleObjectAugmentation hS f hf a C') hk) β =
      eqToIso (congrArg (fun t : C'.obj.left ⟶ C.obj.left =>
        ofPresheafHom t.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a C) hk.symm) ≪≫ β := by
    intro C C' k k' hk β
    cases hk
    exact (Iso.refl_trans β).symm
  set_option backward.isDefEq.respectTransparency false in
  have heq0 : cast (congrArg (fun t : U.obj.left ⟶ U.obj.left =>
      ofPresheafHom t.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a U ≅
      relativeCechEtaleObjectAugmentation hS f hf a U) hg0)
      (rcspbAlphaComp hS f hf a d₀.hom.left g (rcspbAlphaSite hS f hf a d₀) αg) =
      rcspbAlphaId hS f hf a U := by
    rw [cast_form, rcspbAlphaComp_eq, rcspbAlphaSite_eq, rcspbAlphaId_eq, hαg]
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, CategoryTheory.eqToIso.hom]
    simp only [← Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id, Bicategory.eqToHom_whiskerRight, eqToHom_trans,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    exact hg0
  have heq1 : cast (congrArg (fun t : U.obj.left ⟶ U.obj.left =>
      ofPresheafHom t.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a U ≅
      relativeCechEtaleObjectAugmentation hS f hf a U) hg1)
      (rcspbAlphaComp hS f hf a d₁.hom.left g (rcspbAlphaSite hS f hf a d₁) αg) =
      rcspbAlphaFactor hS f hf a p σ (rcspbBetaP hS f hf a p σ hσ) :=
    rcspbHeq1 hS f hf a p d₀ d₁ σ g hσ hg0 hg1 hedge αg hαg
  refine ⟨sb σ (rcspbBetaP hS f hf a p σ hσ), pb g αg, ?_, ?_, ?_⟩
  · intro x
    exact hsb_id σ p hσ x
  · intro y
    calc pb g αg ((L.obj F).obj.map d₀.op y)
        = pb g αg (pb d₀.hom.left (rcspbAlphaSite hS f hf a d₀) y) := by rw [hpb_site]
      _ = pb (g ≫ d₀.hom.left)
            (rcspbAlphaComp hS f hf a d₀.hom.left g (rcspbAlphaSite hS f hf a d₀) αg) y :=
          (hpb_comp d₀.hom.left g (rcspbAlphaSite hS f hf a d₀) αg y).symm
      _ = pb (𝟙 U.obj.left) (rcspbAlphaId hS f hf a U) y := transport_pb hg0 heq0 y
      _ = y := hpb_id U y
  · intro y
    calc pb g αg ((L.obj F).obj.map d₁.op y)
        = pb g αg (pb d₁.hom.left (rcspbAlphaSite hS f hf a d₁) y) := by rw [hpb_site]
      _ = pb (g ≫ d₁.hom.left)
            (rcspbAlphaComp hS f hf a d₁.hom.left g (rcspbAlphaSite hS f hf a d₁) αg) y :=
          (hpb_comp d₁.hom.left g (rcspbAlphaSite hS f hf a d₁) αg y).symm
      _ = pb (p.liftedMap ≫ σ)
            (rcspbAlphaFactor hS f hf a p σ (rcspbBetaP hS f hf a p σ hσ)) y :=
          transport_pb hg1 heq1 y
      _ = relativeCechChartEv hS f hf a hX F p
            (η.hom.app (op W) (sb σ (rcspbBetaP hS f hf a p σ hσ) y)) :=
          hpb_factor p σ (rcspbBetaP hS f hf a p σ hσ) y

end HodgeAtoms.Stack


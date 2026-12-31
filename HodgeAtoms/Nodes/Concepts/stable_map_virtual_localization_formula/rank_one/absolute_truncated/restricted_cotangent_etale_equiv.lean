module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

/-!
# Étale source and equivalence base change of a cotangent comparison
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- Changing the source by a representable étale map and the base by a fiberwise equivalence
preserves invertibility of the relative cotangent comparison. -/
theorem isIso_relativeDmCotangentDescent_etale_equiv
    {Y B Y' B' : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom Y B} {f' : StackInGroupoids.Hom Y' B'}
    (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y')
    (hB : IsAlgebraicStack B) (hB' : IsAlgebraicStack B')
    {ν : StackInGroupoids.Hom Y' Y} {l : StackInGroupoids.Hom B' B}
    {e : (ν ≫ f : Y'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f' ≫ l}
    (hν : IsRepresentableWith (HoldsViaSome @Etale) ν)
    (hl : l.IsFiberwiseEquiv)
    (D : RelativeDmCotangentPresentation f) (D' : RelativeDmCotangentPresentation f') :
    IsIso (RelativeDmCotangentDescent hY hY' hB hB' f f' ν l e D D').val := by
  have hlEtale : IsRepresentableWith (HoldsViaSome @Etale) l :=
    isRepresentableEtale_of_isFiberwiseEquiv l hl
  refine hB.nonempty_smoothAtlas.elim fun a => ?_
  let Bmid : RelativeDmCotangentPresentation (ν.vcomp f) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hY' hB a
  let e₁ :=
    (Bicategory.rightUnitor (a := Y'.toSchPseudofunctor) (b := B.toSchPseudofunctor)
      (ν.vcomp f)).symm
  let e₂ : ((𝟙 Y' : StackInGroupoids.Hom Y' Y') ≫ (ν.vcomp f) :
      Y'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f' ≫ l :=
    Bicategory.leftUnitor (a := Y'.toSchPseudofunctor) (b := B.toSchPseudofunctor)
      (ν.vcomp f) ≪≫ e
  let α :=
    Bicategory.leftUnitor (a := Y'.toSchPseudofunctor) (b := Y.toSchPseudofunctor) ν
  let β :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
      (a := B'.toSchPseudofunctor) (b := B.toSchPseudofunctor) l).symm
  let e_mid : ν ≫ f ≅ f' ≫ (l ≫ 𝟙 B.toSchPseudofunctor) :=
    e ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β
  let cell : ((𝟙 Y'.toSchPseudofunctor) ≫ ν) ≫ f ≅
      f' ≫ (l ≫ 𝟙 B.toSchPseudofunctor) :=
    let X₀ := Y.toSchPseudofunctor
    let X₁ := Y'.toSchPseudofunctor
    let S₀ := B.toSchPseudofunctor
    let S₁ := B.toSchPseudofunctor
    let S₂ := B'.toSchPseudofunctor
    let a := Bicategory.associator (a := X₁) (b := X₁) (c := X₀) (d := S₀)
      (𝟙 X₁) ν f
    let b := Bicategory.whiskerLeftIso (a := X₁) (b := X₁) (c := S₀) (𝟙 X₁) e₁
    let c := Bicategory.associator (a := X₁) (b := X₁) (c := S₁) (d := S₀)
      (𝟙 X₁) (ν.vcomp f) (𝟙 S₀)
    let d := Bicategory.whiskerRightIso (a := X₁) (b := S₁) (c := S₀) e₂ (𝟙 S₀)
    let q := Bicategory.associator (a := X₁) (b := S₂) (c := S₁) (d := S₀)
      f' l (𝟙 S₀)
    a.trans (b.trans (c.symm.trans (d.trans q)))
  let u := RelativeDmCotangentDescent (X := Y) (S := B) (X' := Y') (S' := B)
      hY hY' hB hB f (ν.vcomp f) ν (𝟙 B.toSchPseudofunctor) e₁ D Bmid
  let v := RelativeDmCotangentDescent (X := Y') (S := B) (X' := Y') (S' := B')
      hY' hY' hB hB' (ν.vcomp f) f' (𝟙 Y' : StackInGroupoids.Hom Y' Y') l e₂ Bmid D'
  let w := RelativeDmCotangentDescent (X := Y) (S := B) (X' := Y') (S' := B')
      hY hY' hB hB' f f' ((𝟙 Y'.toSchPseudofunctor) ≫ ν)
      (l ≫ 𝟙 B.toSchPseudofunctor) cell D D'
  let dmid := RelativeDmCotangentDescent (X := Y) (S := B) (X' := Y') (S' := B')
      hY hY' hB hB' f f' ν (l ≫ 𝟙 B.toSchPseudofunctor) e_mid D D'
  have h₁ : IsIso u.val := by
    dsimp only [u, e₁]
    exact relativeDmCotangent_etale_isIso (X := Y) (Y := Y') (S := B)
      hY hY' hB f ν hν D Bmid
  have h₂ : IsIso v.val := by
    dsimp only [v]
    exact relativeDmCotangent_etaleBase_isIso (X := Y') (S := B) (S' := B')
      hY' hB hB' (ν.vcomp f) f' l e₂ hlEtale Bmid D'
  have bicell : ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑] {x0 x1 s1 s0 : 𝓑}
      {g : x1 ⟶ x0} {f : x0 ⟶ s0} {f' : x1 ⟶ s1} {h : s1 ⟶ s0}
      (e : g ≫ f ≅ f' ≫ h),
      let e₁ : g ≫ f ≅ (g ≫ f) ≫ 𝟙 s0 :=
        (Bicategory.rightUnitor (a := x1) (b := s0) (g ≫ f)).symm
      let e₂ : (𝟙 x1) ≫ (g ≫ f) ≅ f' ≫ h :=
        Bicategory.leftUnitor (a := x1) (b := s0) (g ≫ f) ≪≫ e
      let α : (𝟙 x1) ≫ g ≅ g :=
        Bicategory.leftUnitor (a := x1) (b := x0) g
      let β : h ≅ h ≫ 𝟙 s0 :=
        (Bicategory.rightUnitor (a := s1) (b := s0) h).symm
      let e_mid : g ≫ f ≅ f' ≫ (h ≫ 𝟙 s0) :=
        e ≪≫ Bicategory.whiskerLeftIso f' β
      let cell : ((𝟙 x1) ≫ g) ≫ f ≅ f' ≫ (h ≫ 𝟙 s0) :=
        let a := Bicategory.associator (a := x1) (b := x1) (c := x0) (d := s0)
          (𝟙 x1) g f
        let b := Bicategory.whiskerLeftIso (a := x1) (b := x1) (c := s0)
          (𝟙 x1) e₁
        let c := Bicategory.associator (a := x1) (b := x1) (c := s0) (d := s0)
          (𝟙 x1) (g ≫ f) (𝟙 s0)
        let d := Bicategory.whiskerRightIso (a := x1) (b := s0) (c := s0)
          e₂ (𝟙 s0)
        let q := Bicategory.associator (a := x1) (b := s1) (c := s0) (d := s0)
          f' h (𝟙 s0)
        a.trans (b.trans (c.symm.trans (d.trans q)))
      Bicategory.whiskerRightIso α f ≪≫ e_mid = cell := by
    intro 𝓑 _ x0 x1 s1 s0 g f f' h e
    dsimp only
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.comp_whiskerRight, Category.assoc]
    bicategory
  have hcellcompat : Bicategory.whiskerRightIso α f ≪≫ e_mid = cell := by
    exact bicell (𝓑 := SchPseudofunctor.{u})
      (x0 := Y.toSchPseudofunctor) (x1 := Y'.toSchPseudofunctor)
      (s1 := B'.toSchPseudofunctor) (s0 := B.toSchPseudofunctor)
      (g := ν) (f := f) (f' := f') (h := l) e
  have hleft : IsIso (u.val ≫
      (dmDerivedPullbackIdentityIso Y' hY').inv.app (Bmid.cotangentObject hY' hB) ≫
      v.val) := by
    infer_instance
  have hcomp := relativeDmCotangentDescent_comp_rightId
    (X := Y) (S := B) (X' := Y') (S' := B)
    hY hY' hB hB (S'' := B') hB'
    (f := f) (f' := ν.vcomp f) (f'' := f')
    (g := ν) (h := 𝟙 B.toSchPseudofunctor) (e := e₁)
    (h' := l) (e' := e₂) (A := D) (B := Bmid) (C := D')
  dsimp only [u, v, w, cell] at hcomp
  have hRHS : IsIso ((dmEtaleDerivedTwoMorphism hY hY' α).inv.app
      (D.cotangentObject hY hB) ≫ w.val) := by
    dsimp only [w, α, cell]
    rw [← hcomp]
    exact hleft
  have hcell : IsIso w.val := by
    have : IsIso ((dmEtaleDerivedTwoMorphism hY hY' α).inv.app
        (D.cotangentObject hY hB) ≫ w.val) := hRHS
    exact IsIso.of_isIso_comp_left
      ((dmEtaleDerivedTwoMorphism hY hY' α).inv.app (D.cotangentObject hY hB)) w.val
  have hleftEq := relativeDmCotangentDescent_val_congr_left
    (f := f) (f' := f')
    (g := (𝟙 Y'.toSchPseudofunctor) ≫ ν)
    (h := l ≫ 𝟙 B.toSchPseudofunctor)
    (e := cell) (A := D) (A' := D')
    (hX := hY) (hX' := hY') (hS := hB) (hS' := hB')
    (g' := ν) (e' := e_mid) (α := α) hcellcompat
  have hmid : IsIso dmid.val := by
    have hEq : (dmEtaleDerivedTwoMorphism hY hY' α).hom.app
        (D.cotangentObject hY hB) ≫ dmid.val = w.val := by
      simpa only [dmid, w] using hleftEq
    have : IsIso ((dmEtaleDerivedTwoMorphism hY hY' α).hom.app
        (D.cotangentObject hY hB) ≫ dmid.val) := by
      rw [hEq]
      exact hcell
    exact IsIso.of_isIso_comp_left
      ((dmEtaleDerivedTwoMorphism hY hY' α).hom.app (D.cotangentObject hY hB)) dmid.val
  have hbottom := relativeDmCotangentDescent_val_congr_bottom
    (f := f) (f' := f')
    (g := ν) (h := l) (e := e) (A := D) (A' := D')
    (hX := hY) (hX' := hY') (hS := hB) (hS' := hB')
    (h' := l ≫ 𝟙 B.toSchPseudofunctor) (e' := e_mid) (β := β)
    (hcompat := rfl)
  rw [hbottom]
  simpa only [dmid] using hmid

end HodgeAtoms.Stack

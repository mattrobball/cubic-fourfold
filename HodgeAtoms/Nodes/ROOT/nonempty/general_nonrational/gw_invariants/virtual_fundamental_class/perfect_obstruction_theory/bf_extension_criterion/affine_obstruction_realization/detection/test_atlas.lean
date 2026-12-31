module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroTestCotangentPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.test_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))

open scoped Bicategory Pseudofunctor.StrongTrans

local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "Rep(" X ")" => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- Transporting the normalized identity-test lifting obstruction along a morphism
of algebraic stacks agrees with precomposing by the cotangent descent map. -/
theorem affine_test_obstruction_atlas
    {U U' : Scheme.{u}} {j : U ⟶ U'} (hj : IsSquareZeroThickening j)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(U)))]
    [IsAffine U]
    {Y S : StackInGroupoids.{u}} (hY : IsAlgebraicStack Y) (hS : IsAlgebraicStack S)
    (h : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (qY : Rep(U) ⟶ Y.toSchPseudofunctor) (qY' : Rep(U') ⟶ Y.toSchPseudofunctor)
    (γY : qY ≅ schemeStackMap j ≫ qY')
    (q : Rep(U) ⟶ S.toSchPseudofunctor)
    (εq : q ≅ qY ≫ h)
    (AY : RelativeDmCotangentPresentation (X := schemeStack U) (S := Y) qY)
    (CY : RelativeDmCotangentPresentation (X := schemeStack U) (S := Y) ((𝟙 (Rep(U))) ≫ qY))
    (A : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) q)
    (C : RelativeDmCotangentPresentation (X := schemeStack U) (S := S) ((𝟙 (Rep(U))) ≫ q))
    (B : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
      (schemeStackMap j))
    (eY : AY.cotangentObject (D(U)) hY ≅
      (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hY qY (𝟙 (Rep(U))) AY CY).1)
    (heY : eY.hom ≫ (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hY qY
        (𝟙 (Rep(U))) AY CY).2 =
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (AY.cotangentObject (D(U)) hY) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hY hY qY ((𝟙 (Rep(U))) ≫ qY)
        (𝟙 (Rep(U))) (𝟙 Y.toSchPseudofunctor)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) ((𝟙 (Rep(U))) ≫ qY)).symm AY CY).val)
    (e : A.cotangentObject (D(U)) hS ≅
      (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q (𝟙 (Rep(U))) A C).1)
    (he : e.hom ≫ (squareZeroTestCotangentPullback (D(U)).isAlgebraicStack hS q
        (𝟙 (Rep(U))) A C).2 =
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS hS q ((𝟙 (Rep(U))) ≫ q)
        (𝟙 (Rep(U))) (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) ((𝟙 (Rep(U))) ≫ q)).symm A C).val) :
    e.hom ≫ squareZeroObstructionClass (D(U)).isAlgebraicStack hS j hj q (𝟙 (Rep(U))) (qY' ≫ h)
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫
        (εq ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γY h ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) (schemeStackMap j) qY' h)) A C B =
      (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
        (A.cotangentObject (D(U)) hS) ≫
      (RelativeDmCotangentDescent (D(U)) (D(U)) hS hY q qY (𝟙 (Rep(U))) h
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ εq) A AY).val ≫
      eY.hom ≫ squareZeroObstructionClass (D(U)).isAlgebraicStack hY j hj qY (𝟙 (Rep(U))) qY'
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) qY ≪≫ γY) AY CY B := by
  let γ : q ≅ schemeStackMap j ≫ (qY' ≫ h) :=
    εq ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γY h ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) (schemeStackMap j) qY' h
  rw [affine_test_obstruction_descent hj hS q (qY' ≫ h) γ A C B e he,
    affine_test_obstruction_descent hj hY qY qY' γY AY CY B eY heY]
  let δSY := (RelativeDmCotangentDescent (D(U)) (D(U)) hS hY q qY (𝟙 (Rep(U))) h
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ εq) A AY).val
  let δY := (RelativeDmCotangentDescent (D(U)) (D(U)) hY (D(U')).isAlgebraicStack qY
    (schemeStackMap j) (𝟙 (Rep(U))) qY'
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) qY ≪≫ γY) AY B).val
  let δS := (RelativeDmCotangentDescent (D(U)) (D(U)) hS (D(U')).isAlgebraicStack q
    (schemeStackMap j) (𝟙 (Rep(U))) (qY' ≫ h)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ γ) A B).val
  let uS := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
    (A.cotangentObject (D(U)) hS)
  let uY := (dmDerivedPullbackIdentityIso (schemeStack U) (D(U))).inv.app
    (AY.cotangentObject (D(U)) hY)
  have hdesc : δSY ≫ uY ≫ δY = δS := by
    let cell : ((𝟙 (Rep(U))) ≫ (𝟙 (Rep(U)))) ≫ q ≅ schemeStackMap j ≫ (qY' ≫ h) :=
      let X₀ := Rep(U)
      let X₁ := Rep(U)
      let S₀ := S.toSchPseudofunctor
      let S₁ := Y.toSchPseudofunctor
      let S₂ := Rep(U')
      let a := Bicategory.associator (a := X₁) (b := X₁) (c := X₀) (d := S₀)
        (𝟙 X₁) (𝟙 X₁) q
      let b := Bicategory.whiskerLeftIso (a := X₁) (b := X₁) (c := S₀) (𝟙 X₁)
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ εq)
      let c := Bicategory.associator (a := X₁) (b := X₁) (c := S₁) (d := S₀)
        (𝟙 X₁) qY h
      let d := Bicategory.whiskerRightIso (a := X₁) (b := S₁) (c := S₀)
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) qY ≪≫ γY) h
      let qcell := Bicategory.associator (a := X₁) (b := S₂) (c := S₁) (d := S₀)
        (schemeStackMap j) qY' h
      a.trans (b.trans (c.symm.trans (d.trans qcell)))
    let w := RelativeDmCotangentDescent (X := schemeStack U) (S := S)
      (X' := schemeStack U) (S' := schemeStack U') (D(U)) (D(U)) hS (D(U')).isAlgebraicStack
      q (schemeStackMap j) ((𝟙 (Rep(U))) ≫ (𝟙 (Rep(U)))) (qY' ≫ h) cell A B
    have hcomp := relativeDmCotangentDescent_comp_rightId
      (X := schemeStack U) (S := S) (X' := schemeStack U) (S' := Y)
      (D(U)) (D(U)) hS hY (S'' := schemeStack U') (hS'' := (D(U')).isAlgebraicStack)
      (f := q) (f' := qY) (f'' := schemeStackMap j)
      (g := 𝟙 (Rep(U))) (h := h)
      (e := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ εq)
      (h' := qY')
      (e' := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) qY ≪≫ γY)
      (A := A) (B := AY) (C := B)
    have hcomp' : δSY ≫ uY ≫ δY =
        (dmEtaleDerivedTwoMorphism (D(U)) (D(U)) (Bicategory.leftUnitor
          (a := Rep(U)) (b := Rep(U)) (𝟙 (Rep(U))))).inv.app
          (A.cotangentObject (D(U)) hS) ≫ w.val := by
      dsimp only [δSY, uY, δY, w, cell] at hcomp ⊢
      exact hcomp
    have hbicat :
        ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑] {a s y d : 𝓑}
          {h₀ : y ⟶ s} {qY₀ : a ⟶ y} {qY'₀ : d ⟶ y} {j₀ : a ⟶ d} {q₀ : a ⟶ s}
          (γY₀ : qY₀ ≅ j₀ ≫ qY'₀) (ε₀ : q₀ ≅ qY₀ ≫ h₀),
          Bicategory.whiskerRightIso (B := 𝓑) (Bicategory.leftUnitor (B := 𝓑) (𝟙 a)) q₀ ≪≫
            (Bicategory.leftUnitor (B := 𝓑) q₀ ≪≫
              (ε₀ ≪≫ Bicategory.whiskerRightIso (B := 𝓑) γY₀ h₀ ≪≫
                Bicategory.associator (B := 𝓑) j₀ qY'₀ h₀)) =
          (Bicategory.associator (B := 𝓑) (𝟙 a) (𝟙 a) q₀ ≪≫
            Bicategory.whiskerLeftIso (B := 𝓑) (𝟙 a)
              (Bicategory.leftUnitor (B := 𝓑) q₀ ≪≫ ε₀) ≪≫
            (Bicategory.associator (B := 𝓑) (𝟙 a) qY₀ h₀).symm ≪≫
            Bicategory.whiskerRightIso (B := 𝓑)
              (Bicategory.leftUnitor (B := 𝓑) qY₀ ≪≫ γY₀) h₀ ≪≫
            Bicategory.associator (B := 𝓑) j₀ qY'₀ h₀) ≪≫
          Bicategory.whiskerLeftIso (B := 𝓑) j₀ (Iso.refl (qY'₀ ≫ h₀)) := by
      intro 𝓑 _ a s y d h₀ qY₀ qY'₀ j₀ q₀ γY₀ ε₀
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
        Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
      bicategory
    have hcell : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
            (a := Rep(U)) (b := Rep(U)) (𝟙 (Rep(U)))) q ≪≫
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ γ) =
        cell ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (schemeStackMap j) (Iso.refl (qY' ≫ h)) := by
      simpa only [cell, γ] using
        hbicat (𝓑 := SchPseudofunctor.{u})
          (a := Rep(U)) (s := S.toSchPseudofunctor) (y := Y.toSchPseudofunctor) (d := Rep(U'))
          (h₀ := h) (qY₀ := qY) (qY'₀ := qY') (j₀ := schemeStackMap j) (q₀ := q) γY εq
    have htrans := relativeDmCotangentDescent_val_transport
      (X := schemeStack U) (S := S) (X' := schemeStack U) (S' := schemeStack U')
      (D(U)) (D(U)) hS (D(U')).isAlgebraicStack
      (f := q) (f' := schemeStackMap j) (A := A) (A' := B)
      (g₁ := (𝟙 (Rep(U))) ≫ (𝟙 (Rep(U)))) (g₂ := 𝟙 (Rep(U)))
      (h₁ := qY' ≫ h) (h₂ := qY' ≫ h)
      (e₁ := cell) (e₂ := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q ≪≫ γ)
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (a := Rep(U)) (b := Rep(U)) (𝟙 (Rep(U))))
      (Iso.refl (qY' ≫ h)) hcell
    have htrans' : δS =
        (dmEtaleDerivedTwoMorphism (D(U)) (D(U)) (Bicategory.leftUnitor
          (a := Rep(U)) (b := Rep(U)) (𝟙 (Rep(U))))).inv.app
          (A.cotangentObject (D(U)) hS) ≫ w.val := by
      dsimp only [δS, w, cell, γ] at htrans ⊢
      exact htrans
    exact hcomp'.trans htrans'.symm
  have hcat : ∀ {𝒞 : Type (u + 2)} [Category.{u + 1} 𝒞] {A₁ A₂ A₃ A₄ A₅ A₆ A₇ : 𝒞}
      (u₁ : A₁ ⟶ A₂) (m : A₂ ⟶ A₃) (u₂ : A₃ ⟶ A₄) (d₂ : A₄ ⟶ A₅) (d₁ : A₂ ⟶ A₅)
      (b : A₅ ⟶ A₆) (t : A₆ ⟶ A₇),
      m ≫ u₂ ≫ d₂ = d₁ →
      (u₁ ≫ d₁ ≫ b) ≫ t = u₁ ≫ m ≫ (u₂ ≫ d₂ ≫ b) ≫ t := by
    intro 𝒞 _ _ _ _ _ _ _ _ u₁ m u₂ d₂ d₁ b t h
    rw [← h]
    simp only [Category.assoc]
  exact hcat uS δSY uY δY δS (schemeCotangentPresentationIso j B).inv _ hdesc

end HodgeAtoms.Stack

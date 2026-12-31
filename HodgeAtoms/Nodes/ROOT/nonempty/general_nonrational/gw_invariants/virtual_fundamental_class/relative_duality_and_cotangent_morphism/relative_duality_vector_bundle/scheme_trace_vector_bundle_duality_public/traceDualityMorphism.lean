module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open Scheme.Modules (derivedStructureSheaf derivedPushforwardBaseChange)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard




/-- Curry a trace pairing using an adjunction and the oplax monoidal structure
of its left adjoint. -/
@[blueprint "HodgeAtoms.traceDualityMorphism"]
noncomputable def traceDualityMorphism
    {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory B]
    [MonoidalClosed B] {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R)
    [L.OplaxMonoidal] {X T E : A} {U : B}
    (ev : T ⊗ X ⟶ E) (tr : R.obj E ⟶ U) :
    R.obj T ⟶ (ihom (R.obj X)).obj U := by
  let P := R.obj X
  let Q := R.obj T
  letI := adj.rightAdjointLaxMonoidal
  let pushTensor := Functor.LaxMonoidal.μ R T X
  exact (ihom.adjunction P).homEquiv Q U ((β_ P Q).hom ≫ pushTensor ≫ R.map ev ≫ tr)

/-- Uncurrying the transpose of a trace pairing recovers the pairing, with the lax
monoidal structure on the right adjoint. -/
theorem traceDualityMorphism_uncurry
    {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory B]
    [MonoidalClosed B] {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R)
    [L.OplaxMonoidal] {X T E : A} {U : B}
    (ev : T ⊗ X ⟶ E) (tr : R.obj E ⟶ U) :
    letI := adj.rightAdjointLaxMonoidal
    ((ihom.adjunction (R.obj X)).homEquiv (R.obj T) U).symm (traceDualityMorphism adj ev tr) =
      (β_ (R.obj X) (R.obj T)).hom ≫ Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ tr := by
  simp only [traceDualityMorphism, Equiv.symm_apply_apply]

/-- The transpose of compatible pairings is natural in both inputs. -/
theorem traceDualityMorphism_natural
    {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory B]
    [MonoidalClosed B] {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R)
    [L.OplaxMonoidal] {X X' T T' E : A} {U : B}
    (ev : T ⊗ X ⟶ E) (ev' : T' ⊗ X' ⟶ E) (tr : R.obj E ⟶ U)
    (a : T ⟶ T') (b : X' ⟶ X)
    (h : a ▷ X' ≫ ev' = T ◁ b ≫ ev) :
    R.map a ≫ traceDualityMorphism adj ev' tr =
      traceDualityMorphism adj ev tr ≫ (pre (R.map b)).app U := by
  letI : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
  have hPair :
      R.obj X' ◁ R.map a ≫ (β_ (R.obj X') (R.obj T')).hom ≫
          Functor.LaxMonoidal.μ R T' X' ≫ R.map ev' ≫ tr =
        R.map b ▷ R.obj T ≫ (β_ (R.obj X) (R.obj T)).hom ≫
          Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ tr := by
    calc
      _ = (β_ (R.obj X') (R.obj T)).hom ≫
          R.map a ▷ R.obj X' ≫ Functor.LaxMonoidal.μ R T' X' ≫ R.map ev' ≫ tr := by
            exact BraidedCategory.braiding_naturality_right_assoc (R.obj X') (R.map a)
              (Functor.LaxMonoidal.μ R T' X' ≫ R.map ev' ≫ tr)
      _ = (β_ (R.obj X') (R.obj T)).hom ≫
          Functor.LaxMonoidal.μ R T X' ≫ R.map (a ▷ X') ≫ R.map ev' ≫ tr := by
            simpa only [Category.assoc] using
              congrArg (fun k => (β_ (R.obj X') (R.obj T)).hom ≫ k)
                (Functor.LaxMonoidal.μ_natural_left_assoc R a X' (R.map ev' ≫ tr))
      _ = (β_ (R.obj X') (R.obj T)).hom ≫
          Functor.LaxMonoidal.μ R T X' ≫ R.map ((a ▷ X') ≫ ev') ≫ tr := by
            simpa only [Category.assoc] using
              congrArg (fun k => (β_ (R.obj X') (R.obj T)).hom ≫
                Functor.LaxMonoidal.μ R T X' ≫ k)
                (Functor.map_comp_assoc R (a ▷ X') ev' tr).symm
      _ = (β_ (R.obj X') (R.obj T)).hom ≫
          Functor.LaxMonoidal.μ R T X' ≫ R.map ((T ◁ b) ≫ ev) ≫ tr := by
            rw [h]
      _ = (β_ (R.obj X') (R.obj T)).hom ≫
          Functor.LaxMonoidal.μ R T X' ≫ R.map (T ◁ b) ≫ R.map ev ≫ tr := by
            simpa only [Category.assoc] using
              congrArg (fun k => (β_ (R.obj X') (R.obj T)).hom ≫
                Functor.LaxMonoidal.μ R T X' ≫ k)
                (Functor.map_comp_assoc R (T ◁ b) ev tr)
      _ = (β_ (R.obj X') (R.obj T)).hom ≫
          R.obj T ◁ R.map b ≫ Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ tr := by
            simpa only [Category.assoc] using
              congrArg (fun k => (β_ (R.obj X') (R.obj T)).hom ≫ k)
                (Functor.LaxMonoidal.μ_natural_right_assoc R T b (R.map ev ≫ tr)).symm
      _ = R.map b ▷ R.obj T ≫ (β_ (R.obj X) (R.obj T)).hom ≫
          Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ tr := by
            exact (BraidedCategory.braiding_naturality_left_assoc (R.map b) (R.obj T)
              (Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ tr)).symm
  change R.map a ≫ curry
      ((β_ (R.obj X') (R.obj T')).hom ≫ Functor.LaxMonoidal.μ R T' X' ≫
        R.map ev' ≫ tr) =
    curry ((β_ (R.obj X) (R.obj T)).hom ≫ Functor.LaxMonoidal.μ R T X ≫
      R.map ev ≫ tr) ≫ (pre (R.map b)).app U
  rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_pre_app]
  exact congrArg curry hPair





end HodgeAtoms

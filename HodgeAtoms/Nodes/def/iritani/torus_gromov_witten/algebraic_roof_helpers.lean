module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action
import HodgeAtoms.Nodes.«def».chow.edidin_graham_linear_action.api
import Mathlib.Algebra.Field.ULift

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

/-- Restricting a linear action of a group scheme on affine space along a homomorphism of
group schemes gives a linear action of the source group scheme. -/
theorem edidinGrahamLinearAction_scalarRestriction
    {S : Scheme.{u}} (G₁ G₂ : Grp (Over S)) (φ : G₁ ⟶ G₂) (n : ℕ)
    (action : ModObj (M := G₂.X)
      (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)))
    (hlin : EdidinGrahamLinearAction S G₂.X n action) :
    let V : Over S := Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)
    letI : ModObj (M := G₂.X) V := action
    EdidinGrahamLinearAction S G₁.X n (Mod.scalarRestriction φ.hom.hom V) := by
  dsimp only
  letI : ModObj (M := G₂.X)
      (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)) := action
  letI : ModObj (M := G₁.X)
      (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)) :=
    Mod.scalarRestriction φ.hom.hom
      (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S))
  rw [EdidinGrahamLinearAction.iff_exists_linearMap] at hlin ⊢
  intro X g
  obtain ⟨L, hL⟩ := hlin X (g ≫ φ.hom.hom)
  refine ⟨L, fun v => ?_⟩
  have hγ : lift g v ≫ γ[G₁.X, Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)] =
      lift (g ≫ φ.hom.hom) v ≫
        γ[G₂.X, Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)] := by
    rw [Mod.scalarRestriction_smul]
    rw [CategoryTheory.MonoidalCategory.selfLeftAction_actionHomLeft]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · calc
        (lift g v ≫ (φ.hom.hom ▷
          Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S))) ≫
            fst G₂.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S))
          = lift g v ≫ ((φ.hom.hom ▷
              Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)) ≫
                fst G₂.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S))) :=
            Category.assoc _ _ _
        _ = lift g v ≫ (fst G₁.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)) ≫
              φ.hom.hom) := by rw [whiskerRight_fst]
        _ = (lift g v ≫ fst G₁.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S))) ≫
              φ.hom.hom := (Category.assoc _ _ _).symm
        _ = g ≫ φ.hom.hom := by rw [lift_fst]
        _ = lift (g ≫ φ.hom.hom) v ≫
              fst G₂.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)) := by
            rw [lift_fst]
    · calc
        (lift g v ≫ (φ.hom.hom ▷
          Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S))) ≫
            snd G₂.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S))
          = lift g v ≫ ((φ.hom.hom ▷
              Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)) ≫
                snd G₂.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S))) :=
            Category.assoc _ _ _
        _ = lift g v ≫ snd G₁.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)) := by
            rw [whiskerRight_snd]
        _ = v := by rw [lift_snd]
        _ = lift (g ≫ φ.hom.hom) v ≫
              snd G₂.X (Over.mk ((AffineSpace (ULift.{u} (Fin n)) S) ↘ S)) := by
            rw [lift_snd]
  rw [hγ]
  exact hL v

end HodgeAtoms.Stack

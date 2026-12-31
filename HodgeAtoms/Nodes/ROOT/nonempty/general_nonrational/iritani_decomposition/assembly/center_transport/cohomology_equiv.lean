module

public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.DirectSum.Module

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- Pullback along an isomorphism of varieties is an equivalence on the total complex
cohomology. -/
theorem exists_cohomology_equiv_of_iso {A B : Over (Spec (CommRingCat.of ℂ))} (e : A ≅ B) :
    ∃ ε : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint A)) n) ≃ₗ[ℂ]
        (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint B)) n),
      ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
        (TopCat.ofHom (Point.continuousMap e.hom))) y := by
  let fTop : TopCat.of (ComplexPoint A) ⟶ TopCat.of (ComplexPoint B) :=
    TopCat.ofHom (Point.continuousMap e.hom)
  let gTop : TopCat.of (ComplexPoint B) ⟶ TopCat.of (ComplexPoint A) :=
    TopCat.ofHom (Point.continuousMap e.inv)
  have hcomp_A : fTop ≫ gTop = 𝟙 (TopCat.of (ComplexPoint A)) := by
    have hcont : (Point.continuousMap e.inv).comp (Point.continuousMap e.hom) =
        ContinuousMap.id (ComplexPoint A) := by
      ext z
      show Over.Hom.left ((z ≫ e.hom) ≫ e.inv) = Over.Hom.left z
      rw [Category.assoc, e.hom_inv_id, Category.comp_id]
    dsimp [fTop, gTop]
    rw [← TopCat.ofHom_comp, hcont, TopCat.ofHom_id]
  have hcomp_B : gTop ≫ fTop = 𝟙 (TopCat.of (ComplexPoint B)) := by
    have hcont : (Point.continuousMap e.hom).comp (Point.continuousMap e.inv) =
        ContinuousMap.id (ComplexPoint B) := by
      ext z
      show Over.Hom.left ((z ≫ e.inv) ≫ e.hom) = Over.Hom.left z
      rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    dsimp [fTop, gTop]
    rw [← TopCat.ofHom_comp, hcont, TopCat.ofHom_id]
  let HA := DirectSum ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint A)) n)
  let HB := DirectSum ℕ (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint B)) n)
  let P : HB →ₗ[ℂ] HA :=
    DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n fTop)
  let G : HA →ₗ[ℂ] HB :=
    DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n gTop)
  have hPG : P.comp G = LinearMap.id := by
    have hfamily : (fun n => (Singular.cohomologyMap ℂ n fTop).comp
        (Singular.cohomologyMap ℂ n gTop)) = fun _ => LinearMap.id := by
      funext n
      rw [← Singular.cohomologyMap_comp, hcomp_A, Singular.cohomologyMap_id]
    have h := DirectSum.lmap_comp (f := fun n => Singular.cohomologyMap ℂ n gTop)
      (g := fun n => Singular.cohomologyMap ℂ n fTop)
    dsimp [P, G]
    rw [← h, hfamily, DirectSum.lmap_id]
  have hGP : G.comp P = LinearMap.id := by
    have hfamily : (fun n => (Singular.cohomologyMap ℂ n gTop).comp
        (Singular.cohomologyMap ℂ n fTop)) = fun _ => LinearMap.id := by
      funext n
      rw [← Singular.cohomologyMap_comp, hcomp_B, Singular.cohomologyMap_id]
    have h := DirectSum.lmap_comp (f := fun n => Singular.cohomologyMap ℂ n fTop)
      (g := fun n => Singular.cohomologyMap ℂ n gTop)
    dsimp [G, P]
    rw [← h, hfamily, DirectSum.lmap_id]
  let ε : HA ≃ₗ[ℂ] HB :=
    { toFun := G
      invFun := P
      map_add' := G.map_add
      map_smul' := G.map_smul
      left_inv := fun x => by
        simpa using LinearMap.congr_fun hPG x
      right_inv := fun y => by
        simpa using LinearMap.congr_fun hGP y }
  refine ⟨ε, ?_⟩
  intro y
  rfl

end HodgeAtoms

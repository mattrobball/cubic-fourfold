module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

theorem pullbackMOverEq {S : Scheme} {G : Over S} [GrpObj G]
    {Y X : Scheme} (pY : Y ⟶ S) (p : X ⟶ S) (j : Y ⟶ X) (hj : j ≫ p = pY)
    (GjOver : G ⊗ Over.mk pY ⟶ G ⊗ Over.mk p)
    (hjFover : GjOver ≫ fst G (Over.mk p) = fst G (Over.mk pY))
    (hjQover : GjOver ≫ snd G (Over.mk p) =
      snd G (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p)) :
    (μ[G] ▷ Over.mk pY) ≫ GjOver =
      CartesianMonoidalCategory.lift (fst (G ⊗ G) (Over.mk pY))
        (snd (G ⊗ G) (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p)) ≫
        (μ[G] ▷ Over.mk p) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [Category.assoc, hjFover, hjQover]


theorem pullbackBOverEq {S : Scheme} {G : Over S} [GrpObj G]
    {Y X : Scheme} (pY : Y ⟶ S) (p : X ⟶ S) [ModObj G (Over.mk pY)]
    [ModObj G (Over.mk p)] (j : Y ⟶ X) (hj : j ≫ p = pY)
    (GjOver : G ⊗ Over.mk pY ⟶ G ⊗ Over.mk p)
    (hjFover : GjOver ≫ fst G (Over.mk p) = fst G (Over.mk pY))
    (hjQover : GjOver ≫ snd G (Over.mk p) =
      snd G (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p))
    (hjAover : ModObj.smul (M := G) (X := Over.mk pY) ≫
        (Over.homMk j hj : Over.mk pY ⟶ Over.mk p) =
      GjOver ≫ ModObj.smul (M := G) (X := Over.mk p)) :
    ((α_ G G (Over.mk pY)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk pY))) ≫
        GjOver =
      CartesianMonoidalCategory.lift (fst (G ⊗ G) (Over.mk pY))
        (snd (G ⊗ G) (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p)) ≫
        ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) := by
  have hαsndY : (α_ G G (Over.mk pY)).hom ≫ snd G (G ⊗ Over.mk pY) =
      (snd G G) ▷ Over.mk pY := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  have hαsndX : (α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p) =
      (snd G G) ▷ Over.mk p := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
  apply CartesianMonoidalCategory.hom_ext
  · simp [Category.assoc, hjFover, hjAover]
  · have hfg : ((snd G G) ▷ Over.mk pY) ≫ GjOver =
        CartesianMonoidalCategory.lift (fst (G ⊗ G) (Over.mk pY))
          (snd (G ⊗ G) (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p)) ≫
          ((snd G G) ▷ Over.mk p) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [Category.assoc, hjFover, hjQover]
    simp [Category.assoc, hjQover, hjAover]
    rw [reassoc_of% hαsndY, reassoc_of% hαsndX, reassoc_of% hfg]


theorem pullbackROverEq {S : Scheme} {G : Over S} [GrpObj G]
    {Y X : Scheme} (pY : Y ⟶ S) (p : X ⟶ S) (j : Y ⟶ X) (hj : j ≫ p = pY)
    (GjOver : G ⊗ Over.mk pY ⟶ G ⊗ Over.mk p)
    (hjFover : GjOver ≫ fst G (Over.mk p) = fst G (Over.mk pY))
    (hjQover : GjOver ≫ snd G (Over.mk p) =
      snd G (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p)) :
    ((α_ G G (Over.mk pY)).hom ≫ snd G (G ⊗ Over.mk pY)) ≫ GjOver =
      CartesianMonoidalCategory.lift (fst (G ⊗ G) (Over.mk pY))
        (snd (G ⊗ G) (Over.mk pY) ≫ (Over.homMk j hj : Over.mk pY ⟶ Over.mk p)) ≫
        ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [Category.assoc, hjFover, hjQover]


end HodgeAtoms

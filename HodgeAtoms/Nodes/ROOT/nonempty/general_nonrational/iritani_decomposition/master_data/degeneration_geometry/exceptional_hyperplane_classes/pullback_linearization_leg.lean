module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_linearization_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_linearization_square

public section

open AlgebraicGeometry CategoryTheory Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

theorem pullbackLinearizationLeg
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)] [IsLocallyNoetherian X]
    {Y : Scheme} (pY : Y ⟶ S) [ModObj G (Over.mk pY)] [IsLocallyNoetherian Y]
    (E : X.Modules)
    (lin : CoherentLinearizationGeneral (G := G) p E)
    (j : Y ⟶ X) (hj : j ≫ p = pY)
    (Gj : (G ⊗ Over.mk pY).left ⟶ (G ⊗ Over.mk p).left)
    (hjA : (ModObj.smul (M := G) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := G) (X := Over.mk p)).left)
    (hjQ : Gj ≫ (snd G (Over.mk p)).left =
      (snd G (Over.mk pY)).left ≫ j)
    (φ : (pullback (ModObj.smul (M := G) (X := Over.mk pY)).left).obj
      ((pullback j).obj E) ⟶ (pullback (snd G (Over.mk pY)).left).obj
        ((pullback j).obj E))
    (hφ : φ =
      (pullbackComp (ModObj.smul (M := G) (X := Over.mk pY)).left j).hom.app E ≫
      (pullbackCongr hjA).hom.app E ≫
      (pullbackComp Gj (ModObj.smul (M := G) (X := Over.mk p)).left).inv.app E ≫
      (pullback Gj).map lin.pullbackIso.hom ≫
      (pullbackComp Gj (snd G (Over.mk p)).left).hom.app E ≫
      (pullbackCongr hjQ).hom.app E ≫
      (pullbackComp (snd G (Over.mk pY)).left j).inv.app E)
    {W V : Scheme} (k : W ⟶ V)
    (f : W ⟶ (G ⊗ Over.mk pY).left) (g : V ⟶ (G ⊗ Over.mk p).left)
    (h : f ≫ Gj = k ≫ g)
    (sa : CommSq (f ≫ (ModObj.smul (M := G) (X := Over.mk pY)).left) k j
      (g ≫ (ModObj.smul (M := G) (X := Over.mk p)).left))
    (sq : CommSq (f ≫ (snd G (Over.mk pY)).left) k j
      (g ≫ (snd G (Over.mk p)).left)) :
    ((pullbackComp f (ModObj.smul (M := G) (X := Over.mk pY)).left).inv.app ((pullback j).obj E) ≫
        (pullback f).map φ ≫
        (pullbackComp f (snd G (Over.mk pY)).left).hom.app ((pullback j).obj E)) ≫
      (pullbackCompIsoOfCommSq sq).hom.app E =
      (pullbackCompIsoOfCommSq sa).hom.app E ≫
        (pullback k).map ((pullbackComp g (ModObj.smul (M := G) (X := Over.mk p)).left).inv.app E ≫
        (pullback g).map lin.pullbackIso.hom ≫
        (pullbackComp g (snd G (Over.mk p)).left).hom.app E) := by
  subst φ
  let aX := (ModObj.smul (M := G) (X := Over.mk p)).left
  let qX := (snd G (Over.mk p)).left
  let aY := (ModObj.smul (M := G) (X := Over.mk pY)).left
  let qY := (snd G (Over.mk pY)).left
  have ha : (f ≫ aY) ≫ j = (f ≫ Gj) ≫ aX := by
    rw [Category.assoc, hjA, ← Category.assoc]
  have hq : (f ≫ Gj) ≫ qX = (f ≫ qY) ≫ j := by
    rw [Category.assoc, hjQ, ← Category.assoc]
  exact pullbackLinearizationSquare j k g aX qX (f ≫ aY) (f ≫ qY) (f ≫ Gj) h
    ha hq sa sq E lin.pullbackIso.hom _
    (hyperplaneLinearization_push p pY E lin j hj Gj hjA hjQ f)

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import Mathlib.CategoryTheory.Yoneda
import StacksFrontier.AlgebraicGeometry.Spaces.AffineBaseChangeLocal
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

/-- The chart-fibre presheaf is the pullback of the two stored chart schemes over the algebraic space. -/
theorem chartFibrePresheaf_isPullback
    {X : AlgSpace.{u}}
    (A B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) :
    IsPullback
      (chartFibreFst A.object B.object ≫ A.chart.hom.hom)
      (chartFibreSnd A.object B.object ≫ B.chart.hom.hom)
      (A.chart.inv.hom ≫ homOfStrongTrans A.object.v)
      (B.chart.inv.hom ≫ homOfStrongTrans B.object.v) := by
      let α : A.object.V.obj ⟶ X.obj := homOfStrongTrans A.object.v
      let β : B.object.V.obj ⟶ X.obj := homOfStrongTrans B.object.v
      let fA : yoneda.obj A.U ⟶ X.obj := A.chart.inv.hom ≫ α
      let fB : yoneda.obj B.U ⟶ X.obj := B.chart.inv.hom ≫ β
      have hfA : yoneda.relativelyRepresentable fA :=
        X.property.representableDiagonal.relativelyRepresentable fA
      obtain ⟨W, _, _, hpb⟩ := hfA fB
      let CF := chartFibrePresheaf A.object B.object
      let fst' : CF ⟶ yoneda.obj A.U := chartFibreFst A.object B.object ≫ A.chart.hom.hom
      let snd' : CF ⟶ yoneda.obj B.U := chartFibreSnd A.object B.object ≫ B.chart.hom.hom
      have hchartA : A.chart.hom.hom ≫ A.chart.inv.hom = 𝟙 A.object.V.obj :=
        ObjectProperty.isoHom_inv_id_hom A.chart
      have hchartA' : A.chart.inv.hom ≫ A.chart.hom.hom = 𝟙 (yoneda.obj A.U) :=
        ObjectProperty.isoInv_hom_id_hom A.chart
      have hchartB : B.chart.hom.hom ≫ B.chart.inv.hom = 𝟙 B.object.V.obj :=
        ObjectProperty.isoHom_inv_id_hom B.chart
      have hchartB' : B.chart.inv.hom ≫ B.chart.hom.hom = 𝟙 (yoneda.obj B.U) :=
        ObjectProperty.isoInv_hom_id_hom B.chart
      have hw : fst' ≫ fA = snd' ≫ fB := by
        have hL : fst' ≫ fA = chartFibreFst A.object B.object ≫ α :=
          calc
            fst' ≫ fA =
                (chartFibreFst A.object B.object ≫ A.chart.hom.hom) ≫ (A.chart.inv.hom ≫ α) := rfl
            _ = chartFibreFst A.object B.object ≫ A.chart.hom.hom ≫ (A.chart.inv.hom ≫ α) :=
              Category.assoc _ _ _
            _ = chartFibreFst A.object B.object ≫ (A.chart.hom.hom ≫ A.chart.inv.hom) ≫ α :=
              congrArg (chartFibreFst A.object B.object ≫ ·) (Category.assoc _ _ _).symm
            _ = chartFibreFst A.object B.object ≫ 𝟙 _ ≫ α :=
              congrArg (chartFibreFst A.object B.object ≫ ·) (congrArg (· ≫ α) hchartA)
            _ = chartFibreFst A.object B.object ≫ α :=
              congrArg (chartFibreFst A.object B.object ≫ ·) (Category.id_comp _)
        have hR : snd' ≫ fB = chartFibreSnd A.object B.object ≫ β :=
          calc
            snd' ≫ fB =
                (chartFibreSnd A.object B.object ≫ B.chart.hom.hom) ≫ (B.chart.inv.hom ≫ β) := rfl
            _ = chartFibreSnd A.object B.object ≫ B.chart.hom.hom ≫ (B.chart.inv.hom ≫ β) :=
              Category.assoc _ _ _
            _ = chartFibreSnd A.object B.object ≫ (B.chart.hom.hom ≫ B.chart.inv.hom) ≫ β :=
              congrArg (chartFibreSnd A.object B.object ≫ ·) (Category.assoc _ _ _).symm
            _ = chartFibreSnd A.object B.object ≫ 𝟙 _ ≫ β :=
              congrArg (chartFibreSnd A.object B.object ≫ ·) (congrArg (· ≫ β) hchartB)
            _ = chartFibreSnd A.object B.object ≫ β :=
              congrArg (chartFibreSnd A.object B.object ≫ ·) (Category.id_comp _)
        rw [hL, hR]
        ext T p
        simp only [NatTrans.comp_app, chartFibreFst, chartFibreSnd]
        exact Pseudofunctor.ofPresheaf.eq_of_hom (X := T) p.iso.hom
      have hsq : IsPullback fst' snd' fA fB :=
        Stacks.CategoryTheory.isPullback_of_existsUnique_app hw fun T xA xB hcompat => by
          let a := ConcreteCategory.hom (A.chart.inv.hom.app T) xA
          let b := ConcreteCategory.hom (B.chart.inv.hom.app T) xB
          have hα : (α.app T) a =
              Pseudofunctor.ofPresheaf.objEquiv T
                ((A.object.v.app ⟨T⟩).toFunctor.obj ⟨⟨a⟩⟩) := rfl
          have hβ : (β.app T) b =
              Pseudofunctor.ofPresheaf.objEquiv T
                ((B.object.v.app ⟨T⟩).toFunctor.obj ⟨⟨b⟩⟩) := rfl
          have hA : (fA.app T) xA = (α.app T) a := by
            have happ : fA.app T = A.chart.inv.hom.app T ≫ α.app T := by
              change (A.chart.inv.hom ≫ α).app T = _
              exact NatTrans.comp_app A.chart.inv.hom α T
            exact (congr_arg (fun e : (yoneda.obj A.U).obj T ⟶ X.obj.obj T =>
              ConcreteCategory.hom e xA) happ).trans
              (ConcreteCategory.comp_apply (A.chart.inv.hom.app T) (α.app T) xA)
          have hB : (fB.app T) xB = (β.app T) b := by
            have happ : fB.app T = B.chart.inv.hom.app T ≫ β.app T := by
              change (B.chart.inv.hom ≫ β).app T = _
              exact NatTrans.comp_app B.chart.inv.hom β T
            exact (congr_arg (fun e : (yoneda.obj B.U).obj T ⟶ X.obj.obj T =>
              ConcreteCategory.hom e xB) happ).trans
              (ConcreteCategory.comp_apply (B.chart.inv.hom.app T) (β.app T) xB)
          have hImages : (α.app T) a = (β.app T) b :=
            (hA.symm.trans hcompat).trans hB
          let p : CF.obj T :=
            ⟨Discrete.mk a, Discrete.mk b,
              Pseudofunctor.ofPresheaf.isoMk (X := T) ((hα.symm.trans hImages).trans hβ)⟩
          have hcancelA (z : A.object.V.obj.obj T) :
              ConcreteCategory.hom (A.chart.inv.hom.app T)
                (ConcreteCategory.hom (A.chart.hom.hom.app T) z) = z := by
            have hcomp := NatTrans.comp_app A.chart.hom.hom A.chart.inv.hom T
            have happ := congr_arg (fun η : A.object.V.obj ⟶ A.object.V.obj => η.app T) hchartA
            have hid := NatTrans.id_app A.object.V.obj T
            have hfun : A.chart.hom.hom.app T ≫ A.chart.inv.hom.app T = 𝟙 _ :=
              (hcomp.symm.trans happ).trans hid
            exact (ConcreteCategory.comp_apply (A.chart.hom.hom.app T)
              (A.chart.inv.hom.app T) z).symm.trans
              ((congr_arg (fun e : A.object.V.obj.obj T ⟶ A.object.V.obj.obj T =>
                ConcreteCategory.hom e z) hfun).trans
                (CategoryTheory.id_apply (X := A.object.V.obj.obj T) z))
          have hcancelB (z : B.object.V.obj.obj T) :
              ConcreteCategory.hom (B.chart.inv.hom.app T)
                (ConcreteCategory.hom (B.chart.hom.hom.app T) z) = z := by
            have hcomp := NatTrans.comp_app B.chart.hom.hom B.chart.inv.hom T
            have happ := congr_arg (fun η : B.object.V.obj ⟶ B.object.V.obj => η.app T) hchartB
            have hid := NatTrans.id_app B.object.V.obj T
            have hfun : B.chart.hom.hom.app T ≫ B.chart.inv.hom.app T = 𝟙 _ :=
              (hcomp.symm.trans happ).trans hid
            exact (ConcreteCategory.comp_apply (B.chart.hom.hom.app T)
              (B.chart.inv.hom.app T) z).symm.trans
              ((congr_arg (fun e : B.object.V.obj.obj T ⟶ B.object.V.obj.obj T =>
                ConcreteCategory.hom e z) hfun).trans
                (CategoryTheory.id_apply (X := B.object.V.obj.obj T) z))
          have hbackA : ConcreteCategory.hom (A.chart.hom.hom.app T) a = xA := by
            have hcomp := NatTrans.comp_app A.chart.inv.hom A.chart.hom.hom T
            have happ := congr_arg
              (fun η : yoneda.obj A.U ⟶ yoneda.obj A.U => η.app T) hchartA'
            have hid := NatTrans.id_app (yoneda.obj A.U) T
            have hfun : A.chart.inv.hom.app T ≫ A.chart.hom.hom.app T = 𝟙 _ :=
              (hcomp.symm.trans happ).trans hid
            exact (ConcreteCategory.comp_apply (A.chart.inv.hom.app T)
              (A.chart.hom.hom.app T) xA).symm.trans
              ((congr_arg (fun e : (yoneda.obj A.U).obj T ⟶ (yoneda.obj A.U).obj T =>
                ConcreteCategory.hom e xA) hfun).trans
                (CategoryTheory.id_apply (X := (yoneda.obj A.U).obj T) xA))
          have hbackB : ConcreteCategory.hom (B.chart.hom.hom.app T) b = xB := by
            have hcomp := NatTrans.comp_app B.chart.inv.hom B.chart.hom.hom T
            have happ := congr_arg
              (fun η : yoneda.obj B.U ⟶ yoneda.obj B.U => η.app T) hchartB'
            have hid := NatTrans.id_app (yoneda.obj B.U) T
            have hfun : B.chart.inv.hom.app T ≫ B.chart.hom.hom.app T = 𝟙 _ :=
              (hcomp.symm.trans happ).trans hid
            exact (ConcreteCategory.comp_apply (B.chart.inv.hom.app T)
              (B.chart.hom.hom.app T) xB).symm.trans
              ((congr_arg (fun e : (yoneda.obj B.U).obj T ⟶ (yoneda.obj B.U).obj T =>
                ConcreteCategory.hom e xB) hfun).trans
                (CategoryTheory.id_apply (X := (yoneda.obj B.U).obj T) xB))
          have hsplitA (q : CF.obj T) :
              (fst'.app T) q =
                ConcreteCategory.hom (A.chart.hom.hom.app T) q.fst.as := by
            have happ : fst'.app T =
                (chartFibreFst A.object B.object).app T ≫ A.chart.hom.hom.app T := by
              change (chartFibreFst A.object B.object ≫ A.chart.hom.hom).app T = _
              exact NatTrans.comp_app (chartFibreFst A.object B.object) A.chart.hom.hom T
            have hread : ((chartFibreFst A.object B.object).app T) q = q.fst.as := by
              simp only [chartFibreFst, ConcreteCategory.hom_ofHom]
              rfl
            exact ((congr_arg (fun e : CF.obj T ⟶ (yoneda.obj A.U).obj T =>
              ConcreteCategory.hom e q) happ).trans
              (ConcreteCategory.comp_apply ((chartFibreFst A.object B.object).app T)
                (A.chart.hom.hom.app T) q)).trans
              (congr_arg (fun z => ConcreteCategory.hom (A.chart.hom.hom.app T) z) hread)
          have hsplitB (q : CF.obj T) :
              (snd'.app T) q =
                ConcreteCategory.hom (B.chart.hom.hom.app T) q.snd.as := by
            have happ : snd'.app T =
                (chartFibreSnd A.object B.object).app T ≫ B.chart.hom.hom.app T := by
              change (chartFibreSnd A.object B.object ≫ B.chart.hom.hom).app T = _
              exact NatTrans.comp_app (chartFibreSnd A.object B.object) B.chart.hom.hom T
            have hread : ((chartFibreSnd A.object B.object).app T) q = q.snd.as := by
              simp only [chartFibreSnd, ConcreteCategory.hom_ofHom]
              rfl
            exact ((congr_arg (fun e : CF.obj T ⟶ (yoneda.obj B.U).obj T =>
              ConcreteCategory.hom e q) happ).trans
              (ConcreteCategory.comp_apply ((chartFibreSnd A.object B.object).app T)
                (B.chart.hom.hom.app T) q)).trans
              (congr_arg (fun z => ConcreteCategory.hom (B.chart.hom.hom.app T) z) hread)
          refine ⟨p, ⟨⟨?_, ?_⟩, ?_⟩⟩
          · exact (hsplitA p).trans hbackA
          · exact (hsplitB p).trans hbackB
          · intro q hq
            obtain ⟨hqA, hqB⟩ := hq
            obtain ⟨qf, qs, qi⟩ := q
            have hqa : qf.as = a :=
              (hcancelA qf.as).symm.trans
                (congr_arg (ConcreteCategory.hom (A.chart.inv.hom.app T))
                  ((hsplitA (⟨qf, qs, qi⟩ : CF.obj T)).symm.trans hqA))
            have hqb : qs.as = b :=
              (hcancelB qs.as).symm.trans
                (congr_arg (ConcreteCategory.hom (B.chart.inv.hom.app T))
                  ((hsplitB (⟨qf, qs, qi⟩ : CF.obj T)).symm.trans hqB))
            cases Discrete.ext hqa
            cases Discrete.ext hqb
            have hiso : qi = p.iso := Iso.ext (Subsingleton.elim qi.hom p.iso.hom)
            cases hiso
            rfl
      exact hsq

end HodgeAtoms.Stack

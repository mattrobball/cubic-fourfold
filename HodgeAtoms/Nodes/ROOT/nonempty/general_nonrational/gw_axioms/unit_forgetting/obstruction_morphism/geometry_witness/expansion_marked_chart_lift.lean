module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
theorem expansion_marked_chart_lift {S T : Scheme.{u}} {n : ℕ}
    (A : MarkedCurveFamily S n) (g : T ⟶ S)
    (Q : PointedPrestableFamily T n)
    (b : A.pullback g ≅ MarkedCurveFamily.ofPointed Q)
    (d : SplitEpi A.space.hom.hom) (δ : T ⟶ Q.total)
    (hδ : δ ≫ Q.toBase = 𝟙 T)
    (h : yoneda.map δ ≫ b.inv.1.left.hom ≫ pullback.fst A.space.hom.hom (yoneda.map g)
      = yoneda.map g ≫ d.section_) :
    (d.pullback (yoneda.map g)).section_ ≫ b.hom.1.left.hom = yoneda.map δ := by
  have hsec : (d.pullback (yoneda.map g)).section_ =
      yoneda.map δ ≫ b.inv.1.left.hom := by
    apply pullback.hom_ext
    · rw [SplitEpi.pullback_section_fst, Category.assoc]
      exact h.symm
    · rw [(d.pullback (yoneda.map g)).id]
      have hb : b.inv.1.left.hom ≫
          pullback.snd A.space.hom.hom (yoneda.map g) = yoneda.map Q.toBase :=
        congrArg InducedCategory.Hom.hom (Over.w b.inv.1)
      rw [Category.assoc, hb, ← yoneda.map_comp, hδ]
      simp
  have hcomp : b.inv.1.left.hom ≫ b.hom.1.left.hom = 𝟙 (yoneda.obj Q.total) :=
    congrArg
      (fun f : MarkedCurveFamily.ofPointed Q ⟶ MarkedCurveFamily.ofPointed Q => f.1.left.hom)
      b.inv_hom_id
  rw [hsec, Category.assoc, hcomp]
  simp

end HodgeAtoms.Stack

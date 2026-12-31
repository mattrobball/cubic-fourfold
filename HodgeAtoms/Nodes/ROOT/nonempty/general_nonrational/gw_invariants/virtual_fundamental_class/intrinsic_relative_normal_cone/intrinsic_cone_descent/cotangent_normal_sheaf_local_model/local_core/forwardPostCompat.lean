module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPostUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

variable {Base : Scheme.{0}} {X Y W : StackInGroupoids.{0}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {Pm Pn : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (Lm : StructureSheafLinearPicardStack J O Pm)
  (Ln : StructureSheafLinearPicardStack J O Pn)
  (H : PicardStackMorphism Pm Pn
    (fun c => Lm.monoidal c.as.unop) (fun c => Ln.monoidal c.as.unop)
    (fun c => Lm.symmetric c.as.unop) (fun c => Ln.symmetric c.as.unop)
    (fun f => Lm.restrictionMonoidal f) (fun f => Ln.restrictionMonoidal f))
  (hH : PicardStackScalarCompatibility Lm Ln H)
  (V : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
  (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V.obj w).base))
  (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (b : ∀ w, (V.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))

include hH in
set_option backward.isDefEq.respectTransparency false in
theorem chartForwardPostCompat (Rm : C ⥤ Pm.CoGrothendieck) (Rn : C ⥤ Pn.CoGrothendieck)
    (hm : IsPicardUnitSection Lm Rm) (hn : IsPicardUnitSection Ln Rn)
    (h : ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pm) B Lm E u Rm V b r) :
    ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pn) B Ln E u Rn
      (V ⋙ map H.toStrongTrans) b r := by
  obtain ⟨d, d0, δ, h1, h2, h3, hcoh, hum⟩ := h.comparisons
  obtain ⟨η, hη⟩ := chartForwardPostUnit Lm Ln H Rm Rn hm hn
  have hcompHEq : ∀ {a b c a' b' c' : Pn.CoGrothendieck} {f : a ⟶ b} {f' : a' ⟶ b'}
      {g : b ⟶ c} {g' : b' ⟶ c'}, HEq f f' → HEq g g' → a = a' → b = b' → c = c' →
      HEq (f ≫ g) (f' ≫ g') := by
    intro a b c a' b' c' f f' g g' hf hg ha hb hc
    subst ha hb hc
    exact heq_of_eq (by rw [eq_of_heq hf, eq_of_heq hg])
  refine ⟨⟨normalScalarPostcomposeCmp B Lm Ln H hH V r d,
    normalScalarPostcomposeZeroCmp B Lm Ln H V d0,
    Functor.isoWhiskerRight δ (map H.toStrongTrans) ≪≫
      Functor.isoWhiskerLeft (map u ⋙ E) η, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w t
    rw [normalScalarPostcomposeCmp_hom_base]
    exact h1 w t
  · intro w
    rw [normalScalarPostcomposeZeroCmp_hom_base]
    exact h2 w
  · intro w
    have hηb := hη (V.obj w).base
    have hmapped : HEq ((map H.toStrongTrans).map (d0 w).hom)
        ((map H.toStrongTrans).map (δ.hom.app ((map ρ).obj w) ≫ Rm.map (b w).inv)) :=
      Functor.map_heq (map H.toStrongTrans) rfl (hm.obj (V.obj w).base).symm (h3 w)
    rw [Functor.map_comp] at hmapped
    have hcomp1 := hcompHEq hmapped hηb.symm rfl
      (congrArg (map H.toStrongTrans).obj (hm.obj (V.obj w).base).symm)
      (hn.obj (V.obj w).base).symm
    have key : (((map H.toStrongTrans).map (δ.hom.app ((map ρ).obj w)) ≫
          (map H.toStrongTrans).map (Rm.map (b w).inv)) ≫ η.hom.app (V.obj w).base) =
        (map H.toStrongTrans).map (δ.hom.app ((map ρ).obj w)) ≫
          η.hom.app (E.obj ((map u).obj ((map ρ).obj w))) ≫ Rn.map (b w).inv := by
      rw [Category.assoc]
      congr 1
      exact η.hom.naturality (b w).inv
    rw [normalScalarPostcomposeZeroCmp_hom]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.comp_obj, Category.assoc]
    exact hcomp1.trans (heq_of_eq key)
  · exact normalScalarPostcompose_coherence B Lm Ln H hH V r d d0 hcoh
  · exact normalScalarPostcompose_unitMul B Lm Ln H hH V r d hum

end HodgeAtoms.Stack.CotangentLocal

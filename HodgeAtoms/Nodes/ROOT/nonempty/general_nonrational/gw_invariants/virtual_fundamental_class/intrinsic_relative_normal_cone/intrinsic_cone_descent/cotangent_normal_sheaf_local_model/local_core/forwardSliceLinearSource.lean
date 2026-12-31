module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourcePostcompose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardForgetSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearPost
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory Bicategory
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
  {P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (L : StructureSheafLinearPicardStack J O P) (q : C)
  {K : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat}
  (M : StructureSheafLinearPicardStack (J.over q) (O.over q) K)
  (c : K ⟶ P.over q)
  (V : W.toSchPseudofunctor.CoGrothendieck ⥤ K.CoGrothendieck)
  (r : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V.obj w).base.left))
  (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (b : ∀ w, (V.obj w).base.left ≅ E.obj ((map u).obj ((map ρ).obj w)))

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardSliceLinearSource
    (B₀ : C ⥤ Scheme.{0})
    (θ : E ⋙ B₀ ≅ Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
    (t : Y.toSchPseudofunctor.CoGrothendieck) (ht : IsTerminal t)
    (j : E.obj ((map u).obj t) ⟶ q)
    (hb : ∀ w (f : (map ρ).obj w ⟶ t),
      (b w).hom ≫ E.map ((map u).map f) ≫ j = (V.obj w).base.hom)
    (R : C ⥤ P.CoGrothendieck) (hR : IsPicardUnitSection L R) :
    let N := chartPicardRestrictedLinear q P L
    (∃ H : PicardStackMorphism K (P.over q)
        (fun x => M.monoidal x.as.unop) (fun x => N.monoidal x.as.unop)
        (fun x => M.symmetric x.as.unop) (fun x => N.symmetric x.as.unop)
        (fun f => M.restrictionMonoidal f) (fun f => N.restrictionMonoidal f),
      Nonempty (PicardStackScalarCompatibility M N H) ∧ Nonempty (c ≅ H.toStrongTrans)) →
    (∀ (D : Y.toSchPseudofunctor.CoGrothendieck ⥤ Over q)
      (κ : D ⋙ Over.forget q ⋙ B₀ ≅ Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor)
      (β : ∀ w, (V.obj w).base ≅ D.obj ((map ρ).obj w))
      (R' : Over q ⥤ K.CoGrothendieck), IsPicardUnitSection M R' →
      (∀ w, B₀.map (β w).hom.left ≫ κ.hom.app ((map ρ).obj w) =
        B₀.map (b w).hom ≫ θ.hom.app ((map u).obj ((map ρ).obj w))) →
      ChartForwardScalarSource (X := Y) (Y := Y) (W := W) (P := K)
        B M D (𝟙 Y.toSchPseudofunctor) R' V β r) →
    ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := P) B L E u R
      ((V ⋙ map c ⋙ sliceTotalComparison P q) ⋙
        CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget P) q) b r := by
  intro N hc h
  obtain ⟨H, ⟨hH⟩, ⟨γ⟩⟩ := hc
  obtain ⟨Rm, hm⟩ := exists_picardTotalUnit M
  obtain ⟨Rn, hn⟩ := exists_picardTotalUnit N
  let τ : map u ⋙ E ⟶ (Functor.const _).obj q :=
    { app := fun y => (map u ⋙ E).map (ht.from y) ≫ j
      naturality := by
        intro i k f
        rw [← Functor.map_comp_assoc, ht.hom_ext (f ≫ ht.from k) (ht.from i)]
        exact (Category.comp_id _).symm }
  let D := Over.lift (map u ⋙ E) τ
  let β : ∀ w, (V.obj w).base ≅ D.obj ((map ρ).obj w) :=
    fun w => Over.isoMk (b w) (hb w (ht.from _))
  let κ : D ⋙ Over.forget q ⋙ B₀ ≅ Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor :=
    Functor.isoWhiskerLeft (map u) θ
  refine chartForwardForgetSlice (X := X) (Y := Y) (W := W)
    B L q (V ⋙ map c) r u E b τ β (fun _ => rfl) R Rn hR hn ?_
  exact chartForwardLinearPost (X := Y) (Y := Y) (W := W)
    B M N H hH V r (𝟙 Y.toSchPseudofunctor) D β c γ Rm Rn hm hn (h D κ β Rm hm (fun _ => rfl))

end HodgeAtoms.Stack.CotangentLocal

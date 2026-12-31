module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardConjugation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack
namespace CotangentLocal


variable {Base : Scheme.{0}} {Y W X : StackInGroupoids.{0}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {Pm : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (Lm : StructureSheafLinearPicardStack J O Pm)
  (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (R_D : C ⥤ Pm.CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardTransferComp {D H : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (f : W.toSchPseudofunctor ⟶ D) (g : D ⟶ H)
    {I K : Type*} [Category* I] [Category* K]
    (m : H.CoGrothendieck ⥤ I) (l : I ⥤ K) (Ψ : K ⥤ Pm.CoGrothendieck)
    (V : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
    (α : map f ⋙ map g ⋙ m ⋙ l ⋙ Ψ ≅ V) :
    let V₁ := (map (f ≫ g) ⋙ (m ⋙ l)) ⋙ Ψ
    ∀ (r₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
        O.obj.obj (op (V₁.obj w).base))
      (b₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
        (V₁.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w))),
      IsPicardUnitSection Lm R_D →
      ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pm) B Lm E u R_D V
        (fun w => (Pseudofunctor.CoGrothendieck.forget Pm).mapIso (α.app w).symm ≪≫ b₁ w)
        (fun w t => O.obj.map (α.inv.app w).base.op (r₁ w t)) →
      ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pm) B Lm E u R_D V₁ b₁ r₁ := by
  intro V₁ r₁ b₁ hR h
  obtain ⟨a, ha⟩ := chartForwardLiftIso f g (m ⋙ l) Ψ V α
  refine chartForwardTransfer (X := X) (Y := Y) (W := W) B Lm V₁ V a r₁ u E R_D b₁ hR ?_
  have hb : (fun w => (Pseudofunctor.CoGrothendieck.forget Pm).mapIso (a.app w).symm ≪≫ b₁ w) =
      (fun w => (Pseudofunctor.CoGrothendieck.forget Pm).mapIso (α.app w).symm ≪≫ b₁ w) := by
    funext w
    apply Iso.ext
    change (a.inv.app w).base ≫ _ = (α.inv.app w).base ≫ _
    rw [ha]
  have hr : (fun w t => O.obj.map (a.inv.app w).base.op (r₁ w t)) =
      (fun w t => O.obj.map (α.inv.app w).base.op (r₁ w t)) := by
    funext w t
    rw [ha]
    rfl
  rw [hb, hr]
  exact h

end CotangentLocal
end HodgeAtoms.Stack

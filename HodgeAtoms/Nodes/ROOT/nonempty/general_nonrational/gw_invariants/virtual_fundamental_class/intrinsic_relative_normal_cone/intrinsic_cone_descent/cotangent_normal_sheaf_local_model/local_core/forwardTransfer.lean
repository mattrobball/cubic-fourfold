module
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
  (V₁ V₂ : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
  (α : V₁ ≅ V₂)
  (r₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V₁.obj w).base))
  (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (R_D : C ⥤ Pm.CoGrothendieck)
  (b₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    (V₁.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardTransfer (hR : IsPicardUnitSection Lm R_D)
    (h : ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pm) B Lm E u R_D V₂
      (fun w => (Pseudofunctor.CoGrothendieck.forget Pm).mapIso (α.app w).symm ≪≫ b₁ w)
      (fun w t => O.obj.map (α.inv.app w).base.op (r₁ w t))) :
    ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pm) B Lm E u R_D V₁ b₁ r₁ := by
  refine chartForwardSourceConjugate (X := X) (Y := Y) (W := W)
    B Lm V₁ V₂ α r₁ _ u E R_D _ b₁ hR ?_ ?_ h
  · intro w
    change _ = (α.hom.app w).base ≫ (α.inv.app w).base ≫ (b₁ w).hom
    have hc : (α.hom.app w).base ≫ (α.inv.app w).base = 𝟙 _ :=
      congrArg (fun f => f.base) (α.app w).hom_inv_id
    rw [← Category.assoc, hc, Category.id_comp]
  · intro w t
    have hc : (α.hom.app w).base ≫ (α.inv.app w).base = 𝟙 _ :=
      congrArg (fun f => f.base) (α.app w).hom_inv_id
    symm
    refine (O.obj.map_comp_apply (α.inv.app w).base.op (α.hom.app w).base.op _).symm.trans ?_
    change O.obj.map ((α.hom.app w).base ≫ (α.inv.app w).base).op _ = _
    rw [hc]
    exact O.obj.map_id_apply _ _

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardLiftIso {A D H : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (f : A ⟶ D) (g : D ⟶ H)
    {I K : Type*} [Category* I] [Category* K]
    (n : H.CoGrothendieck ⥤ I) (Ψ : I ⥤ K) (V : A.CoGrothendieck ⥤ K)
    (a : map f ⋙ map g ⋙ n ⋙ Ψ ≅ V) :
    ∃ a' : (map (f ≫ g) ⋙ n) ⋙ Ψ ≅ V, ∀ w, a'.inv.app w = a.inv.app w := by
  have h : ∀ {x y : A.CoGrothendieck} (k : x ⟶ y),
      (map (f ≫ g)).map k = (map f ⋙ map g).map k := by
    intro x y k
    simpa using CategoryTheory.Functor.congr_hom (Pseudofunctor.CoGrothendieck.map_comp_eq f g) k
  refine ⟨NatIso.ofComponents (fun w => a.app w) ?_, fun _ => rfl⟩
  intro x y k
  change Ψ.map (n.map ((map (f ≫ g)).map k)) ≫ a.hom.app y = a.hom.app x ≫ V.map k
  rw [h]
  exact a.hom.naturality k

end CotangentLocal
end HodgeAtoms.Stack

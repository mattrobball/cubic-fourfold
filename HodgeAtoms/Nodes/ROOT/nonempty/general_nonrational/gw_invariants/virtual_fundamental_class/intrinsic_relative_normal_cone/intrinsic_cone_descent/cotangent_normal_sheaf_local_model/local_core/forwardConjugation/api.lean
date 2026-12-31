module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourceConjugate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardConjugateBase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourceConjugate.api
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
  (r₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V₂.obj w).base))
variable (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (R_D : C ⥤ Pm.CoGrothendieck)
  (b₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    (V₂.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))
  (b₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    (V₁.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardSourceConjugate
    (hR : IsPicardUnitSection Lm R_D)
    (hb : ∀ w, (b₁ w).hom = (α.hom.app w).base ≫ (b₂ w).hom)
    (hr : ∀ w t, r₁ w t = O.obj.map (α.hom.app w).base.op (r₂ w t))
    (h : ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pm) B Lm E u R_D V₂ b₂ r₂) :
    ChartForwardScalarSource (X := X) (Y := Y) (W := W) (P := Pm) B Lm E u R_D V₁ b₁ r₁ := by
  have eb : b₁ = conjugateBaseIso V₁ V₂ α u E b₂ := funext fun w => Iso.ext (hb w)
  subst b₁
  obtain ⟨d, d₀, δ, hd, hd₀, he, hc, hm⟩ := h.comparisons
  have hz : ∀ w, r₁ w 0 = 0 := by
    intro w
    obtain ⟨h0, _⟩ := ((normalGlobalScalarCoherence_iff B Lm V₂ r₂ d d₀).mp hc).1 w
    rw [hr, h0]
    exact map_zero (O.obj.map (α.hom.app w).base.op).hom
  exact ⟨conjugateCmp B Lm V₁ V₂ α r₁ r₂ hr d,
    conjugateZeroCmp B Lm V₁ V₂ α r₁ d₀ hz, conjugateδ B V₁ V₂ α u E R_D δ,
    conjugate_base B Lm V₁ V₂ α r₁ r₂ hr d u E b₂ hd,
    conjugate_base_zero B Lm V₁ V₂ α r₁ d₀ hz u E b₂ hd₀,
    conjugate_heq B Lm V₁ V₂ α r₁ d₀ hz u E R_D δ b₂ hR he,
    conjugate_coherence B Lm V₁ V₂ α r₁ r₂ hr d d₀ hz hc,
    conjugate_unitMul B Lm V₁ V₂ α r₁ r₂ hr d hm⟩

end CotangentLocal
end HodgeAtoms.Stack

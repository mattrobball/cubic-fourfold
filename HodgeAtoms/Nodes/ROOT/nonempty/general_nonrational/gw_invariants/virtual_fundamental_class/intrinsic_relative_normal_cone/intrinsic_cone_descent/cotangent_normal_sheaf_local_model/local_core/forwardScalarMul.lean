module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarIterate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
public noncomputable section
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y W ρ pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Faithful]
    (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      let y := n.obj z
      n.obj ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
    (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
      let y := n.obj ((map q).obj w)
      n.obj ((map q).obj ⟨w.base, (B.m w.base r).obj w.fiber⟩) ≅
        ⟨y.base, (L.scalar y.base (s ((map q).obj w) r)).obj y.fiber⟩)
    (a : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      B.m T r ⋙ (q.app ⟨op T⟩).toFunctor ≅ (q.app ⟨op T⟩).toFunctor ⋙ A.m T r)
    (ha : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
      n.map ((ι Z.toSchPseudofunctor w.base).map ((a w.base r).hom.app w.fiber)) ≫
        (c ((map q).obj w) r).hom = (d w r).hom)

set_option backward.isDefEq.respectTransparency false in
include ha in
theorem chartActionScalarMul
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (hC : normalGlobalScalarCoherence A L n s c c₀)
    (hA : normalGlobalScalarUnitMulCoherence A L n s c)
    (hB : normalGlobalScalarUnitMulCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d)
    (T : Scheme.{0}) (r t : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    (a T (r * t)).hom.app x ≫ (A.assocIso T r t).hom.app ((q.app ⟨op T⟩).toFunctor.obj x) =
      (q.app ⟨op T⟩).toFunctor.map ((B.assocIso T r t).hom.app x) ≫
        (a T r).hom.app ((B.m T t).obj x) ≫ (A.m T r).map ((a T t).hom.app x) := by
  let w : W.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  let z := (map q).obj w
  let wt : W.toSchPseudofunctor.CoGrothendieck := ⟨T, (B.m T t).obj x⟩
  let zt : Z.toSchPseudofunctor.CoGrothendieck := ⟨T, (A.m T t).obj z.fiber⟩
  obtain ⟨h, g, f⟩ := chartScalarIterationComparison A B q L n s c d a ha hA hB T r t x
  have hi := chartActionLiftIterate A B q L n s c d a ha c₀ hC T r t x h g
  rw [hi] at f
  have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := Z.toSchPseudofunctor) T
  have := normalPicardScaledArrowFrom_isIso L (c z t) (s z r) (s zt r) h
  apply (ι Z.toSchPseudofunctor T).map_injective
  apply n.map_injective
  simp only [Functor.map_comp, ← coGrothendieckMap_map_ι]
  apply (cancel_mono ((c zt r).hom ≫
    normalPicardScaledArrowFrom L (c z t).hom (s z r) (s zt r) h)).mp
  simp only [Category.assoc]
  exact f

end HodgeAtoms.Stack.CotangentLocal

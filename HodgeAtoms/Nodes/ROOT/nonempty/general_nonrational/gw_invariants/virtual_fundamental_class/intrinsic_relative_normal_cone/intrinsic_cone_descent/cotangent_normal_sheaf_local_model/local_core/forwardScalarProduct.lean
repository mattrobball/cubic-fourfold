module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarVertical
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

theorem chartCompareCommonPostcomposition {C : Type*} [Category* C]
    {x y z b : C} {a : x ⟶ y} {c : y ⟶ z} {d : x ⟶ z} (ha : a ≫ c = d)
    {H I J : Prop} (m : H → (z ⟶ b)) (u : I → (y ⟶ b)) (v : J → (x ⟶ b))
    (hu : ∃ h i, c ≫ m h = u i) (hv : ∃ h j, d ≫ m h = v j) :
    ∃ i j, a ≫ u i = v j := by
  obtain ⟨h, i, e⟩ := hu
  obtain ⟨_, j, f⟩ := hv
  exact ⟨i, j, by rw [← e, ← Category.assoc, ha]; exact f⟩

set_option backward.isDefEq.respectTransparency false in
include ha in
omit [n.Faithful] in
theorem chartScalarIterationComparison
    (hA : normalGlobalScalarUnitMulCoherence A L n s c)
    (hB : normalGlobalScalarUnitMulCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d)
    (T : Scheme.{0}) (r t : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    let w : W.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
    let z := (map q).obj w
    let wt : W.toSchPseudofunctor.CoGrothendieck := ⟨T, (B.m T t).obj x⟩
    let zt : Z.toSchPseudofunctor.CoGrothendieck := ⟨T, (A.m T t).obj z.fiber⟩
    ∃ (h : s zt r = O.obj.map (c z t).hom.base.op (s z r))
      (g : s ((map q).obj wt) r = O.obj.map (d w t).hom.base.op (s z r)),
      n.map ((ι Z.toSchPseudofunctor T).map ((a T (r*t)).hom.app x)) ≫
        n.map ((ι Z.toSchPseudofunctor T).map ((A.assocIso T r t).hom.app z.fiber)) ≫
        (c zt r).hom ≫ normalPicardScaledArrowFrom L (c z t).hom (s z r) (s zt r) h =
      n.map ((map q).map ((ι W.toSchPseudofunctor T).map ((B.assocIso T r t).hom.app x))) ≫
        (d wt r).hom ≫ normalPicardScaledArrowFrom L (d w t).hom (s z r) (s ((map q).obj wt) r) g := by
  intro w z wt zt
  let y := n.obj z
  let scaled (v : O.obj.obj (op y.base)) : P.CoGrothendieck :=
    ⟨y.base, (L.scalar y.base v).obj y.fiber⟩
  exact chartCompareCommonPostcomposition (ha w (r*t))
    (fun hm : s z (r*t) = s z r * s z t =>
      eqToHom (congrArg scaled hm) ≫
        (ι P y.base).map ((L.scalarMul y.base (s z r) (s z t)).hom.app y.fiber))
    (fun h : s zt r = O.obj.map (c z t).hom.base.op (s z r) =>
      n.map ((ι Z.toSchPseudofunctor T).map ((A.assocIso T r t).hom.app z.fiber)) ≫
      (c zt r).hom ≫ normalPicardScaledArrowFrom L (c z t).hom (s z r) (s zt r) h)
    (fun g : s ((map q).obj wt) r = O.obj.map (d w t).hom.base.op (s z r) =>
      n.map ((map q).map ((ι W.toSchPseudofunctor T).map ((B.assocIso T r t).hom.app x))) ≫
      (d wt r).hom ≫ normalPicardScaledArrowFrom L (d w t).hom (s z r) (s ((map q).obj wt) r) g)
    (((normalGlobalScalarUnitMulCoherence_iff _ _ _ _ _).mp hA).2 z r t)
    (((normalGlobalScalarUnitMulCoherence_iff _ _ _ _ _).mp hB).2 w r t)

end HodgeAtoms.Stack.CotangentLocal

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

theorem normalPicardScaledArrowFrom_factor
    {x y z : P.CoGrothendieck} (f : x ⟶ y) (g : y ⟶ z) (k : x ⟶ z) (hk : f ≫ g = k)
    (u : O.obj.obj (op z.base)) (t : O.obj.obj (op y.base)) (r : O.obj.obj (op x.base))
    (hg : t = O.obj.map g.base.op u) (hf : r = O.obj.map f.base.op t)
    (h : r = O.obj.map k.base.op u) :
    normalPicardScaledArrowFrom L k u r h =
      normalPicardScaledArrowFrom L f t r hf ≫ normalPicardScaledArrowFrom L g u t hg := by
  subst k
  exact normalPicardScaledArrowFrom_comp L f g u t r hg hf h

set_option backward.isDefEq.respectTransparency false in
omit [n.Faithful] in
theorem chartActionScalarVerticalNaturality
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (hC : normalGlobalScalarCoherence A L n s c c₀)
    (T : Scheme.{0}) (r : Γ(T, ⊤)) {x y : Z.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    let k := (ι Z.toSchPseudofunctor T).map f
    ∃ h : s ⟨T,x⟩ r = O.obj.map (n.map k).base.op (s ⟨T,y⟩ r),
      n.map ((ι Z.toSchPseudofunctor T).map ((A.m T r).map f)) ≫ (c ⟨T,y⟩ r).hom =
        (c ⟨T,x⟩ r).hom ≫ normalPicardScaledArrowFrom L (n.map k) (s ⟨T,y⟩ r) (s ⟨T,x⟩ r) h := by
  obtain ⟨h, e⟩ := ((normalGlobalScalarCoherence_iff _ _ _ _ _ _).mp hC).2
    ((ι Z.toSchPseudofunctor T).map f) r
  exact ⟨h, (congrArg (fun g => n.map g ≫ (c ⟨T,y⟩ r).hom)
    (normalActionScaledArrow_vertical_general A T r f).symm).trans e⟩

set_option backward.isDefEq.respectTransparency false in
include ha in
omit [n.Faithful] in
theorem chartActionLiftIterate
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (hC : normalGlobalScalarCoherence A L n s c c₀)
    (T : Scheme.{0}) (r t : Γ(T, ⊤)) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
  let w : W.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  let z := (map q).obj w
  let wt : W.toSchPseudofunctor.CoGrothendieck := ⟨T, (B.m T t).obj x⟩
  let zt : Z.toSchPseudofunctor.CoGrothendieck := ⟨T, (A.m T t).obj z.fiber⟩
  ∀ (h : s zt r = O.obj.map (c z t).hom.base.op (s z r))
    (g : s ((map q).obj wt) r = O.obj.map (d w t).hom.base.op (s z r)),
    (d wt r).hom ≫ normalPicardScaledArrowFrom L (d w t).hom (s z r) (s ((map q).obj wt) r) g =
      n.map ((ι Z.toSchPseudofunctor T).map ((a T r).hom.app ((B.m T t).obj x))) ≫
      n.map ((ι Z.toSchPseudofunctor T).map ((A.m T r).map ((a T t).hom.app x))) ≫
      (c zt r).hom ≫ normalPicardScaledArrowFrom L (c z t).hom (s z r) (s zt r) h := by
  intro w z wt zt h g
  let k : (map q).obj wt ⟶ zt := (ι Z.toSchPseudofunctor T).map ((a T t).hom.app x)
  obtain ⟨hk, hn⟩ := chartActionScalarVerticalNaturality A L n s c c₀ hC T r ((a T t).hom.app x)
  have hs := normalPicardScaledArrowFrom_factor L (n.map k) (c z t).hom (d w t).hom
    (ha w t) (s z r) (s zt r) (s ((map q).obj wt) r) h hk g
  erw [hs, ← ha wt r, Category.assoc, ← Category.assoc (c ((map q).obj wt) r).hom, ← hn,
    Category.assoc]

  rfl

end HodgeAtoms.Stack.CotangentLocal

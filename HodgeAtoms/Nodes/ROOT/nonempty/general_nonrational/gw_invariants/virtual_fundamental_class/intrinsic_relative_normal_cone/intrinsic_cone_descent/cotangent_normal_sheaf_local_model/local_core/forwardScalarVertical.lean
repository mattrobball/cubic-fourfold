module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasVertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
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

set_option backward.isDefEq.respectTransparency false in
theorem normalActionScaledArrow_vertical_general
    (B : PointedContractingA1Action X Z π pX)
    (T : Scheme.{0}) (s : Γ(T, ⊤)) {x y : Z.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    normalActionScaledArrow B ((ι Z.toSchPseudofunctor T).map f) s =
      (ι Z.toSchPseudofunctor T).map ((B.m T s).map f) := by
  let p := TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) pX) π
  have : (Pseudofunctor.CoGrothendieck.map p).Faithful := by
    apply scalarAtlas_totalFaithful
    intro c
    let : ((schemeStackMap (AffineSpace PUnit.{1} S ↘ S)).app c).toFunctor.Faithful :=
      ⟨fun {x y} _ _ _ => Discrete.hom_eq (X := x.down) (Y := y.down)⟩
    dsimp only [p]
    infer_instance
  obtain ⟨k, hk, he⟩ := normalActionScaledArrow_eq B ((ι Z.toSchPseudofunctor T).map f) s
  let a := (scalarSectionOnTest π pX T s).map f
  have ka : k = (ι (actionDomain X Z π pX) T).map a := by
    apply (Pseudofunctor.CoGrothendieck.map p).map_injective
    refine hk.trans (Eq.trans ?_ (coGrothendieckMap_map_ι p T a).symm)
    rfl
  exact he.symm.trans ((congrArg (Pseudofunctor.CoGrothendieck.map B.action).map ka).trans
    (coGrothendieckMap_map_ι B.action T a))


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
theorem chartActionScalarUnit
    (hA : normalGlobalScalarUnitMulCoherence A L n s c)
    (hB : normalGlobalScalarUnitMulCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d)
    (T : Scheme.{0}) (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    (q.app ⟨op T⟩).toFunctor.map ((B.unitIso T).hom.app x) ≫ (a T 1).hom.app x =
      (A.unitIso T).hom.app ((q.app ⟨op T⟩).toFunctor.obj x) := by
  let w : W.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  obtain ⟨h, e⟩ := ((normalGlobalScalarUnitMulCoherence_iff _ _ _ _ _).mp hA).1 ((map q).obj w)
  obtain ⟨_, f⟩ := ((normalGlobalScalarUnitMulCoherence_iff _ _ _ _ _).mp hB).1 w
  have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := Z.toSchPseudofunctor) T
  apply (ι Z.toSchPseudofunctor T).map_injective
  apply n.map_injective
  rw [Functor.map_comp, Functor.map_comp, ← coGrothendieckMap_map_ι]
  rw [Functor.comp_map, ← ha w 1, Category.assoc] at f
  have eq := f.trans e.symm
  rw [← Category.assoc] at eq
  exact (cancel_mono _).mp eq

set_option backward.isDefEq.respectTransparency false in
include ha in
theorem chartActionScalarZero
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (d₀ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj ((map q).obj w)
      letI := L.monoidal y.base
      n.obj ((map q).obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (hA : normalGlobalScalarCoherence A L n s c c₀)
    (hB : normalGlobalScalarCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d d₀)
    (T : Scheme.{0}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
    {y : Z.toSchPseudofunctor.obj ⟨op T⟩}
    (b : (q.app ⟨op T⟩).toFunctor.obj ((B.zeroSection.app ⟨op T⟩).toFunctor.obj ((ρ.app ⟨op T⟩).toFunctor.obj x)) ⟶ y)
    (e : (A.zeroSection.app ⟨op T⟩).toFunctor.obj ((π.app ⟨op T⟩).toFunctor.obj ((q.app ⟨op T⟩).toFunctor.obj x)) ⟶ y)
    (hb : n.map ((ι Z.toSchPseudofunctor T).map b) =
      (d₀ ⟨T,x⟩).hom ≫ (c₀ ((map q).obj ⟨T,x⟩)).inv ≫
        n.map ((ι Z.toSchPseudofunctor T).map e)) :
    (q.app ⟨op T⟩).toFunctor.map ((B.zeroIso T).hom.app x) ≫ b =
      (a T 0).hom.app x ≫ (A.zeroIso T).hom.app ((q.app ⟨op T⟩).toFunctor.obj x) ≫ e := by
  let w : W.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  obtain ⟨_, h⟩ := ((normalGlobalScalarCoherence_iff _ _ _ _ _ _).mp hA).1 ((map q).obj w)
  obtain ⟨_, f⟩ := ((normalGlobalScalarCoherence_iff _ _ _ _ _ _).mp hB).1 w
  have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := Z.toSchPseudofunctor) T
  apply (ι Z.toSchPseudofunctor T).map_injective
  apply n.map_injective
  rw [Functor.comp_map, ← ha w 0, Category.assoc] at f
  rw [Functor.map_comp, Functor.map_comp, ← coGrothendieckMap_map_ι, hb,
    ← Category.assoc, ← f]
  erw [h, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [Functor.map_comp]
  rfl

end HodgeAtoms.Stack.CotangentLocal

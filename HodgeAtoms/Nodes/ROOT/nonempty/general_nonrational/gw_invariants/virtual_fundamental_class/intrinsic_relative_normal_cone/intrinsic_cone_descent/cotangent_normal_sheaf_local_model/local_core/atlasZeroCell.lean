module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

variable {S U V : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {h : U ⟶ S} {q : V ⟶ U}

variable {Y : StackInGroupoids.{0}}
    {p : Y.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}


variable
    {A : PointedContractingA1Action (schemeStack U) Y p (schemeStackMap h)}
    {B : PointedContractingA1Action (schemeStack U) Z π (schemeStackMap h)}
    {φ : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ Scheme.{0}}
    {v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      P.obj x ⟶ P.obj ⟨x.base, (B.m x.base s).obj x.fiber⟩}
    {σ : ∀ x : Y.toSchPseudofunctor.CoGrothendieck, x.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map φ).obj x)}

set_option backward.isDefEq.respectTransparency false
variable
    (hnat : ∀ {x y : Y.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y), σ x ≫ P.map ((Pseudofunctor.CoGrothendieck.map φ).map k) =
    k.base ≫ σ y)
    (hext : ∀ (x : Y.toSchPseudofunctor.CoGrothendieck) {y : Z.toSchPseudofunctor.CoGrothendieck} (f g : (Pseudofunctor.CoGrothendieck.map φ).obj x ⟶ y),
    σ x ≫ P.map f = σ x ≫ P.map g → f = g)
    (hlift : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : Y.toSchPseudofunctor.obj ⟨op T⟩),
    ∃ f : (φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
        (B.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x),
      σ ⟨T, (A.m T s).obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map f) =
        σ ⟨T, x⟩ ≫ v ⟨T, (φ.app ⟨op T⟩).toFunctor.obj x⟩ s)
    (hscale : ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
    P.map k ≫ v y s = v x (k.base.appTop s) ≫ P.map (normalActionScaledArrow B k s))
    (hone : ∀ x, v x 1 = P.map ((ι Z.toSchPseudofunctor x.base).map ((B.unitIso x.base).hom.app x.fiber)))
    (hmul : ∀ x s t, v x (s * t) ≫ P.map ((ι Z.toSchPseudofunctor x.base).map
      ((B.assocIso x.base s t).hom.app x.fiber)) =
    v x t ≫ v ⟨x.base, (B.m x.base t).obj x.fiber⟩ s)
    (hzero : ∃ w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck, b.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map B.zeroSection).obj b),
    ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
       let z := (Pseudofunctor.CoGrothendieck.map φ).obj x
       σ x ≫ v z 0 ≫ P.map ((ι Z.toSchPseudofunctor z.base).map ((B.zeroIso z.base).hom.app z.fiber)) =
           w ((Pseudofunctor.CoGrothendieck.map π).obj z))
variable (α : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)),
    A.m T s ⋙ (φ.app ⟨op T⟩).toFunctor ≅ (φ.app ⟨op T⟩).toFunctor ⋙ B.m T s)
    (ha : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : Y.toSchPseudofunctor.obj ⟨op T⟩),
      σ ⟨T, (A.m T s).obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map ((α T s).hom.app x)) =
        σ ⟨T, x⟩ ≫ v ⟨T, (φ.app ⟨op T⟩).toFunctor.obj x⟩ s)
include ha hnat hext
omit ha hext hnat in
theorem scalarAtlas_pointOver
    (w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
      b.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map B.zeroSection).obj b))
    {T : Scheme.{0}} {a b : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩} (e : a ⟶ b) :
    w ⟨T,a⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map
      ((B.zeroSection.app ⟨op T⟩).toFunctor.map e)) = w ⟨T,b⟩ := by
  have he : a = b := ULift.ext (Discrete.ext (Pseudofunctor.ofPresheaf.eq_of_hom (X := op T) e))
  subst b
  have he' : e = 𝟙 a := Discrete.hom_eq (X := a.down) (Y := a.down)
  erw [he', CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, P.map_id, Category.comp_id]

omit hext in
theorem scalarAtlas_zeroCell
    (w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
      b.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map B.zeroSection).obj b))
    (hw : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
       let z := (Pseudofunctor.CoGrothendieck.map φ).obj x
       σ x ≫ v z 0 ≫ P.map ((ι Z.toSchPseudofunctor z.base).map ((B.zeroIso z.base).hom.app z.fiber)) =
           w ((Pseudofunctor.CoGrothendieck.map π).obj z))
    {T : Scheme.{0}} (x : Y.toSchPseudofunctor.obj ⟨op T⟩)
    {b : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩}
    (e : ((φ ≫ π).app ⟨op T⟩).toFunctor.obj x ⟶ b) :
    σ ⟨T,(A.m T 0).obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map
      ((α T 0).hom.app x ≫ (B.zeroIso T).hom.app ((φ.app ⟨op T⟩).toFunctor.obj x) ≫
        (B.zeroSection.app ⟨op T⟩).toFunctor.map e)) = w ⟨T,b⟩ := by
  have h0 := hw ⟨T,x⟩
  dsimp only at h0
  simp only [CategoryTheory.Functor.map_comp, ← Category.assoc]
  erw [ha T 0 x, Category.assoc (σ ⟨T,x⟩), h0, scalarAtlas_pointOver (B := B) (P := P) w e]


end HodgeAtoms.Stack.CotangentLocal

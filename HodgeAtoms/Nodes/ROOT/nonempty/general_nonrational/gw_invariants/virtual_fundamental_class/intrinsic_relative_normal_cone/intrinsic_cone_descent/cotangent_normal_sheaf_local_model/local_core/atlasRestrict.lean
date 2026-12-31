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
include hscale in
theorem scalarAtlas_natural {x y : Y.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)) :
    (ι Z.toSchPseudofunctor x.base).map ((α x.base (k.base.appTop s)).hom.app x.fiber) ≫
        normalActionScaledArrow B ((Pseudofunctor.CoGrothendieck.map φ).map k) s =
      (Pseudofunctor.CoGrothendieck.map φ).map (normalActionScaledArrow A k s) ≫
        (ι Z.toSchPseudofunctor y.base).map ((α y.base s).hom.app y.fiber) := by
  apply hext ⟨x.base, (A.m x.base (k.base.appTop s)).obj x.fiber⟩
  have hn := hscale ((Pseudofunctor.CoGrothendieck.map φ).map k) s
  have hb : (normalActionScaledArrow A k s).base = k.base := by
    rw [normalActionScaledArrow_apply]
  rw [P.map_comp, P.map_comp]
  erw [← Category.assoc, ha, Category.assoc, ← hn, ← Category.assoc, hnat k,
    ← Category.assoc, hnat (normalActionScaledArrow A k s), hb, Category.assoc,
    Category.assoc, ha]
  rfl

include hscale in
theorem scalarAtlas_restrict {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (x : Y.toSchPseudofunctor.obj ⟨op T⟩) :
    let u := (Y.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let r := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let a := (φ.naturality f.op.toLoc).hom.toNatTrans
    (α T' (f.appTop s)).hom.app (u.obj x) ≫
        (B.m T' (f.appTop s)).map (a.app x) ≫
        scalarActionPullbackAt π (schemeStackMap h) B.action f s (B.restrictSection f s)
          ((φ.app ⟨op T⟩).toFunctor.obj x) =
      (φ.app ⟨op T'⟩).toFunctor.map
        (scalarActionPullbackAt p (schemeStackMap h) A.action f s (A.restrictSection f s) x) ≫
        a.app ((A.m T s).obj x) ≫ r.map ((α T s).hom.app x) := by
  have e := scalarAtlas_natural (σ := σ) (v := v) hnat hext hscale α ha (cartesianLift x f) s
  open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck in
    erw [ι_map_comp_eq, comp_ι_map_eq] at e
  rw [normalActionScaledArrow_apply, normalActionScaledArrow_apply] at e
  have h' := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2
  intro u r a
  change (α T' (f.appTop s)).hom.app (u.obj x) ≫
        (B.m T' (f.appTop s)).map ((φ.app ⟨op T'⟩).toFunctor.map (𝟙 _) ≫ a.app x) ≫
        scalarActionPullbackAt π (schemeStackMap h) B.action f s (B.restrictSection f s)
          ((φ.app ⟨op T⟩).toFunctor.obj x) =
      ((φ.app ⟨op T'⟩).toFunctor.map
        ((A.m T' (f.appTop s)).map (𝟙 _) ≫
          scalarActionPullbackAt p (schemeStackMap h) A.action f s (A.restrictSection f s) x) ≫
        a.app ((A.m T s).obj x)) ≫ r.map ((α T s).hom.app x) at h'
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc] using h'


end HodgeAtoms.Stack.CotangentLocal

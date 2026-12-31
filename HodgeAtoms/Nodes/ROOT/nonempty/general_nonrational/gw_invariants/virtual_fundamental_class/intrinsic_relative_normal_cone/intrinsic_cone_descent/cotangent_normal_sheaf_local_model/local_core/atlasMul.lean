module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasVertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasData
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
include hscale in
theorem scalarAtlas_horizontal (T : Scheme.{0}) (s : Γ(T, ⊤))
    {x y : Z.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    v ⟨T,x⟩ s ≫ P.map ((ι Z.toSchPseudofunctor T).map ((B.m T s).map f)) =
      P.map ((ι Z.toSchPseudofunctor T).map f) ≫ v ⟨T,y⟩ s := by
  have hn := hscale ((ι Z.toSchPseudofunctor T).map f) s
  rw [normalActionScaledArrow_vertical] at hn
  exact hn.symm

abbrev scalarAtlasAssoc {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D)
    (T : Scheme.{0}) (a : Γ(T, ⊤) → C ⥤ C)
    (m : Γ(T, ⊤) → D ⥤ D)
    (act : ∀ s, a s ⋙ F ≅ F ⋙ m s)
    (s t : Γ(T, ⊤))
    (ma : a (s*t) ≅ a t ⋙ a s) (mb : m (s*t) ≅ m t ⋙ m s)
    : Prop :=
  ∀ x : C,
    (act (s*t)).hom.app x ≫ mb.hom.app (F.obj x) = F.map (ma.hom.app x) ≫
      (act s).hom.app ((a t).obj x) ≫ (m s).map ((act t).hom.app x)

omit ha hext hnat in
theorem scalarAtlas_mulFiber {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (I : D ⥤ Scheme.{0})
    (T : Scheme.{0}) (a : Γ(T, ⊤) → C ⥤ C)
    (m : Γ(T, ⊤) → D ⥤ D)
    (r : ∀ x, T ⟶ I.obj (F.obj x))
    (u : ∀ x s, I.obj x ⟶ I.obj ((m s).obj x))
    (act : ∀ s, a s ⋙ F ≅ F ⋙ m s)
    (s t : Γ(T, ⊤))
    (ma : a (s*t) ≅ a t ⋙ a s) (mb : m (s*t) ≅ m t ⋙ m s)
    (hn : ∀ {x y} (k : x ⟶ y), r x ≫ I.map (F.map k) = r y)
    (he : ∀ x {y} (f g : F.obj x ⟶ y), r x ≫ I.map f = r x ≫ I.map g → f = g)
    (hu : ∀ {x y} (f : x ⟶ y), u x s ≫ I.map ((m s).map f) = I.map f ≫ u y s)
    (hm : ∀ x, u x (s*t) ≫ I.map (mb.hom.app x) = u x t ≫ u ((m t).obj x) s)
    (ha : ∀ c x, r ((a c).obj x) ≫ I.map ((act c).hom.app x) = r x ≫ u (F.obj x) c)
    : scalarAtlasAssoc F T a m act s t ma mb := by
  intro x
  apply he ((a (s*t)).obj x)
  simp only [I.map_comp, ← Category.assoc]
  erw [ha (s*t) x, hn]
  erw [ha s ((a t).obj x), Category.assoc, hm, Category.assoc (r ((a t).obj x)), hu,
    ← Category.assoc (r ((a t).obj x)), ha, Category.assoc]
  rfl

omit ha in
theorem scalarAtlas_mulOnFibre
    (T : Scheme.{0})
    (a : Γ(T, ⊤) → Y.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Y.toSchPseudofunctor.obj ⟨op T⟩)
    (m : Γ(T, ⊤) → Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T⟩)
    (act : ∀ s, a s ⋙ (φ.app ⟨op T⟩).toFunctor ≅ (φ.app ⟨op T⟩).toFunctor ⋙ m s)
    (s t : Γ(T, ⊤))
    (ma : a (s*t) ≅ a t ⋙ a s) (mb : m (s*t) ≅ m t ⋙ m s)
    (u : ∀ (x : Z.toSchPseudofunctor.obj ⟨op T⟩) c,
      P.obj ⟨T,x⟩ ⟶ P.obj ⟨T,(m c).obj x⟩)
    (hu : ∀ {x y} (f : x ⟶ y), u x s ≫ P.map ((ι Z.toSchPseudofunctor T).map ((m s).map f)) =
      P.map ((ι Z.toSchPseudofunctor T).map f) ≫ u y s)
    (hm : ∀ x, u x (s*t) ≫ P.map ((ι Z.toSchPseudofunctor T).map (mb.hom.app x)) =
      u x t ≫ u ((m t).obj x) s)
    (hc : ∀ c x, σ ⟨T,(a c).obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map ((act c).hom.app x)) =
      σ ⟨T,x⟩ ≫ u ((φ.app ⟨op T⟩).toFunctor.obj x) c) :
    scalarAtlasAssoc (φ.app ⟨op T⟩).toFunctor T a m act s t ma mb :=
  scalarAtlas_mulFiber (φ.app ⟨op T⟩).toFunctor (ι Z.toSchPseudofunctor T ⋙ P) T
    a m (fun x => σ ⟨T,x⟩) u act s t ma mb
    (fun k => scalarAtlas_nat_vertical (σ := σ) hnat k)
    (fun x {_} f g => scalarAtlas_ext_fiber (σ := σ) hext x f g) hu hm hc

omit ha in
theorem scalarAtlas_mulFamily
    (a : ∀ T : Scheme.{0}, Γ(T, ⊤) → Y.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Y.toSchPseudofunctor.obj ⟨op T⟩)
    (m : ∀ T : Scheme.{0}, Γ(T, ⊤) → Z.toSchPseudofunctor.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T⟩)
    (ma : ∀ T s t, a T (s*t) ≅ a T t ⋙ a T s)
    (mb : ∀ T s t, m T (s*t) ≅ m T t ⋙ m T s)
    (u : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) c, P.obj x ⟶ P.obj ⟨x.base, (m x.base c).obj x.fiber⟩)
    (hu : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) {x y : Z.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y),
      u ⟨T,x⟩ s ≫ P.map ((ι Z.toSchPseudofunctor T).map ((m T s).map f)) =
      P.map ((ι Z.toSchPseudofunctor T).map f) ≫ u ⟨T,y⟩ s)
    (hm : ∀ x s t, u x (s*t) ≫ P.map ((ι Z.toSchPseudofunctor x.base).map ((mb x.base s t).hom.app x.fiber)) =
      u x t ≫ u ⟨x.base,(m x.base t).obj x.fiber⟩ s)
    (act : ∀ T s, a T s ⋙ (φ.app ⟨op T⟩).toFunctor ≅ (φ.app ⟨op T⟩).toFunctor ⋙ m T s)
    (hc : ∀ T c x, σ ⟨T,(a T c).obj x⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map ((act T c).hom.app x)) =
      σ ⟨T,x⟩ ≫ u ⟨T,(φ.app ⟨op T⟩).toFunctor.obj x⟩ c) :
    ∀ T s t, scalarAtlasAssoc (φ.app ⟨op T⟩).toFunctor T (a T) (m T) (act T) s t
      (ma T s t) (mb T s t) :=
  fun T s t => scalarAtlas_mulOnFibre (σ := σ) hnat hext T (a T) (m T) (act T) s t
    (ma T s t) (mb T s t) (fun x => u ⟨T,x⟩) (hu T s) (fun x => hm ⟨T,x⟩ s t) (hc T)

end HodgeAtoms.Stack.CotangentLocal

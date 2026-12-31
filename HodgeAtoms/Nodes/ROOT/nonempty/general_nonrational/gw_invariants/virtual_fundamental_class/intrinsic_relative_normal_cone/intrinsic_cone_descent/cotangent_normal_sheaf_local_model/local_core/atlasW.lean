module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasZeroNat
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square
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



include hnat hscale in
theorem scalarAtlas_wPull
    (w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
      b.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map B.zeroSection).obj b))
    (hw : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
       let z := (Pseudofunctor.CoGrothendieck.map φ).obj x
       σ x ≫ v z 0 ≫ P.map ((ι Z.toSchPseudofunctor z.base).map ((B.zeroIso z.base).hom.app z.fiber)) =
           w ((Pseudofunctor.CoGrothendieck.map π).obj z))
    {x y : Y.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) :
    let F := Pseudofunctor.CoGrothendieck.map φ
    let J := Pseudofunctor.CoGrothendieck.map π
    w (J.obj (F.obj x)) ≫ P.map ((Pseudofunctor.CoGrothendieck.map B.zeroSection).map
        (J.map (F.map k))) = k.base ≫ w (J.obj (F.obj y)) := by
  intro F J
  have hn := scalarAtlas_zeroNatural (v := v) hscale (F.map k)
  rw [coGrothendieckMap_comp_map] at hn
  have hx := hw x
  have hy := hw y
  dsimp only at hx hy
  erw [← hx, ← hy, Category.assoc, Category.assoc, ← hn, ← Category.assoc, hnat, Category.assoc]

include hnat hscale in
theorem scalarAtlas_wNat
    (A₀ : (schemeStack U).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hA : A₀ ≫ p ≅ 𝟙 (schemeStack U).toSchPseudofunctor)
    (overX : φ ≫ π ≅ p)
    (w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
      b.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map B.zeroSection).obj b))
    (hw : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
       let z := (Pseudofunctor.CoGrothendieck.map φ).obj x
       σ x ≫ v z 0 ≫ P.map ((ι Z.toSchPseudofunctor z.base).map ((B.zeroIso z.base).hom.app z.fiber)) =
           w ((Pseudofunctor.CoGrothendieck.map π).obj z))
    {b c : (schemeStack U).toSchPseudofunctor.CoGrothendieck} (k : b ⟶ c) :
    w b ≫ P.map ((Pseudofunctor.CoGrothendieck.map B.zeroSection).map k) = k.base ≫ w c := by
  let F := Pseudofunctor.CoGrothendieck.map φ
  let J := Pseudofunctor.CoGrothendieck.map π
  let L := Pseudofunctor.CoGrothendieck.map A₀
  have hb (b : (schemeStack U).toSchPseudofunctor.CoGrothendieck) :
      J.obj (F.obj (L.obj b)) = b := by
    have e := (overX.hom.as.app ⟨op b.base⟩).toNatTrans.app (L.obj b).fiber ≫
      (hA.hom.as.app ⟨op b.base⟩).toNatTrans.app b.fiber
    have ee : (J.obj (F.obj (L.obj b))).fiber = b.fiber :=
      ULift.ext (Discrete.ext (Pseudofunctor.ofPresheaf.eq_of_hom (X := op b.base) e))
    exact congrArg (fun y => (⟨b.base,y⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck)) ee
  have tr (x y : (schemeStack U).toSchPseudofunctor.CoGrothendieck) (f : x ⟶ y)
      (ex : x = b) (ey : y = c) (ef : HEq f.base k.base)
      (e : w x ≫ P.map ((Pseudofunctor.CoGrothendieck.map B.zeroSection).map f) =
        f.base ≫ w y) : w b ≫ P.map ((Pseudofunctor.CoGrothendieck.map B.zeroSection).map k) =
        k.base ≫ w c := by
    subst x y
    have hfk : f = k := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (eq_of_heq ef) ?_
      exact Discrete.hom_eq (X := b.fiber.down)
        (Y := (((schemeStack U).toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj c.fiber).down)
    exact hfk ▸ e
  exact tr _ _ (J.map (F.map (L.map k))) (hb b) (hb c) HEq.rfl
    (scalarAtlas_wPull (σ := σ) (v := v) hnat hscale w hw (L.map k))

end HodgeAtoms.Stack.CotangentLocal

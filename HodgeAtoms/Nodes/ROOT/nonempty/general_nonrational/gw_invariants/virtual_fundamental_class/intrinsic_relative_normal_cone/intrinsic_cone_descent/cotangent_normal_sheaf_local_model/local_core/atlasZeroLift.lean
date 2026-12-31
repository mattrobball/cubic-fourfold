module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasZeroCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasData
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



include hnat ha in
theorem scalarAtlas_zeroLift
    (overX : φ ≫ π ≅ p)
    (w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
      b.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map B.zeroSection).obj b))
    (hw : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
       let z := (Pseudofunctor.CoGrothendieck.map φ).obj x
       σ x ≫ v z 0 ≫ P.map ((ι Z.toSchPseudofunctor z.base).map ((B.zeroIso z.base).hom.app z.fiber)) =
           w ((Pseudofunctor.CoGrothendieck.map π).obj z))
    (T : Scheme.{0}) (b : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ d : ((A.zeroSection ≫ φ).app ⟨op T⟩).toFunctor.obj b ⟶ (B.zeroSection.app ⟨op T⟩).toFunctor.obj b,
      σ ⟨T,(A.zeroSection.app ⟨op T⟩).toFunctor.obj b⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map d) =
        w ⟨T,b⟩ := by
  let x := (A.zeroSection.app ⟨op T⟩).toFunctor.obj b
  let e := (overX.hom.as.app ⟨op T⟩).toNatTrans.app x ≫
    (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app b
  let g : x ⟶ (A.m T 0).obj x := (A.zeroSection.app ⟨op T⟩).toFunctor.map
    ((A.zeroSection_over.inv.as.app ⟨op T⟩).toNatTrans.app b) ≫ (A.zeroIso T).inv.app x
  refine ⟨(φ.app ⟨op T⟩).toFunctor.map g ≫ (α T 0).hom.app x ≫
    (B.zeroIso T).hom.app ((φ.app ⟨op T⟩).toFunctor.obj x) ≫
    (B.zeroSection.app ⟨op T⟩).toFunctor.map e, ?_⟩
  erw [CategoryTheory.Functor.map_comp, P.map_comp, ← Category.assoc,
    scalarAtlas_nat_vertical (σ := σ) hnat g]
  exact scalarAtlas_zeroCell (σ := σ) (v := v) hnat α ha w hw x e

include hnat hext ha in
theorem scalarAtlas_zeroRespect
    (overX : φ ≫ π ≅ p)
    (w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
      b.base ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map B.zeroSection).obj b))
    (hw : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
       let z := (Pseudofunctor.CoGrothendieck.map φ).obj x
       σ x ≫ v z 0 ≫ P.map ((ι Z.toSchPseudofunctor z.base).map ((B.zeroIso z.base).hom.app z.fiber)) =
           w ((Pseudofunctor.CoGrothendieck.map π).obj z))
    (δ : A.zeroSection ≫ φ ≅ B.zeroSection)
    (hd : ∀ (T : Scheme.{0}) (b : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      σ ⟨T,(A.zeroSection.app ⟨op T⟩).toFunctor.obj b⟩ ≫ P.map ((ι Z.toSchPseudofunctor T).map
        ((δ.hom.as.app ⟨op T⟩).toNatTrans.app b)) = w ⟨T,b⟩)
    (T : Scheme.{0}) (x : Y.toSchPseudofunctor.obj ⟨op T⟩) :
    (φ.app ⟨op T⟩).toFunctor.map ((A.zeroIso T).hom.app x) ≫
      (δ.hom.as.app ⟨op T⟩).toNatTrans.app ((p.app ⟨op T⟩).toFunctor.obj x) =
    (α T 0).hom.app x ≫ (B.zeroIso T).hom.app ((φ.app ⟨op T⟩).toFunctor.obj x) ≫
      (B.zeroSection.app ⟨op T⟩).toFunctor.map ((overX.hom.as.app ⟨op T⟩).toNatTrans.app x) := by
  apply scalarAtlas_ext_fiber (σ := σ) hext ((A.m T 0).obj x)
  erw [CategoryTheory.Functor.map_comp, P.map_comp, ← Category.assoc,
    scalarAtlas_nat_vertical (σ := σ) hnat, hd]
  exact (scalarAtlas_zeroCell (σ := σ) (v := v) hnat α ha w hw x
    ((overX.hom.as.app ⟨op T⟩).toNatTrans.app x)).symm

end HodgeAtoms.Stack.CotangentLocal

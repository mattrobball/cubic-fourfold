module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor

set_option backward.isDefEq.respectTransparency false in
/-- Composite of two equivariant morphisms between pointed contracting `A¹`-actions. -/
@[blueprint "equivariant_morphism_comp"]
def EquivariantMorphism.comp {S : Scheme.{u}} {X Z₁ Z₂ Z₃ : StackInGroupoids.{u}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₃ : Z₃.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (HodgeAtoms.Stack.schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : PointedContractingA1Action X Z₂ πZ₂ πX}
    {C : PointedContractingA1Action X Z₃ πZ₃ πX}
    (m₁ : EquivariantMorphism A B) (m₂ : EquivariantMorphism B C) :
    EquivariantMorphism A C where
  φ := m₁.φ ≫ m₂.φ
  overX :=
    Bicategory.associator m₁.φ m₂.φ πZ₃ ≪≫
      Bicategory.whiskerLeftIso m₁.φ m₂.overX ≪≫ m₁.overX
  zeroMod :=
    (Bicategory.associator A.zeroSection m₁.φ m₂.φ).symm ≪≫
      Bicategory.whiskerRightIso m₁.zeroMod m₂.φ ≪≫ m₂.zeroMod
  actMod T s :=
    Functor.isoWhiskerRight (m₁.actMod T s) (atTest(m₂.φ, T)) ≪≫
      Functor.isoWhiskerLeft (atTest(m₁.φ, T)) (m₂.actMod T s)
  actMod_natural {T T'} f s z := by
    have h₁ := m₁.actMod_natural f s z
    have h₂ := m₂.actMod_natural f s (atTest(m₁.φ, T).obj z)
    have hnat₂ := ((m₂.actMod T' (f.appTop s)).hom.naturality
      ((m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app z))
    have hnatφ₂ := ((m₂.φ.naturality f.op.toLoc).hom.toNatTrans.naturality
      ((m₁.actMod T s).hom.app z))
    have hcomp : ∀ x, ((m₁.φ ≫ m₂.φ).naturality f.op.toLoc).hom.toNatTrans.app x =
        atTest(m₂.φ, T').map ((m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
          (m₂.φ.naturality f.op.toLoc).hom.toNatTrans.app (atTest(m₁.φ, T).obj x) := by
      intro x
      change ((m₁.φ.toOplax.vcomp m₂.φ.toOplax).naturality f.op.toLoc).hom.toNatTrans.app x = _
      simp only [Oplax.StrongTrans.vcomp_naturality_hom, Cat.Hom₂.comp_app, Cat.associator_inv_app,
        Cat.associator_hom_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        eqToHom_refl, Category.comp_id]
      erw [Category.id_comp, Category.id_comp]
      rfl
    change (atTest(m₂.φ, T').map ((m₁.actMod T' (f.appTop s)).hom.app
          ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) ≫
        (m₂.actMod T' (f.appTop s)).hom.app
          (atTest(m₁.φ, T').obj ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z))) ≫
      (C.m T' (f.appTop s)).map (((m₁.φ ≫ m₂.φ).naturality f.op.toLoc).hom.toNatTrans.app z) ≫
      scalarActionPullbackAt πZ₃ πX C.action f s (C.restrictSection f s)
        (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z)) =
      atTest(m₂.φ, T').map (atTest(m₁.φ, T').map
        (scalarActionPullbackAt πZ₁ πX A.action f s (A.restrictSection f s) z)) ≫
      ((m₁.φ ≫ m₂.φ).naturality f.op.toLoc).hom.toNatTrans.app ((A.m T s).obj z) ≫
      (Z₃.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (atTest(m₂.φ, T).map ((m₁.actMod T s).hom.app z) ≫
          (m₂.actMod T s).hom.app (atTest(m₁.φ, T).obj z))
    rw [hcomp z, hcomp ((A.m T s).obj z)]
    simp only [Category.assoc]
    dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, Functor.comp_map] at hnat₂ hnatφ₂
    calc
      atTest(m₂.φ, T').map ((m₁.actMod T' (f.appTop s)).hom.app
            ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) ≫
          (m₂.actMod T' (f.appTop s)).hom.app
            (atTest(m₁.φ, T').obj ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) ≫
          (C.m T' (f.appTop s)).map (atTest(m₂.φ, T').map
            ((m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
            (m₂.φ.naturality f.op.toLoc).hom.toNatTrans.app (atTest(m₁.φ, T).obj z)) ≫
          scalarActionPullbackAt πZ₃ πX C.action f s (C.restrictSection f s)
            (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z))
        = atTest(m₂.φ, T').map ((m₁.actMod T' (f.appTop s)).hom.app
              ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) ≫
            (m₂.actMod T' (f.appTop s)).hom.app
              (atTest(m₁.φ, T').obj ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) ≫
            (C.m T' (f.appTop s)).map (atTest(m₂.φ, T').map
              ((m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app z)) ≫
            (C.m T' (f.appTop s)).map ((m₂.φ.naturality f.op.toLoc).hom.toNatTrans.app
              (atTest(m₁.φ, T).obj z)) ≫
            scalarActionPullbackAt πZ₃ πX C.action f s (C.restrictSection f s)
              (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z)) := by
          rw [Functor.map_comp, Category.assoc]
      _ = atTest(m₂.φ, T').map ((m₁.actMod T' (f.appTop s)).hom.app
              ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) ≫
            atTest(m₂.φ, T').map ((B.m T' (f.appTop s)).map
              ((m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app z)) ≫
            (m₂.actMod T' (f.appTop s)).hom.app
              ((Z₂.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (atTest(m₁.φ, T).obj z)) ≫
            (C.m T' (f.appTop s)).map ((m₂.φ.naturality f.op.toLoc).hom.toNatTrans.app
              (atTest(m₁.φ, T).obj z)) ≫
            scalarActionPullbackAt πZ₃ πX C.action f s (C.restrictSection f s)
              (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z)) := by
          rw [← reassoc_of% hnat₂]
      _ = atTest(m₂.φ, T').map ((m₁.actMod T' (f.appTop s)).hom.app
              ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z)) ≫
            atTest(m₂.φ, T').map ((B.m T' (f.appTop s)).map
              ((m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app z)) ≫
            atTest(m₂.φ, T').map (scalarActionPullbackAt πZ₂ πX B.action f s (B.restrictSection f s)
              (atTest(m₁.φ, T).obj z)) ≫
            (m₂.φ.naturality f.op.toLoc).hom.toNatTrans.app
              ((B.m T s).obj (atTest(m₁.φ, T).obj z)) ≫
            (Z₃.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((m₂.actMod T s).hom.app (atTest(m₁.φ, T).obj z)) := by
          rw [h₂]
      _ = atTest(m₂.φ, T').map ((m₁.actMod T' (f.appTop s)).hom.app
              ((Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) ≫
            (B.m T' (f.appTop s)).map ((m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
            scalarActionPullbackAt πZ₂ πX B.action f s (B.restrictSection f s)
              (atTest(m₁.φ, T).obj z)) ≫
            (m₂.φ.naturality f.op.toLoc).hom.toNatTrans.app
              ((B.m T s).obj (atTest(m₁.φ, T).obj z)) ≫
            (Z₃.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((m₂.actMod T s).hom.app (atTest(m₁.φ, T).obj z)) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = atTest(m₂.φ, T').map (atTest(m₁.φ, T').map
              (scalarActionPullbackAt πZ₁ πX A.action f s (A.restrictSection f s) z) ≫
            (m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app ((A.m T s).obj z) ≫
            (Z₂.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((m₁.actMod T s).hom.app z)) ≫
            (m₂.φ.naturality f.op.toLoc).hom.toNatTrans.app
              ((B.m T s).obj (atTest(m₁.φ, T).obj z)) ≫
            (Z₃.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((m₂.actMod T s).hom.app (atTest(m₁.φ, T).obj z)) := by
          rw [h₁]
      _ = atTest(m₂.φ, T').map (atTest(m₁.φ, T').map
              (scalarActionPullbackAt πZ₁ πX A.action f s (A.restrictSection f s) z)) ≫
            atTest(m₂.φ, T').map
              ((m₁.φ.naturality f.op.toLoc).hom.toNatTrans.app ((A.m T s).obj z)) ≫
            (m₂.φ.naturality f.op.toLoc).hom.toNatTrans.app
              (atTest(m₁.φ, T).obj ((A.m T s).obj z)) ≫
            (Z₃.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (atTest(m₂.φ, T).map ((m₁.actMod T s).hom.app z) ≫
                (m₂.actMod T s).hom.app (atTest(m₁.φ, T).obj z)) := by
          simp only [Functor.map_comp, Category.assoc]
          rw [← reassoc_of% hnatφ₂]
  respectUnit T z := by
    change atTest(m₂.φ, T).map (atTest(m₁.φ, T).map ((A.unitIso T).hom.app z)) ≫
        (atTest(m₂.φ, T).map ((m₁.actMod T 1).hom.app z) ≫
          (m₂.actMod T 1).hom.app (atTest(m₁.φ, T).obj z)) =
      (C.unitIso T).hom.app (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z))
    rw [← Category.assoc, ← (atTest(m₂.φ, T)).map_comp, m₁.respectUnit T z, m₂.respectUnit T]
  respectZero T z := by
    have h₁ := m₁.respectZero T z
    have h₂ := m₂.respectZero T (atTest(m₁.φ, T).obj z)
    have hzero₂ := ((m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.naturality
      ((m₁.overX.hom.as.app ⟨op T⟩).toNatTrans.app z))
    have hcomp_zero :
        (((Bicategory.associator A.zeroSection m₁.φ m₂.φ).symm.hom ≫
            (Bicategory.whiskerRightIso m₁.zeroMod m₂.φ).hom ≫ m₂.zeroMod.hom).as.app ⟨op T⟩).toNatTrans.app
          (atTest(πZ₁, T).obj z) =
        atTest(m₂.φ, T).map ((m₁.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z)) ≫
          (m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z) := by
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app, Iso.symm_hom,
        Pseudofunctor.StrongTrans.associator_inv_as_app, Bicategory.whiskerRightIso_hom,
        Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.Hom₂.comp_app, Cat.associator_inv_app,
        Cat.whiskerRight_app, eqToHom_refl]
      exact Category.id_comp _
    have hcomp_over :
        (((Bicategory.associator m₁.φ m₂.φ πZ₃).hom ≫
            (Bicategory.whiskerLeftIso m₁.φ m₂.overX).hom ≫ m₁.overX.hom).as.app ⟨op T⟩).toNatTrans.app z =
        (m₂.overX.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(m₁.φ, T).obj z) ≫
          (m₁.overX.hom.as.app ⟨op T⟩).toNatTrans.app z := by
      simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app, Bicategory.whiskerLeftIso_hom,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.Hom₂.comp_app, Cat.associator_hom_app,
        Cat.whiskerLeft_app, eqToHom_refl]
      exact Category.id_comp _
    change atTest(m₂.φ, T).map (atTest(m₁.φ, T).map ((A.zeroIso T).hom.app z)) ≫
        (((Bicategory.associator A.zeroSection m₁.φ m₂.φ).symm.hom ≫
            (Bicategory.whiskerRightIso m₁.zeroMod m₂.φ).hom ≫ m₂.zeroMod.hom).as.app ⟨op T⟩).toNatTrans.app
          (atTest(πZ₁, T).obj z) =
      (atTest(m₂.φ, T).map ((m₁.actMod T 0).hom.app z) ≫
        (m₂.actMod T 0).hom.app (atTest(m₁.φ, T).obj z)) ≫
      (C.zeroIso T).hom.app (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z)) ≫
      atTest(C.zeroSection, T).map
        ((((Bicategory.associator m₁.φ m₂.φ πZ₃).hom ≫
            (Bicategory.whiskerLeftIso m₁.φ m₂.overX).hom ≫ m₁.overX.hom).as.app ⟨op T⟩).toNatTrans.app z)
    rw [hcomp_zero, hcomp_over]
    have hzero₂' : atTest(m₂.φ, T).map (atTest(B.zeroSection, T).map
          ((m₁.overX.hom.as.app ⟨op T⟩).toNatTrans.app z)) ≫
        (m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z) =
      (m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₂, T).obj (atTest(m₁.φ, T).obj z)) ≫
        atTest(C.zeroSection, T).map ((m₁.overX.hom.as.app ⟨op T⟩).toNatTrans.app z) := hzero₂
    calc
      atTest(m₂.φ, T).map (atTest(m₁.φ, T).map ((A.zeroIso T).hom.app z)) ≫
          atTest(m₂.φ, T).map ((m₁.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z)) ≫
          (m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z)
        = atTest(m₂.φ, T).map (atTest(m₁.φ, T).map ((A.zeroIso T).hom.app z) ≫
            (m₁.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z)) ≫
          (m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z) := by
          rw [← Category.assoc, ← (atTest(m₂.φ, T)).map_comp]
      _ = atTest(m₂.φ, T).map ((m₁.actMod T 0).hom.app z ≫
            (B.zeroIso T).hom.app (atTest(m₁.φ, T).obj z) ≫
            atTest(B.zeroSection, T).map ((m₁.overX.hom.as.app ⟨op T⟩).toNatTrans.app z)) ≫
          (m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z) := by
          rw [h₁]
      _ = atTest(m₂.φ, T).map ((m₁.actMod T 0).hom.app z) ≫
          atTest(m₂.φ, T).map ((B.zeroIso T).hom.app (atTest(m₁.φ, T).obj z)) ≫
          atTest(m₂.φ, T).map (atTest(B.zeroSection, T).map
            ((m₁.overX.hom.as.app ⟨op T⟩).toNatTrans.app z)) ≫
          (m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z) := by
          simp only [Functor.map_comp, Category.assoc]
      _ = atTest(m₂.φ, T).map ((m₁.actMod T 0).hom.app z) ≫
          atTest(m₂.φ, T).map ((B.zeroIso T).hom.app (atTest(m₁.φ, T).obj z)) ≫
          (m₂.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₂, T).obj (atTest(m₁.φ, T).obj z)) ≫
          atTest(C.zeroSection, T).map ((m₁.overX.hom.as.app ⟨op T⟩).toNatTrans.app z) := by
          rw [hzero₂']
      _ = atTest(m₂.φ, T).map ((m₁.actMod T 0).hom.app z) ≫
          ((m₂.actMod T 0).hom.app (atTest(m₁.φ, T).obj z) ≫
            (C.zeroIso T).hom.app (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z)) ≫
            atTest(C.zeroSection, T).map
              ((m₂.overX.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(m₁.φ, T).obj z))) ≫
          atTest(C.zeroSection, T).map ((m₁.overX.hom.as.app ⟨op T⟩).toNatTrans.app z) := by
          rw [reassoc_of% h₂]
          simp only [Category.assoc]
      _ = _ := by
          simp only [Functor.map_comp, Category.assoc]
  respectAssoc T s t z := by
    have h₁ := m₁.respectAssoc T s t z
    have h₂ := m₂.respectAssoc T s t (atTest(m₁.φ, T).obj z)
    have hnat₂ := (m₂.actMod T s).hom.naturality ((m₁.actMod T t).hom.app z)
    change (atTest(m₂.φ, T).map ((m₁.actMod T (s * t)).hom.app z) ≫
          (m₂.actMod T (s * t)).hom.app (atTest(m₁.φ, T).obj z)) ≫
        (C.assocIso T s t).hom.app (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z)) =
      atTest(m₂.φ, T).map (atTest(m₁.φ, T).map ((A.assocIso T s t).hom.app z)) ≫
        (atTest(m₂.φ, T).map ((m₁.actMod T s).hom.app ((A.m T t).obj z)) ≫
          (m₂.actMod T s).hom.app (atTest(m₁.φ, T).obj ((A.m T t).obj z))) ≫
        (C.m T s).map (atTest(m₂.φ, T).map ((m₁.actMod T t).hom.app z) ≫
          (m₂.actMod T t).hom.app (atTest(m₁.φ, T).obj z))
    dsimp only [Functor.comp_obj, Functor.comp_map] at hnat₂
    calc
      (atTest(m₂.φ, T).map ((m₁.actMod T (s * t)).hom.app z) ≫
          (m₂.actMod T (s * t)).hom.app (atTest(m₁.φ, T).obj z)) ≫
        (C.assocIso T s t).hom.app (atTest(m₂.φ, T).obj (atTest(m₁.φ, T).obj z))
        = atTest(m₂.φ, T).map ((m₁.actMod T (s * t)).hom.app z) ≫
          atTest(m₂.φ, T).map ((B.assocIso T s t).hom.app (atTest(m₁.φ, T).obj z)) ≫
          (m₂.actMod T s).hom.app ((B.m T t).obj (atTest(m₁.φ, T).obj z)) ≫
          (C.m T s).map ((m₂.actMod T t).hom.app (atTest(m₁.φ, T).obj z)) := by
          rw [Category.assoc, h₂]
      _ = atTest(m₂.φ, T).map ((m₁.actMod T (s * t)).hom.app z ≫
            (B.assocIso T s t).hom.app (atTest(m₁.φ, T).obj z)) ≫
          (m₂.actMod T s).hom.app ((B.m T t).obj (atTest(m₁.φ, T).obj z)) ≫
          (C.m T s).map ((m₂.actMod T t).hom.app (atTest(m₁.φ, T).obj z)) := by
          rw [← Category.assoc, ← (atTest(m₂.φ, T)).map_comp]
      _ = atTest(m₂.φ, T).map (atTest(m₁.φ, T).map ((A.assocIso T s t).hom.app z) ≫
            (m₁.actMod T s).hom.app ((A.m T t).obj z) ≫
            (B.m T s).map ((m₁.actMod T t).hom.app z)) ≫
          (m₂.actMod T s).hom.app ((B.m T t).obj (atTest(m₁.φ, T).obj z)) ≫
          (C.m T s).map ((m₂.actMod T t).hom.app (atTest(m₁.φ, T).obj z)) := by
          rw [h₁]
      _ = atTest(m₂.φ, T).map (atTest(m₁.φ, T).map ((A.assocIso T s t).hom.app z)) ≫
          atTest(m₂.φ, T).map ((m₁.actMod T s).hom.app ((A.m T t).obj z)) ≫
          (m₂.actMod T s).hom.app (atTest(m₁.φ, T).obj ((A.m T t).obj z)) ≫
          (C.m T s).map (atTest(m₂.φ, T).map ((m₁.actMod T t).hom.app z)) ≫
          (C.m T s).map ((m₂.actMod T t).hom.app (atTest(m₁.φ, T).obj z)) := by
          simp only [Functor.map_comp, Category.assoc]
          rw [← reassoc_of% hnat₂]
      _ = _ := by
          simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms.Cones

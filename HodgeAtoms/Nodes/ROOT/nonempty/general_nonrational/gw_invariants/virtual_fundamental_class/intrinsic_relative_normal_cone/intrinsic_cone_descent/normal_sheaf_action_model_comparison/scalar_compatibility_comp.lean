module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import HodgeAtoms.Nodes.def.picard_stack_scalar_compatible_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.id
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q L : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (LP : StructureSheafLinearPicardStack J O P)
  (LQ : StructureSheafLinearPicardStack J O Q)
  (LL : StructureSheafLinearPicardStack J O L)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (G : PicardStackMorphism Q L
    (fun c => LQ.monoidal c.as.unop) (fun c => LL.monoidal c.as.unop)
    (fun c => LQ.symmetric c.as.unop) (fun c => LL.symmetric c.as.unop)
    (fun f => LQ.restrictionMonoidal f) (fun f => LL.restrictionMonoidal f))

set_option quotPrecheck false

local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "G₀(" c ")" => (G.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "H₀(" c ")" => ((F.comp G).toStrongTrans.app ⟨op c⟩).toFunctor
local notation "rP(" f ")" => (P.map (f).op.toLoc).toFunctor
local notation "rQ(" f ")" => (Q.map (f).op.toLoc).toFunctor
local notation "rH(" f ")" => ((F.comp G).toStrongTrans.naturality (f).op.toLoc).hom.toNatTrans
local notation "rL(" f ")" => (L.map (f).op.toLoc).toFunctor
local notation "rF(" f ")" => (F.toStrongTrans.naturality (f).op.toLoc).hom.toNatTrans
local notation "rG(" f ")" => (G.toStrongTrans.naturality (f).op.toLoc).hom.toNatTrans

/-- The scalar cell of the composite additive morphism is the pasting of the two cells. -/
def comp_scalarIso (hF : PicardStackScalarCompatibility LP LQ F)
    (hG : PicardStackScalarCompatibility LQ LL G) (c : C) (s : O.obj.obj (op c)) :
    LP.scalar c s ⋙ H₀(c) ≅ H₀(c) ⋙ LL.scalar c s :=
  (NatIso.hcomp (hF.scalarIso c s) (Iso.refl _)).trans
    (NatIso.hcomp (Iso.refl _) (hG.scalarIso c s))

/-- The scalar cell of the composite at an object, read on morphisms. -/
theorem comp_scalarIso_hom_app (hF : PicardStackScalarCompatibility LP LQ F)
    (hG : PicardStackScalarCompatibility LQ LL G) (c : C) (s : O.obj.obj (op c)) (q : P.obj ⟨op c⟩) :
    (comp_scalarIso LP LQ LL F G hF hG c s).hom.app q =
      G₀(c).map ((hF.scalarIso c s).hom.app q) ≫
        (hG.scalarIso c s).hom.app (F₀(c).obj q) := by
  erw [comp_scalarIso]
  erw [Iso.trans_hom, NatTrans.comp_app, NatIso.hcomp_hom,
    NatIso.hcomp_hom, Iso.refl_hom, Iso.refl_hom, NatTrans.hcomp_app,
    NatTrans.hcomp_app, NatTrans.id_app, NatTrans.id_app, Category.id_comp]
  simp only [Functor.comp_map]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rfl

/-- The identity additive morphism is scalar compatible. -/
def PicardStackScalarCompatibility.id :
    PicardStackScalarCompatibility LP LP
      (PicardStackMorphism.id : PicardStackMorphism P P
        (fun c => LP.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f)) where
  scalarIso c s := Iso.refl _
  restriction {c d} f s p := by
    simp [PicardStackMorphism.id, Pseudofunctor.StrongTrans.id,
      Bicategory.leftUnitor, Bicategory.rightUnitor]
  one c p := by
    simp [PicardStackMorphism.id, Pseudofunctor.StrongTrans.id, Cat.Hom.id_toFunctor]
  zero c p := by
    letI := LP.monoidal c
    letI := LP.symmetric c
    simp only [PicardStackMorphism.id, Pseudofunctor.StrongTrans.id, Cat.Hom.id_toFunctor,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp]
    show (LP.scalarZero c).hom.app p =
      (𝟭 (P.obj ⟨op c⟩)).map ((LP.scalarZero c).hom.app p) ≫
        Functor.OplaxMonoidal.η (𝟭 (P.obj ⟨op c⟩))
    have hη : Functor.OplaxMonoidal.η (𝟭 (P.obj ⟨op c⟩)) = 𝟙 (𝟙_ (P.obj ⟨op c⟩)) := rfl
    rw [hη]
    erw [Category.comp_id]
    rfl
  mul c s t p := by
    simp [PicardStackMorphism.id, Pseudofunctor.StrongTrans.id, Cat.Hom.id_toFunctor]
  scalarOnUnit c s := by
    letI := LP.monoidal c
    letI := LP.symmetric c
    letI := LP.scalarMonoidal c s
    simp only [PicardStackMorphism.id, Pseudofunctor.StrongTrans.id, Cat.Hom.id_toFunctor,
      Iso.refl_hom, NatTrans.id_app, Category.id_comp]
    show (LP.scalar c s).map (Functor.OplaxMonoidal.η (𝟭 (P.obj ⟨op c⟩))) ≫
        Functor.OplaxMonoidal.η (LP.scalar c s) =
      Functor.OplaxMonoidal.η (LP.scalar c s) ≫ Functor.OplaxMonoidal.η (𝟭 (P.obj ⟨op c⟩))
    have hη : Functor.OplaxMonoidal.η (𝟭 (P.obj ⟨op c⟩)) = 𝟙 (𝟙_ (P.obj ⟨op c⟩)) := rfl
    rw [hη]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The naturality 2-cell of the composite, applied to an object, in terms of the two cells. -/
theorem comp_naturality_app {c d : C} (f : d ⟶ c) (x : P.obj ⟨op c⟩) :
    ((F.comp G).toStrongTrans.naturality (f).op.toLoc).hom.toNatTrans.app x =
      G₀(d).map (rF(f).app x) ≫ rG(f).app (F₀(c).obj x) :=
  Pseudofunctor.StrongTrans.comp_naturality_hom_app F.toStrongTrans G.toStrongTrans
    (f).op.toLoc x

set_option backward.isDefEq.respectTransparency false in
/-- The composite of two scalar compatible additive morphisms is scalar compatible. -/
def PicardStackScalarCompatibility.comp
    (hF : PicardStackScalarCompatibility LP LQ F)
    (hG : PicardStackScalarCompatibility LQ LL G) :
    PicardStackScalarCompatibility LP LL (F.comp G) where
  scalarIso := fun c s => comp_scalarIso LP LQ LL F G hF hG c s
  restriction {c d} f s p := by
    have e1 := comp_scalarIso_hom_app LP LQ LL F G hF hG c s p
    have e1' := comp_scalarIso_hom_app LP LQ LL F G hF hG d (O.obj.map f.op s) (rP(f).obj p)
    have e2 := comp_naturality_app LP LQ LL F G f ((LP.scalar c s).obj p)
    have e3 := comp_naturality_app LP LQ LL F G f p
    have e3split : (LL.scalar d (O.obj.map f.op s)).map (rH(f).app p) =
        (LL.scalar d (O.obj.map f.op s)).map
            ((G.toStrongTrans.app ⟨op d⟩).toFunctor.map
              ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
          (LL.scalar d (O.obj.map f.op s)).map
            ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
      rw [e3]; exact CategoryTheory.Functor.map_comp _ _ _
    have e1split : rL(f).map ((comp_scalarIso LP LQ LL F G hF hG c s).hom.app p) =
        rL(f).map ((G.toStrongTrans.app ⟨op c⟩).toFunctor.map ((hF.scalarIso c s).hom.app p)) ≫
          rL(f).map
            ((hG.scalarIso c s).hom.app ((F.toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
      rw [e1]; exact CategoryTheory.Functor.map_comp _ _ _
    have e4 := (hG.scalarIso d (O.obj.map f.op s)).hom.naturality (rF(f).app p)
    have e5 := rG(f).naturality ((hF.scalarIso c s).hom.app p)
    simp only [Functor.comp_map, Functor.comp_obj, CategoryTheory.Cat.Hom.comp_toFunctor] at e4 e5
    have hF' : (F₀(d).map ((LP.scalarRestriction f s).hom.app p) ≫
          (hF.scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p)) ≫
          (LQ.scalar d (O.obj.map f.op s)).map (rF(f).app p) =
        rF(f).app ((LP.scalar c s).obj p) ≫ rQ(f).map ((hF.scalarIso c s).hom.app p) ≫
          (LQ.scalarRestriction f s).hom.app (F₀(c).obj p) := by
      rw [Category.assoc]; exact hF.restriction f s p
    have hG' : (G₀(d).map ((LQ.scalarRestriction f s).hom.app (F₀(c).obj p)) ≫
          (hG.scalarIso d (O.obj.map f.op s)).hom.app (rQ(f).obj (F₀(c).obj p))) ≫
          (LL.scalar d (O.obj.map f.op s)).map (rG(f).app (F₀(c).obj p)) =
        rG(f).app ((LQ.scalar c s).obj (F₀(c).obj p)) ≫
          rL(f).map ((hG.scalarIso c s).hom.app (F₀(c).obj p)) ≫
          (LL.scalarRestriction f s).hom.app (G₀(c).obj (F₀(c).obj p)) := by
      rw [Category.assoc]; exact hG.restriction f s (F₀(c).obj p)
    show G₀(d).map (F₀(d).map ((LP.scalarRestriction f s).hom.app p)) ≫
        (comp_scalarIso LP LQ LL F G hF hG d (O.obj.map f.op s)).hom.app (rP(f).obj p) ≫
        (LL.scalar d (O.obj.map f.op s)).map (rH(f).app p) =
      rH(f).app ((LP.scalar c s).obj p) ≫
        rL(f).map ((comp_scalarIso LP LQ LL F G hF hG c s).hom.app p) ≫
        (LL.scalarRestriction f s).hom.app (G₀(c).obj (F₀(c).obj p))
    rw [e2, e3split, e1split, e1']
    show (G₀(d).map (F₀(d).map ((LP.scalarRestriction f s).hom.app p)) ≫
        ((G.toStrongTrans.app ⟨op d⟩).toFunctor.map
              ((hF.scalarIso d ((ConcreteCategory.hom (O.obj.map f.op)) s)).hom.app
                ((P.map f.op.toLoc).toFunctor.obj p)) ≫
            (hG.scalarIso d ((ConcreteCategory.hom (O.obj.map f.op)) s)).hom.app
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor.obj ((P.map f.op.toLoc).toFunctor.obj p))) ≫
          ((LL.scalar d ((ConcreteCategory.hom (O.obj.map f.op)) s)).map
              ((G.toStrongTrans.app ⟨op d⟩).toFunctor.map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
            (LL.scalar d ((ConcreteCategory.hom (O.obj.map f.op)) s)).map
              ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                ((F.toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) =
        ((G.toStrongTrans.app ⟨op d⟩).toFunctor.map
              ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LP.scalar c s).obj p)) ≫
            (G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LP.scalar c s).obj p))) ≫
        ((L.map f.op.toLoc).toFunctor.map
            ((G.toStrongTrans.app ⟨op c⟩).toFunctor.map ((hF.scalarIso c s).hom.app p)) ≫
          (L.map f.op.toLoc).toFunctor.map
            ((hG.scalarIso c s).hom.app ((F.toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ≫
          (LL.scalarRestriction f s).hom.app
            ((G.toStrongTrans.app ⟨op c⟩).toFunctor.obj ((F.toStrongTrans.app ⟨op c⟩).toFunctor.obj p))
    conv_lhs => simp only [← Category.assoc]
    have hB12 : G₀(d).map (F₀(d).map ((LP.scalarRestriction f s).hom.app p)) ≫
          G₀(d).map ((hF.scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p)) =
        G₀(d).map (F₀(d).map ((LP.scalarRestriction f s).hom.app p) ≫
          (hF.scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p)) :=
      (CategoryTheory.Functor.map_comp _ _ _).symm
    rw [hB12]
    have hCDE : (G₀(d).map (F₀(d).map ((LP.scalarRestriction f s).hom.app p) ≫
          (hF.scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p)) ≫
          (hG.scalarIso d (O.obj.map f.op s)).hom.app (F₀(d).obj (rP(f).obj p))) ≫
          (LL.scalar d (O.obj.map f.op s)).map (G₀(d).map (rF(f).app p)) =
        G₀(d).map (F₀(d).map ((LP.scalarRestriction f s).hom.app p) ≫
          (hF.scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p)) ≫
          (G₀(d).map ((LQ.scalar d (O.obj.map f.op s)).map (rF(f).app p)) ≫
            (hG.scalarIso d (O.obj.map f.op s)).hom.app (rQ(f).obj (F₀(c).obj p))) := by
      rw [Category.assoc, ← e4]
    rw [hCDE]
    rw [← Category.assoc]
    have hA'M : G₀(d).map (F₀(d).map ((LP.scalarRestriction f s).hom.app p) ≫
          (hF.scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p)) ≫
          G₀(d).map ((LQ.scalar d (O.obj.map f.op s)).map (rF(f).app p)) =
        G₀(d).map ((F₀(d).map ((LP.scalarRestriction f s).hom.app p) ≫
          (hF.scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p)) ≫
          (LQ.scalar d (O.obj.map f.op s)).map (rF(f).app p)) :=
      (CategoryTheory.Functor.map_comp (G.toStrongTrans.app ⟨op d⟩).toFunctor
        (F₀(d).map ((LP.scalarRestriction f s).hom.app p) ≫
          (hF.scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p))
        ((LQ.scalar d (O.obj.map f.op s)).map (rF(f).app p))).symm
    rw [hA'M]
    rw [hF']
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    have htail : G₀(d).map ((LQ.scalarRestriction f s).hom.app (F₀(c).obj p)) ≫
          ((hG.scalarIso d (O.obj.map f.op s)).hom.app (rQ(f).obj (F₀(c).obj p)) ≫
          (LL.scalar d (O.obj.map f.op s)).map (rG(f).app (F₀(c).obj p))) =
        rG(f).app ((LQ.scalar c s).obj (F₀(c).obj p)) ≫
          rL(f).map ((hG.scalarIso c s).hom.app (F₀(c).obj p)) ≫
          (LL.scalarRestriction f s).hom.app (G₀(c).obj (F₀(c).obj p)) := by
      rw [← Category.assoc, hG']
    rw [htail]
    conv_lhs => rhs; rw [← Category.assoc, e5]
    simp only [Category.assoc]
  one c p := by
    have hcell := comp_scalarIso_hom_app LP LQ LL F G hF hG c 1 p
    show (comp_scalarIso LP LQ LL F G hF hG c 1).hom.app p ≫
        (LL.scalarOne c).hom.app (G₀(c).obj (F₀(c).obj p)) =
      G₀(c).map (F₀(c).map ((LP.scalarOne c).hom.app p))
    rw [hcell, Category.assoc, hG.one, ← Functor.map_comp, hF.one]
  zero c p := by
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LL.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := LL.symmetric c
    letI := F.braided ⟨op c⟩
    letI := G.braided ⟨op c⟩
    letI := (F.comp G).braided ⟨op c⟩
    have hcell := comp_scalarIso_hom_app LP LQ LL F G hF hG c 0 p
    show (comp_scalarIso LP LQ LL F G hF hG c 0).hom.app p ≫
        (LL.scalarZero c).hom.app (G₀(c).obj (F₀(c).obj p)) =
      G₀(c).map (F₀(c).map ((LP.scalarZero c).hom.app p)) ≫
        (G₀(c).map (Functor.OplaxMonoidal.η F₀(c)) ≫ Functor.OplaxMonoidal.η G₀(c))
    rw [hcell, Category.assoc, hG.zero, ← Category.assoc, ← Functor.map_comp,
      hF.zero, Functor.map_comp, Category.assoc]
  mul c s t p := by
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LL.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := LL.symmetric c
    letI := F.braided ⟨op c⟩
    letI := G.braided ⟨op c⟩
    letI := LP.scalarMonoidal c s
    letI := LP.scalarMonoidal c t
    letI := LQ.scalarMonoidal c s
    letI := LQ.scalarMonoidal c t
    letI := LL.scalarMonoidal c s
    letI := LL.scalarMonoidal c t
    have hcell₂ := comp_scalarIso_hom_app LP LQ LL F G hF hG c (s * t) p
    have hcell₁ := comp_scalarIso_hom_app LP LQ LL F G hF hG c s ((LP.scalar c t).obj p)
    have hcell₃ := comp_scalarIso_hom_app LP LQ LL F G hF hG c t p
    have eNat := (hG.scalarIso c s).hom.naturality ((hF.scalarIso c t).hom.app p)
    have hF' := hF.mul c s t p
    have hG' := hG.mul c s t (F₀(c).obj p)
    simp only [Functor.comp_map, Functor.comp_obj] at eNat
    show (comp_scalarIso LP LQ LL F G hF hG c (s * t)).hom.app p ≫
        (LL.scalarMul c s t).hom.app (G₀(c).obj (F₀(c).obj p)) =
      G₀(c).map (F₀(c).map ((LP.scalarMul c s t).hom.app p)) ≫
        (comp_scalarIso LP LQ LL F G hF hG c s).hom.app ((LP.scalar c t).obj p) ≫
        (LL.scalar c s).map ((comp_scalarIso LP LQ LL F G hF hG c t).hom.app p)
    have ha :
        (comp_scalarIso LP LQ LL F G hF hG c (s * t)).hom.app p ≫
          (LL.scalarMul c s t).hom.app (G₀(c).obj (F₀(c).obj p)) =
        G₀(c).map ((hF.scalarIso c (s * t)).hom.app p) ≫
          (hG.scalarIso c (s * t)).hom.app (F₀(c).obj p) ≫
          (LL.scalarMul c s t).hom.app (G₀(c).obj (F₀(c).obj p)) := by
      rw [hcell₂, Category.assoc]
    have hb :
        G₀(c).map ((hF.scalarIso c (s * t)).hom.app p) ≫
          (hG.scalarIso c (s * t)).hom.app (F₀(c).obj p) ≫
          (LL.scalarMul c s t).hom.app (G₀(c).obj (F₀(c).obj p)) =
        G₀(c).map ((hF.scalarIso c (s * t)).hom.app p) ≫
          G₀(c).map ((LQ.scalarMul c s t).hom.app (F₀(c).obj p)) ≫
          (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
      rw [hG']
    have hc :
        G₀(c).map ((hF.scalarIso c (s * t)).hom.app p) ≫
          G₀(c).map ((LQ.scalarMul c s t).hom.app (F₀(c).obj p)) ≫
          (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) =
        G₀(c).map ((hF.scalarIso c (s * t)).hom.app p ≫
            (LQ.scalarMul c s t).hom.app (F₀(c).obj p)) ≫
          (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
      rw [← Category.assoc, ← Functor.map_comp]
    have hd :
        G₀(c).map ((hF.scalarIso c (s * t)).hom.app p ≫
            (LQ.scalarMul c s t).hom.app (F₀(c).obj p)) ≫
          (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) =
        G₀(c).map (F₀(c).map ((LP.scalarMul c s t).hom.app p)) ≫
          G₀(c).map ((hF.scalarIso c s).hom.app ((LP.scalar c t).obj p)) ≫
          G₀(c).map ((LQ.scalar c s).map ((hF.scalarIso c t).hom.app p)) ≫
          (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
      rw [hF']
      simp only [Functor.map_comp, Category.assoc]
    have he :
        G₀(c).map ((LQ.scalar c s).map ((hF.scalarIso c t).hom.app p)) ≫
          (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) =
        (hG.scalarIso c s).hom.app (F₀(c).obj ((LP.scalar c t).obj p)) ≫
          (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
      calc
        G₀(c).map ((LQ.scalar c s).map ((hF.scalarIso c t).hom.app p)) ≫
            (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
            (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p))
          = (G₀(c).map ((LQ.scalar c s).map ((hF.scalarIso c t).hom.app p)) ≫
              (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p))) ≫
              (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
              rw [← Category.assoc]
        _ = ((hG.scalarIso c s).hom.app (F₀(c).obj ((LP.scalar c t).obj p)) ≫
              (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p))) ≫
              (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
              rw [eNat]
        _ = (hG.scalarIso c s).hom.app (F₀(c).obj ((LP.scalar c t).obj p)) ≫
              (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
              (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
              rw [Category.assoc]
    have hf :
        G₀(c).map ((hF.scalarIso c s).hom.app ((LP.scalar c t).obj p)) ≫
          (hG.scalarIso c s).hom.app (F₀(c).obj ((LP.scalar c t).obj p)) ≫
          (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) =
        (comp_scalarIso LP LQ LL F G hF hG c s).hom.app ((LP.scalar c t).obj p) ≫
          (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
      calc
        G₀(c).map ((hF.scalarIso c s).hom.app ((LP.scalar c t).obj p)) ≫
            (hG.scalarIso c s).hom.app (F₀(c).obj ((LP.scalar c t).obj p)) ≫
            (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
            (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p))
          = (G₀(c).map ((hF.scalarIso c s).hom.app ((LP.scalar c t).obj p)) ≫
              (hG.scalarIso c s).hom.app (F₀(c).obj ((LP.scalar c t).obj p))) ≫
              ((LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
              (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p))) := by
              rw [← Category.assoc]
        _ = (comp_scalarIso LP LQ LL F G hF hG c s).hom.app ((LP.scalar c t).obj p) ≫
              (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
              (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
              rw [hcell₁]
    have hg :
        (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
          (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) =
        (LL.scalar c s).map ((comp_scalarIso LP LQ LL F G hF hG c t).hom.app p) := by
      rw [← Functor.map_comp, ← hcell₃]
    calc
      _ = G₀(c).map ((hF.scalarIso c (s * t)).hom.app p) ≫
            (hG.scalarIso c (s * t)).hom.app (F₀(c).obj p) ≫
            (LL.scalarMul c s t).hom.app (G₀(c).obj (F₀(c).obj p)) := ha
      _ = G₀(c).map ((hF.scalarIso c (s * t)).hom.app p) ≫
            G₀(c).map ((LQ.scalarMul c s t).hom.app (F₀(c).obj p)) ≫
            (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
            (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := hb
      _ = G₀(c).map ((hF.scalarIso c (s * t)).hom.app p ≫
            (LQ.scalarMul c s t).hom.app (F₀(c).obj p)) ≫
            (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
            (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := hc
      _ = G₀(c).map (F₀(c).map ((LP.scalarMul c s t).hom.app p)) ≫
            G₀(c).map ((hF.scalarIso c s).hom.app ((LP.scalar c t).obj p)) ≫
            G₀(c).map ((LQ.scalar c s).map ((hF.scalarIso c t).hom.app p)) ≫
            (hG.scalarIso c s).hom.app ((LQ.scalar c t).obj (F₀(c).obj p)) ≫
            (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := hd
      _ = G₀(c).map (F₀(c).map ((LP.scalarMul c s t).hom.app p)) ≫
            G₀(c).map ((hF.scalarIso c s).hom.app ((LP.scalar c t).obj p)) ≫
            (hG.scalarIso c s).hom.app (F₀(c).obj ((LP.scalar c t).obj p)) ≫
            (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
            (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
          rw [he]
      _ = G₀(c).map (F₀(c).map ((LP.scalarMul c s t).hom.app p)) ≫
            (comp_scalarIso LP LQ LL F G hF hG c s).hom.app ((LP.scalar c t).obj p) ≫
            (LL.scalar c s).map (G₀(c).map ((hF.scalarIso c t).hom.app p)) ≫
            (LL.scalar c s).map ((hG.scalarIso c t).hom.app (F₀(c).obj p)) := by
          rw [hf]
      _ = G₀(c).map (F₀(c).map ((LP.scalarMul c s t).hom.app p)) ≫
            (comp_scalarIso LP LQ LL F G hF hG c s).hom.app ((LP.scalar c t).obj p) ≫
            (LL.scalar c s).map ((comp_scalarIso LP LQ LL F G hF hG c t).hom.app p) := by
          rw [hg]
  scalarOnUnit c s := by
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LL.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := LL.symmetric c
    letI := F.braided ⟨op c⟩
    letI := G.braided ⟨op c⟩
    letI := (F.comp G).braided ⟨op c⟩
    letI := LP.scalarMonoidal c s
    letI := LQ.scalarMonoidal c s
    letI := LL.scalarMonoidal c s
    have hcell := comp_scalarIso_hom_app LP LQ LL F G hF hG c s (𝟙_ (P.obj ⟨op c⟩))
    have eNat := (hG.scalarIso c s).hom.naturality (Functor.OplaxMonoidal.η F₀(c))
    have hF' := hF.scalarOnUnit c s
    have hG' := hG.scalarOnUnit c s
    have hη : Functor.OplaxMonoidal.η H₀(c) =
        G₀(c).map (Functor.OplaxMonoidal.η F₀(c)) ≫ Functor.OplaxMonoidal.η G₀(c) := rfl
    have emap : ∀ {X Y : P.obj ⟨op c⟩} (u : X ⟶ Y),
        (H₀(c)).map u = G₀(c).map (F₀(c).map u) := fun u => rfl
    simp only [Functor.comp_map, Functor.comp_obj] at eNat
    show (comp_scalarIso LP LQ LL F G hF hG c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
        (LL.scalar c s).map (Functor.OplaxMonoidal.η (H₀(c))) ≫
        Functor.OplaxMonoidal.η (LL.scalar c s) =
      (H₀(c)).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
        Functor.OplaxMonoidal.η (H₀(c))
    have hstep1 :
        (comp_scalarIso LP LQ LL F G hF hG c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
          (LL.scalar c s).map (Functor.OplaxMonoidal.η (H₀(c))) ≫
          Functor.OplaxMonoidal.η (LL.scalar c s) =
        G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
          (hG.scalarIso c s).hom.app (F₀(c).obj (𝟙_ (P.obj ⟨op c⟩))) ≫
          (LL.scalar c s).map (G₀(c).map (Functor.OplaxMonoidal.η F₀(c))) ≫
          (LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
          Functor.OplaxMonoidal.η (LL.scalar c s) := by
      rw [hcell, hη, Functor.map_comp]
      simp only [Category.assoc]
    have hstep2 :
        (hG.scalarIso c s).hom.app (F₀(c).obj (𝟙_ (P.obj ⟨op c⟩))) ≫
          (LL.scalar c s).map (G₀(c).map (Functor.OplaxMonoidal.η F₀(c))) ≫
          (LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
          Functor.OplaxMonoidal.η (LL.scalar c s) =
        G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
          (hG.scalarIso c s).hom.app (𝟙_ (Q.obj ⟨op c⟩)) ≫
          (LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
          Functor.OplaxMonoidal.η (LL.scalar c s) := by
      calc
        (hG.scalarIso c s).hom.app (F₀(c).obj (𝟙_ (P.obj ⟨op c⟩))) ≫
            (LL.scalar c s).map (G₀(c).map (Functor.OplaxMonoidal.η F₀(c))) ≫
            (LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
            Functor.OplaxMonoidal.η (LL.scalar c s)
          = ((hG.scalarIso c s).hom.app (F₀(c).obj (𝟙_ (P.obj ⟨op c⟩))) ≫
              (LL.scalar c s).map (G₀(c).map (Functor.OplaxMonoidal.η F₀(c)))) ≫
              ((LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
                Functor.OplaxMonoidal.η (LL.scalar c s)) := by rw [← Category.assoc]
        _ = (G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
              (hG.scalarIso c s).hom.app (𝟙_ (Q.obj ⟨op c⟩))) ≫
              ((LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
                Functor.OplaxMonoidal.η (LL.scalar c s)) := by rw [← eNat]
        _ = G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
              (hG.scalarIso c s).hom.app (𝟙_ (Q.obj ⟨op c⟩)) ≫
              (LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
              Functor.OplaxMonoidal.η (LL.scalar c s) := by rw [Category.assoc]
    have hstep3 :
        (hG.scalarIso c s).hom.app (𝟙_ (Q.obj ⟨op c⟩)) ≫
          (LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
          Functor.OplaxMonoidal.η (LL.scalar c s) =
        G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
          Functor.OplaxMonoidal.η G₀(c) := hG'
    have hcombine :
        G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
            G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
            G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
            Functor.OplaxMonoidal.η G₀(c) =
        G₀(c).map (((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
            (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
            Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
            Functor.OplaxMonoidal.η G₀(c) := by
      calc
        G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
            G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
            G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
            Functor.OplaxMonoidal.η G₀(c)
          = (G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
              G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c)))) ≫
              (G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
                Functor.OplaxMonoidal.η G₀(c)) := by rw [← Category.assoc]
        _ = ((G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
              G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c)))) ≫
              G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s))) ≫
              Functor.OplaxMonoidal.η G₀(c) := by rw [← Category.assoc]
        _ = (G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
              (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
              G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s))) ≫
              Functor.OplaxMonoidal.η G₀(c) := by rw [← Functor.map_comp]
        _ = G₀(c).map (((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
              (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
              Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
              Functor.OplaxMonoidal.η G₀(c) := by rw [← Functor.map_comp]
    have hstep4 :
        G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
            G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
            G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
            Functor.OplaxMonoidal.η G₀(c) =
        (H₀(c)).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
            Functor.OplaxMonoidal.η (H₀(c)) := by
      rw [hcombine]
      have hF'' : ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
            (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
            Functor.OplaxMonoidal.η (LQ.scalar c s) =
          F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
            Functor.OplaxMonoidal.η F₀(c) := by
        calc
          ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
              (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
              Functor.OplaxMonoidal.η (LQ.scalar c s)
            = (hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
                (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c)) ≫
                Functor.OplaxMonoidal.η (LQ.scalar c s) := by rw [Category.assoc]
          _ = _ := hF'
      rw [hF'', Functor.map_comp]
      have hem : G₀(c).map (F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s))) =
          (H₀(c)).map (Functor.OplaxMonoidal.η (LP.scalar c s)) :=
        (emap (Functor.OplaxMonoidal.η (LP.scalar c s))).symm
      have hη' : G₀(c).map (Functor.OplaxMonoidal.η F₀(c)) ≫ Functor.OplaxMonoidal.η G₀(c) =
          Functor.OplaxMonoidal.η (H₀(c)) := hη.symm
      rw [hem, Category.assoc, hη']
    calc
      (comp_scalarIso LP LQ LL F G hF hG c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
          (LL.scalar c s).map (Functor.OplaxMonoidal.η (H₀(c))) ≫
          Functor.OplaxMonoidal.η (LL.scalar c s)
        = G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
            ((hG.scalarIso c s).hom.app (F₀(c).obj (𝟙_ (P.obj ⟨op c⟩))) ≫
              (LL.scalar c s).map (G₀(c).map (Functor.OplaxMonoidal.η F₀(c))) ≫
              (LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
              Functor.OplaxMonoidal.η (LL.scalar c s)) := by
          rw [hstep1]
      _ = G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
            (G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
              (hG.scalarIso c s).hom.app (𝟙_ (Q.obj ⟨op c⟩)) ≫
              (LL.scalar c s).map (Functor.OplaxMonoidal.η G₀(c)) ≫
              Functor.OplaxMonoidal.η (LL.scalar c s)) := by
          rw [hstep2]
      _ = G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
            (G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
              (G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
                Functor.OplaxMonoidal.η G₀(c))) := by
          rw [hstep3]
      _ = G₀(c).map ((hF.scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩))) ≫
            G₀(c).map ((LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c))) ≫
            G₀(c).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
            Functor.OplaxMonoidal.η G₀(c) := by
          rfl
      _ = (H₀(c)).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
            Functor.OplaxMonoidal.η (H₀(c)) := hstep4

section Inverse

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

set_option quotPrecheck false


set_option backward.isDefEq.respectTransparency false in
/-- The scalar cell of an inverse additive morphism, obtained by conjugating
the forward scalar cell along a fibrewise right inverse. -/
noncomputable def inverseScalarIso
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (K : PicardStackScalarCompatibility LP LQ F)
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (hF : ∀ c : C, (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence)
    (ε : ∀ c : C, (((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≅ 𝟭 (Q.obj ⟨op c⟩))
    (c : C) (s : O.obj.obj (op c)) :
    LQ.scalar c s ⋙ ((G.toStrongTrans.app ⟨op c⟩).toFunctor) ≅ ((G.toStrongTrans.app ⟨op c⟩).toFunctor) ⋙ LP.scalar c s := by
  letI : (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence := hF c
  let eC := (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).asEquivalence
  let εc := ε c
  refine NatIso.ofComponents (fun q =>
    eC.fullyFaithfulFunctor.preimageIso
      (εc.app ((LQ.scalar c s).obj q) ≪≫
        (LQ.scalar c s).mapIso (εc.app q).symm ≪≫
        ((K.scalarIso c s).app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q)).symm)) ?_
  intro q q' f
  apply eC.functor.map_injective
  simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, Functor.comp_obj, Functor.comp_map,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
  have hmid :
      (LQ.scalar c s).map f ≫ (LQ.scalar c s).map (εc.inv.app q') =
        (LQ.scalar c s).map (εc.inv.app q) ≫
          (LQ.scalar c s).map (((((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor))).map f) := by
    calc
      _ = (LQ.scalar c s).map (f ≫ εc.inv.app q') :=
        ((LQ.scalar c s).map_comp f (εc.inv.app q')).symm
      _ = (LQ.scalar c s).map (εc.inv.app q ≫ ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor))).map f) := by
        congr 1
        simpa only [Functor.id_map] using εc.inv.naturality f
      _ = _ := ((LQ.scalar c s).map_comp (εc.inv.app q) (((((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor))).map f))
  have hK :
      (LQ.scalar c s).map (((((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor))).map f) ≫
          (K.scalarIso c s).inv.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q') =
        (K.scalarIso c s).inv.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q) ≫
          (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LP.scalar c s).map ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).map f)) := by
    simpa only [Functor.comp_map] using
      (K.scalarIso c s).inv.naturality ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).map f)
  have h1 := congrArg
    (fun g => g ≫ (LQ.scalar c s).map (εc.inv.app q') ≫
      (K.scalarIso c s).inv.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q'))
    (εc.hom.naturality ((LQ.scalar c s).map f))
  have h2 := congrArg
    (fun g => εc.hom.app ((LQ.scalar c s).obj q) ≫ g ≫
      (K.scalarIso c s).inv.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q')) hmid
  have h3 := congrArg
    (fun g => (εc.hom.app ((LQ.scalar c s).obj q) ≫
      (LQ.scalar c s).map (εc.inv.app q)) ≫ g) hK
  have h1' := by
    simpa only [Functor.comp_map, Functor.id_map, Category.assoc] using h1
  have h2' := by
    simpa only [Category.assoc] using h2
  have h3' := by
    simpa only [Category.assoc] using h3
  simpa only [eC, Functor.asEquivalence_functor, Functor.comp_map,
    Functor.id_map, Category.assoc] using
    h1'.trans (h2'.trans h3')

set_option backward.isDefEq.respectTransparency false in
/-- The conjugated scalar cell of the inverse morphism, read after the forward
functor on each fibre. -/
theorem inverseScalarIso_map_hom_app
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (K : PicardStackScalarCompatibility LP LQ F)
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (hF : ∀ c : C, (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence)
    (ε : ∀ c : C, (((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≅ 𝟭 (Q.obj ⟨op c⟩))
    (c : C) (s : O.obj.obj (op c)) (q : Q.obj ⟨op c⟩) :
    (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((inverseScalarIso LP LQ F K G hF ε c s).hom.app q) =
      (ε c).hom.app ((LQ.scalar c s).obj q) ≫
        (LQ.scalar c s).map ((ε c).inv.app q) ≫
        (K.scalarIso c s).inv.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q) := by
  letI : (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence := hF c
  let eC := (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).asEquivalence
  simp only [inverseScalarIso, eC, Functor.asEquivalence_functor,
    NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
    Functor.comp_map, Category.assoc] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse scalar cell satisfies the unit law. -/
theorem inverseScalarIso_one
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (K : PicardStackScalarCompatibility LP LQ F)
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (hF : ∀ c : C, (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence)
    (ε : ∀ c : C, (((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≅ 𝟭 (Q.obj ⟨op c⟩))
    (c : C) (p : Q.obj ⟨op c⟩) :
    (inverseScalarIso LP LQ F K G hF ε c 1).hom.app p ≫
        (LP.scalarOne c).hom.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj p) =
      (((G.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalarOne c).hom.app p) := by
        letI : ((F.toStrongTrans.app ⟨op c⟩).toFunctor).IsEquivalence := hF c
        let eC := ((F.toStrongTrans.app ⟨op c⟩).toFunctor).asEquivalence
        let εc := ε c
        have hKone :
            (K.scalarIso c 1).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalarOne c).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
              (LQ.scalarOne c).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          have h := K.one c (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)
          calc
            _ = (K.scalarIso c 1).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                ((K.scalarIso c 1).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                  (LQ.scalarOne c).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
              rw [← h]
            _ = _ := by simp [Category.assoc]
        apply eC.functor.map_injective
        simp only [Functor.map_comp]
        calc
          _ = εc.hom.app ((LQ.scalar c 1).obj p) ≫
              (LQ.scalar c 1).map (εc.inv.app p) ≫
              (K.scalarIso c 1).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalarOne c).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            simp only [εc, eC, Functor.asEquivalence_functor,
              inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εc.hom.app ((LQ.scalar c 1).obj p) ≫
              (LQ.scalar c 1).map (εc.inv.app p) ≫
              (LQ.scalarOne c).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hKone]
          _ = εc.hom.app ((LQ.scalar c 1).obj p) ≫
              (LQ.scalarOne c).hom.app p ≫ εc.inv.app p := by
              simpa only [Functor.comp_obj, Functor.id_obj, Functor.id_map, Category.assoc] using
              congrArg (fun g => εc.hom.app ((LQ.scalar c 1).obj p) ≫ g)
                ((LQ.scalarOne c).hom.naturality (εc.inv.app p))
          _ = (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalarOne c).hom.app p) := by
            calc
              _ = (εc.hom.app ((LQ.scalar c 1).obj p) ≫
                    (𝟭 (Q.obj ⟨op c⟩)).map ((LQ.scalarOne c).hom.app p)) ≫
                    εc.inv.app p := by simp only [Functor.id_map, Category.assoc]
              _ = ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalarOne c).hom.app p) ≫
                    εc.hom.app p) ≫ εc.inv.app p := by
                simpa only [Functor.id_obj, Functor.id_map, Category.assoc] using
                  congrArg (fun g => g ≫ εc.inv.app p)
                    (εc.hom.naturality ((LQ.scalarOne c).hom.app p)).symm
              _ = _ := by simp [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse scalar cell satisfies the zero law. -/
theorem inverseScalarIso_zero
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (K : PicardStackScalarCompatibility LP LQ F)
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (hF : ∀ c : C, (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence)
    (ε : ∀ c : C, (((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≅ 𝟭 (Q.obj ⟨op c⟩))
    (c : C) :
    letI := LQ.monoidal c
    letI := LP.monoidal c
    letI := LQ.symmetric c
    letI := LP.symmetric c
    letI := F.braided ⟨op c⟩
    letI := G.braided ⟨op c⟩
    (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
        Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) =
      (ε c).hom.app (𝟙_ (Q.obj ⟨op c⟩))) →
    ∀ (p : Q.obj ⟨op c⟩),
      (inverseScalarIso LP LQ F K G hF ε c 0).hom.app p ≫
          (LP.scalarZero c).hom.app (((G.toStrongTrans.app ⟨op c⟩).toFunctor).obj p) =
        ((G.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LQ.scalarZero c).hom.app p) ≫
          Functor.OplaxMonoidal.η ((G.toStrongTrans.app ⟨op c⟩).toFunctor) := by
        intro hunit p
        letI : ((F.toStrongTrans.app ⟨op c⟩).toFunctor).IsEquivalence := hF c
        let eC := ((F.toStrongTrans.app ⟨op c⟩).toFunctor).asEquivalence
        let εc := ε c
        letI := LP.monoidal c
        letI := LQ.monoidal c
        letI := LP.symmetric c
        letI := LQ.symmetric c
        letI := F.braided ⟨op c⟩
        letI := G.braided ⟨op c⟩
        have hunitC := hunit
        have hKzero := K.zero c (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)
        have hKzero' :
            (K.scalarIso c 0).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalarZero c).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) =
              (LQ.scalarZero c).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          calc
            _ = (K.scalarIso c 0).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                ((K.scalarIso c 0).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                  (LQ.scalarZero c).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by rw [← hKzero]
            _ = _ := by simp [Category.assoc]
        have hzeroNat :
            (LQ.scalar c 0).map (εc.inv.app p) ≫
              (LQ.scalarZero c).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalarZero c).hom.app p := by
          simpa only [Functor.comp_obj, Functor.id_obj,
            Monoidal.tensorUnit_obj, Monoidal.tensorUnit_map, Category.comp_id] using
            (LQ.scalarZero c).hom.naturality (εc.inv.app p)
        have hepsZero :
            εc.hom.app ((LQ.scalar c 0).obj p) ≫ (LQ.scalarZero c).hom.app p =
              (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalarZero c).hom.app p) ≫
                εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
          simpa only [Functor.id_map, Functor.id_obj, Monoidal.tensorUnit_obj] using
            (εc.hom.naturality ((LQ.scalarZero c).hom.app p)).symm
        apply eC.functor.map_injective
        apply (cancel_mono (Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor))).mp
        calc
          _ = εc.hom.app ((LQ.scalar c 0).obj p) ≫
                (LQ.scalar c 0).map (εc.inv.app p) ≫
                (K.scalarIso c 0).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalarZero c).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) := by
            simp only [εc, eC, Functor.asEquivalence_functor,
              inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εc.hom.app ((LQ.scalar c 0).obj p) ≫
                (LQ.scalar c 0).map (εc.inv.app p) ≫
                (LQ.scalarZero c).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hKzero']
          _ = εc.hom.app ((LQ.scalar c 0).obj p) ≫
                (LQ.scalarZero c).hom.app p := by rw [hzeroNat]
          _ = (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalarZero c).hom.app p) ≫
                εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
            rw [hepsZero]
          _ = ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalarZero c).hom.app p) ≫
                ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) := by
            rw [← hunitC]
            simp only [Category.assoc]
          _ = ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarZero c).hom.app p) ≫
                  Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) := by
            change
              (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarZero c).hom.app p)) ≫
                ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) =
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarZero c).hom.app p) ≫
                Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor)
            rw [← ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse scalar cell satisfies the multiplication law. -/
theorem inverseScalarIso_mul
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (K : PicardStackScalarCompatibility LP LQ F)
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (hF : ∀ c : C, (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence)
    (ε : ∀ c : C, (((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≅ 𝟭 (Q.obj ⟨op c⟩))
    (hKG : ∀ (c : C) (s : O.obj.obj (op c)) (q : Q.obj ⟨op c⟩),
      (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((inverseScalarIso LP LQ F K G hF ε c s).hom.app q) =
        (ε c).hom.app ((LQ.scalar c s).obj q) ≫
          (LQ.scalar c s).map ((ε c).inv.app q) ≫
          (K.scalarIso c s).inv.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q))
    (c : C) (s t : O.obj.obj (op c)) (p : Q.obj ⟨op c⟩) :
    (inverseScalarIso LP LQ F K G hF ε c (s * t)).hom.app p ≫
      (LP.scalarMul c s t).hom.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj p) =
    (((G.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalarMul c s t).hom.app p) ≫
      (inverseScalarIso LP LQ F K G hF ε c s).hom.app ((LQ.scalar c t).obj p) ≫
      (LP.scalar c s).map ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p) := by
        letI : ((F.toStrongTrans.app ⟨op c⟩).toFunctor).IsEquivalence := hF c
        let eC := ((F.toStrongTrans.app ⟨op c⟩).toFunctor).asEquivalence
        let εc := ε c
        have hKmul :
            (K.scalarIso c (s * t)).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalarMul c s t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalarMul c s t).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          have h := K.mul c s t (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)
          calc
            _ = (K.scalarIso c (s * t)).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalarMul c s t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                  (K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                  (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
              simp only [Category.assoc]
            _ = (K.scalarIso c (s * t)).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                ((K.scalarIso c (s * t)).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                  (LQ.scalarMul c s t).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
              rw [← h]
            _ = _ := by simp [Category.assoc]
        have hnatS :
            ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalar c s).map
                ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p)) ≫
              (K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          have hnat := congrArg
            (fun g => g ≫ (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))
            ((K.scalarIso c s).hom.naturality
              ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p))
          simpa only [← Category.assoc, Functor.comp_map, Functor.comp_obj] using hnat
        have hcancelS :
            (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalar c s).map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) :=
          (Iso.app (K.scalarIso c s) (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p))).inv_hom_id_assoc _
        have hmid :
            ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p) ≫
              (K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) =
            εc.hom.app ((LQ.scalar c t).obj p) ≫ (LQ.scalar c t).map (εc.inv.app p) := by
          calc
            _ = εc.hom.app ((LQ.scalar c t).obj p) ≫ (LQ.scalar c t).map (εc.inv.app p) ≫
                (K.scalarIso c t).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                (K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) := by
              rw [hKG c t p]
              simp only [Category.assoc, εc] <;> rfl
            _ = εc.hom.app ((LQ.scalar c t).obj p) ≫ (LQ.scalar c t).map (εc.inv.app p) := by
              rw [Iso.inv_hom_id_app, ← Category.assoc]
              exact Category.comp_id _
        have hmidQ :
            (LQ.scalar c s).map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalar c s).map (εc.hom.app ((LQ.scalar c t).obj p) ≫
              (LQ.scalar c t).map (εc.inv.app p)) := by
          rw [← Functor.map_comp, hmid]
        have hεcancel' :
            εc.inv.app ((LQ.scalar c t).obj p) ≫ εc.hom.app ((LQ.scalar c t).obj p) ≫
              (LQ.scalar c t).map (εc.inv.app p) =
            (LQ.scalar c t).map (εc.inv.app p) :=
          (Iso.app εc ((LQ.scalar c t).obj p)).inv_hom_id_assoc _
        have hεQ :
            (LQ.scalar c s).map (εc.inv.app ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map (εc.hom.app ((LQ.scalar c t).obj p) ≫
                (LQ.scalar c t).map (εc.inv.app p)) =
            (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)) := by
          rw [← Functor.map_comp, hεcancel']
        have hcancelSmid :
            (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalar c s).map (εc.hom.app ((LQ.scalar c t).obj p) ≫
              (LQ.scalar c t).map (εc.inv.app p)) := by
          rw [hcancelS, hmidQ]
        have hεcancelQ :
            (LQ.scalar c s).map
                (εc.inv.app
                  ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map
                (εc.hom.app
                  ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)) =
            (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)) := by
          rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
            (LQ.scalar c s).map_id]
          exact Category.id_comp _
        apply eC.functor.map_injective
        apply (cancel_mono ((K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
          (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))).mp
        calc
          _ = εc.hom.app ((LQ.scalar c (s * t)).obj p) ≫
              (LQ.scalar c (s * t)).map (εc.inv.app p) ≫
              (K.scalarIso c (s * t)).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalarMul c s t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            simp only [εc, eC, Functor.asEquivalence_functor,
              inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εc.hom.app ((LQ.scalar c (s * t)).obj p) ≫
              (LQ.scalar c (s * t)).map (εc.inv.app p) ≫
              (LQ.scalarMul c s t).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hKmul]
          _ = εc.hom.app ((LQ.scalar c (s * t)).obj p) ≫
              ((LQ.scalarMul c s t).hom.app p ≫
                (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p))) := by
            congr 1
            simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using
              (LQ.scalarMul c s t).hom.naturality (εc.inv.app p)
          _ = (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalarMul c s t).hom.app p) ≫
              εc.hom.app ((LQ.scalar c s).obj ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)) := by
            simpa only [Functor.id_map, Functor.id_obj, Functor.comp_obj, Category.assoc] using
              congrArg (fun g => g ≫ (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)))
                (εc.hom.naturality ((LQ.scalarMul c s t).hom.app p)).symm
          _ = ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarMul c s t).hom.app p) ≫
                (inverseScalarIso LP LQ F K G hF ε c s).hom.app ((LQ.scalar c t).obj p) ≫
                (LP.scalar c s).map
                  ((inverseScalarIso LP LQ F K G hF ε c t).hom.app p)) ≫
              ((K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
            simp only [εc, Functor.comp_map, Functor.map_comp, Category.assoc,
              hKG c s ((LQ.scalar c t).obj p), hnatS, hcancelSmid, hεcancelQ,
              Category.id_comp] <;> rfl

set_option backward.isDefEq.respectTransparency false in
/-- The inverse scalar cell satisfies the unit-object law. -/
theorem inverseScalarIso_scalarOnUnit
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (K : PicardStackScalarCompatibility LP LQ F)
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (hF : ∀ c : C, (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence)
    (ε : ∀ c : C, (((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≅ 𝟭 (Q.obj ⟨op c⟩))
    (c : C) :
    letI := LQ.monoidal c
    letI := LP.monoidal c
    letI := LQ.symmetric c
    letI := LP.symmetric c
    letI := F.braided ⟨op c⟩
    letI := G.braided ⟨op c⟩
    (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
        Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) =
      (ε c).hom.app (𝟙_ (Q.obj ⟨op c⟩))) →
    ∀ (s : O.obj.obj (op c)),
      letI := LQ.scalarMonoidal c s
      letI := LP.scalarMonoidal c s
      (inverseScalarIso LP LQ F K G hF ε c s).hom.app (𝟙_ (Q.obj ⟨op c⟩)) ≫
          (LP.scalar c s).map (Functor.OplaxMonoidal.η ((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
          Functor.OplaxMonoidal.η (LP.scalar c s) =
        ((G.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
          Functor.OplaxMonoidal.η ((G.toStrongTrans.app ⟨op c⟩).toFunctor) := by
        intro hunit s
        letI : ((F.toStrongTrans.app ⟨op c⟩).toFunctor).IsEquivalence := hF c
        let eC := ((F.toStrongTrans.app ⟨op c⟩).toFunctor).asEquivalence
        let εc := ε c
        letI := LP.monoidal c
        letI := LQ.monoidal c
        letI := LP.symmetric c
        letI := LQ.symmetric c
        letI := F.braided ⟨op c⟩
        letI := G.braided ⟨op c⟩
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (Pseudofunctor.StrongTrans.id Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
        letI := LP.scalarMonoidal c s
        letI := LQ.scalarMonoidal c s
        have hunitC := hunit
        have hKunit :
            (K.scalarIso c s).inv.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) =
            (LQ.scalar c s).map (Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              Functor.OplaxMonoidal.η (LQ.scalar c s) := by
          have h := K.scalarOnUnit c s
          calc
            _ = (K.scalarIso c s).inv.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
                ((K.scalarIso c s).hom.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
                  (LQ.scalar c s).map (Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                  Functor.OplaxMonoidal.η (LQ.scalar c s)) := by rw [← h]
            _ = _ := by simp [Category.assoc]
        have hnatηG :
            (K.scalarIso c s).inv.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalar c s).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) =
            (LQ.scalar c s).map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              (K.scalarIso c s).inv.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) := by
          have hnat := congrArg
            (fun g => g ≫ ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor))
            ((K.scalarIso c s).inv.naturality (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)).symm
          simpa only [← Category.assoc, Functor.comp_map] using hnat
        have hεcancel :
            (εc.inv.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) = 𝟙 _ := by
          rw [Category.assoc, hunitC]
          exact (Iso.app εc _).inv_hom_id
        apply eC.functor.map_injective
        apply (cancel_mono (Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor))).mp
        calc
          _ = εc.hom.app ((LQ.scalar c s).obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (εc.inv.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (K.scalarIso c s).inv.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((LP.scalar c s).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) := by
            simp only [εc, eC, Functor.asEquivalence_functor,
              inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εc.hom.app ((LQ.scalar c s).obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (εc.inv.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              (K.scalarIso c s).inv.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
              ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) := by
            rw [hnatηG]
          _ = εc.hom.app ((LQ.scalar c s).obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (εc.inv.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              (LQ.scalar c s).map (Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              Functor.OplaxMonoidal.η (LQ.scalar c s) := by
            rw [hKunit]
          _ = εc.hom.app ((LQ.scalar c s).obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              Functor.OplaxMonoidal.η (LQ.scalar c s) := by
            simp only [← Category.assoc, ← Functor.map_comp, hεcancel, Functor.id_obj]
            rw [(LQ.scalar c s).map_id, Category.comp_id]
          _ = (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
              εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
            simpa only [Functor.id_map, Category.assoc] using
              (εc.hom.naturality (Functor.OplaxMonoidal.η (LQ.scalar c s))).symm
          _ = ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
                Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
              Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) := by
            simp only [εc, Functor.comp_map, Functor.map_comp, Category.assoc, ← hunitC]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse scalar cell satisfies the restriction law. -/
theorem inverseScalarIso_restriction
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (K : PicardStackScalarCompatibility LP LQ F)
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (hF : ∀ c : C, (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence)
    (ε : ∀ c : C, (((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≅ 𝟭 (Q.obj ⟨op c⟩))
    (hKG : ∀ (c : C) (s : O.obj.obj (op c)) (q : Q.obj ⟨op c⟩),
      (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((inverseScalarIso LP LQ F K G hF ε c s).hom.app q) =
        (ε c).hom.app ((LQ.scalar c s).obj q) ≫
          (LQ.scalar c s).map ((ε c).inv.app q) ≫
          (K.scalarIso c s).inv.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q))
    (hεrestr_all : ∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) (q : Q.obj ⟨op c⟩),
      (ε d).hom.app ((Q.map f.op.toLoc).toFunctor.obj q) =
        (((F.toStrongTrans.app ⟨op d⟩).toFunctor)).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
          (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q) ≫
          (Q.map f.op.toLoc).toFunctor.map ((ε c).hom.app q))
    {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) (p : Q.obj ⟨op c⟩) :
    (((G.toStrongTrans.app ⟨op d⟩).toFunctor)).map ((LQ.scalarRestriction f s).hom.app p) ≫
      (inverseScalarIso LP LQ F K G hF ε d (O.obj.map f.op s)).hom.app
        ((Q.map f.op.toLoc).toFunctor.obj p) ≫
      (LP.scalar d (O.obj.map f.op s)).map
        ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p) =
    (G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p) ≫
      (P.map f.op.toLoc).toFunctor.map
        ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p) ≫
      (LP.scalarRestriction f s).hom.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj p) := by
        set s' := O.obj.map f.op s with hs'
        letI : ((F.toStrongTrans.app ⟨op c⟩).toFunctor).IsEquivalence := hF c
        letI : ((F.toStrongTrans.app ⟨op d⟩).toFunctor).IsEquivalence := hF d
        let eC := ((F.toStrongTrans.app ⟨op d⟩).toFunctor).asEquivalence
        let εc := ε c
        let εd := ε d
        have hεrestr (q : Q.obj ⟨op c⟩) :
            εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj q) =
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
                (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
                (Q.map f.op.toLoc).toFunctor.map (εc.hom.app q) := by
          exact hεrestr_all f s q
        have hεrestrInv (q : Q.obj ⟨op c⟩) :
            εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj q) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) =
            (Q.map f.op.toLoc).toFunctor.map (εc.inv.app q) := by
          apply (cancel_mono ((Q.map f.op.toLoc).toFunctor.map (εc.hom.app q))).mp
          simp only [Category.assoc, ← hεrestr q, ← Functor.map_comp,
            Iso.inv_hom_id_app, Functor.map_id, Functor.id_obj]
          exact ((Q.map f.op.toLoc).toFunctor.map_id q).symm
        have hKrestr := K.restriction f s (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)
        simp only [← hs'] at hKrestr
        have hL2 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (LQ.scalar d s').obj ((Q.map f.op.toLoc).toFunctor.obj p) ⟶ Z),
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
                εd.hom.app ((LQ.scalar d s').obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫ Y =
              εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
                (LQ.scalarRestriction f s).hom.app p ≫ Y := by
          intro Z Y
          show ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
              εd.hom.app ((LQ.scalar d ((O.obj.map f.op) s)).obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫ Y =
            εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫ Y
          simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_map] using
            congrArg (· ≫ Y)
              (εd.hom.naturality ((LQ.scalarRestriction f s).hom.app p))
        have hL3 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : ((LP.scalar d s') ⋙ ((F.toStrongTrans.app ⟨op d⟩).toFunctor)).obj ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ⟶ Z),
              (K.scalarIso d s').inv.app (((G).toStrongTrans.app ⟨op d⟩).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((LP.scalar d s').map
                  ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫ Y =
              (LQ.scalar d s').map (((F.toStrongTrans.app ⟨op d⟩).toFunctor).map
                  ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
                (K.scalarIso d s').inv.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y := by
          intro Z Y
          simpa using
            congrArg (· ≫ Y)
              ((K.scalarIso d s').inv.naturality
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)).symm
        have hL4 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (((F.toStrongTrans.app ⟨op d⟩).toFunctor) ⋙ LQ.scalar d s').obj
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ⟶ Z),
              (K.scalarIso d s').inv.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                (K.scalarIso d s').hom.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y = Y :=
          fun Y => (Iso.app (K.scalarIso d s')
            ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))).inv_hom_id_assoc Y
        have hL6 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (LQ.scalar d s').obj ((Q.map f.op.toLoc).toFunctor.obj
                (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              (LQ.scalarRestriction f s).hom.app p ≫
                (LQ.scalar d s').map ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) ≫ Y =
              (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
                (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y := by
          intro Z Y
          show (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d ((O.obj.map f.op) s)).map ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) ≫ Y =
            (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y
          simpa only [← Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_obj] using
            congrArg (· ≫ Y)
              ((LQ.scalarRestriction f s).hom.naturality (εc.inv.app p)).symm
        have hL7 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
                (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫ Y =
              (((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op d⟩).toFunctor)).map
                  ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p))) ≫
                εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj
                  ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y := by
          intro Z Y
          simpa only [Category.assoc, Functor.id_map, Functor.comp_obj, Functor.id_obj] using
            congrArg (· ≫ Y)
              (εd.hom.naturality
                ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)))).symm
        have hL8 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj
                  ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y =
                ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                    ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
                  (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                    (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
                  (Q.map f.op.toLoc).toFunctor.map
                    (εc.hom.app ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y := by
          intro Z Y
          simpa only [Category.assoc] using
            congrArg (· ≫ Y) (hεrestr ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))
        have hL9 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : ((F.toStrongTrans.app ⟨op d⟩).toFunctor).obj ((P.map f.op.toLoc).toFunctor.obj
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))) ⟶ Z),
              (((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op d⟩).toFunctor)).map
                  ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p : p ⟶ ((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
                ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y =
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  ((LQ.scalar c s).obj p)) ≫
                ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((P.map f.op.toLoc).toFunctor.map
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p : p ⟶ ((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))) ≫ Y := by
          intro Z Y
          have hnat := congrArg (fun u => ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map u)
            ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.naturality
              ((LQ.scalar c s).map (εc.inv.app p : p ⟶ ((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))
          simp only [Functor.map_comp, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
            Cat.Hom.comp_toFunctor, Category.assoc] at hnat
          simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
            Cat.Hom.comp_toFunctor] using congrArg (· ≫ Y) hnat
        have hL10 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))) ⟶ Z),
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((P.map f.op.toLoc).toFunctor.map
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p : p ⟶ ((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))) ≫
                (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y =
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
                (Q.map f.op.toLoc).toFunctor.map ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map
                  ((LQ.scalar c s).map (εc.inv.app p : p ⟶ ((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y := by
          intro Z Y
          simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
              Cat.Hom.comp_toFunctor] using
            congrArg (· ≫ Y)
              ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.naturality
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p : p ⟶ ((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))))
        have hmidc :
            ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p) ≫
              (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) =
            εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p) := by
          calc
            _ = εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p) ≫
                (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) := by
              rw [hKG c s p]
              simp only [Category.assoc, εc] <;> rfl
            _ = εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p) := by
              rw [Iso.inv_hom_id_app, ← Category.assoc]
              exact Category.comp_id _
        have hR3 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj ((LP.scalar c s).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((P.map f.op.toLoc).toFunctor.map
                  ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p)) ≫
                (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  ((LP.scalar c s).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y =
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
                (Q.map f.op.toLoc).toFunctor.map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                  ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p)) ≫ Y := by
          intro Z Y
          simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
              Cat.Hom.comp_toFunctor] using
            congrArg (· ≫ Y)
              ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.naturality
                ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p))
        have hR4 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              (Q.map f.op.toLoc).toFunctor.map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                  ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p)) ≫
                (Q.map f.op.toLoc).toFunctor.map
                  ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y =
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p)) ≫ Y :=
          fun Y => by rw [← Category.assoc, ← Functor.map_comp, hmidc]
        have hR5 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p)) ≫ Y =
              (Q.map f.op.toLoc).toFunctor.map
                ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalar c s).map (εc.inv.app p)) ≫
                  εc.hom.app ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y :=
          fun Y => congrArg (fun u => (Q.map f.op.toLoc).toFunctor.map u ≫ Y)
            (by simpa only [Functor.id_map, Functor.comp_obj, Functor.id_obj] using
              (εc.hom.naturality ((LQ.scalar c s).map (εc.inv.app p))).symm)
        have hcomb :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              (Q.map f.op.toLoc).toFunctor.map
                  ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalar c s).map (εc.inv.app p))) ≫
                (Q.map f.op.toLoc).toFunctor.map
                  (εc.hom.app ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y =
              (Q.map f.op.toLoc).toFunctor.map
                ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalar c s).map (εc.inv.app p)) ≫
                  εc.hom.app ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y :=
          fun Y => by rw [← Category.assoc, ← Functor.map_comp]
        have h6base :
            (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) =
            (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          show (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d ((O.obj.map f.op) s)).map
                ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) =
            (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))
          simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using
            ((LQ.scalarRestriction f s).hom.naturality (εc.inv.app p)).symm
        apply eC.functor.map_injective
        apply (cancel_mono ((K.scalarIso d s').hom.app
          ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
          (LQ.scalar d s').map
            ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))).mp
        calc
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((inverseScalarIso LP LQ F K G hF ε d ((O.obj.map f.op) s)).hom.app
                ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((LP.scalar d ((O.obj.map f.op) s)).map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            simp only [eC, Functor.asEquivalence_functor, Functor.map_comp, Category.assoc]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
              εd.hom.app ((LQ.scalar d s').obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (LQ.scalar d s').map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (K.scalarIso d s').inv.app
                (((G).toStrongTrans.app ⟨op d⟩).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((LP.scalar d s').map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            show ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
                ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((inverseScalarIso LP LQ F K G hF ε d (((O.obj.map f.op) s))).hom.app
                  ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((LP.scalar d (((O.obj.map f.op) s))).map
                  ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
                (K.scalarIso d s').hom.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                (LQ.scalar d s').map
                  ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
                εd.hom.app ((LQ.scalar d (((O.obj.map f.op) s))).obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                (LQ.scalar d (((O.obj.map f.op) s))).map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                (K.scalarIso d (((O.obj.map f.op) s))).inv.app
                  (((G).toStrongTrans.app ⟨op d⟩).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((LP.scalar d (((O.obj.map f.op) s))).map
                  ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
                (K.scalarIso d s').hom.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                (LQ.scalar d s').map
                  ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))
            simp only [εd, eC, Functor.asEquivalence_functor,
              inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (K.scalarIso d s').inv.app
                (((G).toStrongTrans.app ⟨op d⟩).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((LP.scalar d s').map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL2]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (LQ.scalar d s').map (((F.toStrongTrans.app ⟨op d⟩).toFunctor).map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (K.scalarIso d s').inv.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL3]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (LQ.scalar d s').map (((F.toStrongTrans.app ⟨op d⟩).toFunctor).map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL4]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map
                ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) := by
            simp only [← Functor.map_comp, hεrestrInv p]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [h6base]
          _ = (((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op d⟩).toFunctor)).map
                ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p))) ≫
              εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL7]
          _ = (((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op d⟩).toFunctor)).map
                ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p))) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL8]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((P.map f.op.toLoc).toFunctor.map
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)))) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL9]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map
                ((LQ.scalar c s).map (εc.inv.app p))) ≫
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL10]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map
                ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ ((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((LQ.scalar c s).map (εc.inv.app p)) ≫
                  εc.hom.app ((LQ.scalar c s).obj (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hcomb]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [← hR5]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map (((F.toStrongTrans.app ⟨op c⟩).toFunctor).map
                ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p)) ≫
              (Q.map f.op.toLoc).toFunctor.map
                ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [← hR4]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((P.map f.op.toLoc).toFunctor.map
                ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                ((LP.scalar c s).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map
                ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalarRestriction f s).hom.app (((F.toStrongTrans.app ⟨op c⟩).toFunctor).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [← hR3]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((P.map f.op.toLoc).toFunctor.map
                ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p)) ≫
              ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((LP.scalarRestriction f s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [← hKrestr]
          _ = ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                ((LQ.scalar c s).obj p) ≫
              (P.map f.op.toLoc).toFunctor.map
                ((inverseScalarIso LP LQ F K G hF ε c s).hom.app p) ≫
              (LP.scalarRestriction f s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              ((K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
            simp only [Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A fibrewise equivalence of linear Picard stacks that is scalar compatible
has an additive inverse which is scalar compatible. -/
theorem PicardStackScalarCompatibility.exists_inverse
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q)
    (F : PicardStackMorphism P Q
      (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
      (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
      (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
    (K : PicardStackScalarCompatibility LP LQ F)
    (hF : ∀ c : C, (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).IsEquivalence) :
    ∃ (G : PicardStackMorphism Q P
        (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f)),
      ∃ (_ : PicardStackScalarCompatibility LQ LP G),
        (F.comp G).IsIsomorphic (PicardStackMorphism.id) ∧
        (G.comp F).IsIsomorphic (PicardStackMorphism.id) := by
  let PD : PicardStackDiagram Cᵒᵖ :=
    { diagram := P
      monoidal := fun X => LP.monoidal X.as.unop
      symmetric := fun X => LP.symmetric X.as.unop }
  let QD : PicardStackDiagram Cᵒᵖ :=
    { diagram := Q
      monoidal := fun X => LQ.monoidal X.as.unop
      symmetric := fun X => LQ.symmetric X.as.unop }
  let hP : PD.Transition := fun {X Y} f => LP.restrictionMonoidal f
  let hQ : QD.Transition := fun {X Y} f => LQ.restrictionMonoidal f
  have hEq : PicardStackDiagram.IsEquivalence (P := PD) (Q := QD) (hP := hP) (hQ := hQ) F :=
    PicardStackDiagram.isEquivalence_of_app_isEquivalence (P := PD) (Q := QD)
      (hP := hP) (hQ := hQ) F (fun X => hF X.as.unop)
  obtain ⟨G, hFG_iso, hGF_iso⟩ := hEq
  have hGF_iso' := hGF_iso
  obtain ⟨eGF, heGF_iso, heGF_mono⟩ := hGF_iso'
  let ε : ∀ c : C, (((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≅ 𝟭 (Q.obj ⟨op c⟩) := fun c =>
    Cat.Hom.toNatIso (@asIso _ _ _ _ (eGF.app ⟨op c⟩) (heGF_iso ⟨op c⟩))
  have hε_app : ∀ (c : C) (q : Q.obj ⟨op c⟩),
      (ε c).hom.app q = (eGF.app ⟨op c⟩).toNatTrans.app q := by
    intro c q
    change (Cat.Hom.toNatIso (@asIso _ _ _ _ (eGF.app ⟨op c⟩) (heGF_iso ⟨op c⟩))).hom.app q = _
    rw [Cat.Hom.toNatIso_hom]
    rfl
  have hunit_family : ∀ c : C,
      letI := LQ.monoidal c
      letI := LP.monoidal c
      letI := LQ.symmetric c
      letI := LP.symmetric c
      letI := F.braided ⟨op c⟩
      letI := G.braided ⟨op c⟩
      ((F.toStrongTrans.app ⟨op c⟩).toFunctor).map (Functor.OplaxMonoidal.η ((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
        Functor.OplaxMonoidal.η ((F.toStrongTrans.app ⟨op c⟩).toFunctor) =
      (ε c).hom.app (𝟙_ (Q.obj ⟨op c⟩)) := by
    intro c
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := F.braided ⟨op c⟩
    letI := G.braided ⟨op c⟩
    letI : (Pseudofunctor.StrongTrans.app
        (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
      ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
    letI : (Pseudofunctor.StrongTrans.app (Pseudofunctor.StrongTrans.id Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
      inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
    have hεeq : (ε c).hom = (eGF.app ⟨op c⟩).toNatTrans := by
      apply NatTrans.ext
      funext q
      exact hε_app c q
    haveI hmono : NatTrans.IsMonoidal (ε c).hom := by
      simpa only [hεeq] using heGF_mono ⟨op c⟩
    have hunitε :
        (Functor.LaxMonoidal.ε (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
          (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.LaxMonoidal.ε (((G.toStrongTrans.app ⟨op c⟩).toFunctor)))) ≫
          (ε c).hom.app (𝟙_ (Q.obj ⟨op c⟩)) = 𝟙 _ := by
      have h := NatTrans.IsMonoidal.unit (τ := (ε c).hom)
      have h' : Functor.LaxMonoidal.ε ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)) ⋙ (((F.toStrongTrans.app ⟨op c⟩).toFunctor))) ≫
            (ε c).hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) =
          Functor.LaxMonoidal.ε (𝟭 (Q.obj ⟨op c⟩)) := h
      rw [Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.comp_ε] at h'
      exact h'
    apply (cancel_epi (Functor.LaxMonoidal.ε (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
      (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.LaxMonoidal.ε (((G.toStrongTrans.app ⟨op c⟩).toFunctor))))).mp
    have hL :
        (Functor.LaxMonoidal.ε (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
          (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.LaxMonoidal.ε (((G.toStrongTrans.app ⟨op c⟩).toFunctor)))) ≫
          ((((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.OplaxMonoidal.η (((G.toStrongTrans.app ⟨op c⟩).toFunctor))) ≫
            Functor.OplaxMonoidal.η (((F.toStrongTrans.app ⟨op c⟩).toFunctor))) = 𝟙 _ := by
      have h1 : (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.LaxMonoidal.ε (((G.toStrongTrans.app ⟨op c⟩).toFunctor))) ≫
            (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.OplaxMonoidal.η (((G.toStrongTrans.app ⟨op c⟩).toFunctor))) = 𝟙 _ := by
        rw [← Functor.map_comp,
          Functor.Monoidal.ε_η ((G.toStrongTrans.app ⟨op c⟩).toFunctor)]
        exact (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map_id _
      calc
        _ = Functor.LaxMonoidal.ε (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
            ((((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.LaxMonoidal.ε (((G.toStrongTrans.app ⟨op c⟩).toFunctor))) ≫
              (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map (Functor.OplaxMonoidal.η (((G.toStrongTrans.app ⟨op c⟩).toFunctor)))) ≫
              Functor.OplaxMonoidal.η (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) := by simp only [Category.assoc]
        _ = Functor.LaxMonoidal.ε (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              Functor.OplaxMonoidal.η (((F.toStrongTrans.app ⟨op c⟩).toFunctor)) := by
          rw [h1, Category.id_comp, Functor.Monoidal.ε_η ((F.toStrongTrans.app ⟨op c⟩).toFunctor)]
        _ = 𝟙 _ := by simp
    exact hL.trans hunitε.symm
  have hKG : ∀ (c : C) (s : O.obj.obj (op c)) (q : Q.obj ⟨op c⟩),
      (((F.toStrongTrans.app ⟨op c⟩).toFunctor)).map ((inverseScalarIso LP LQ F K G hF ε c s).hom.app q) =
        (ε c).hom.app ((LQ.scalar c s).obj q) ≫
          (LQ.scalar c s).map ((ε c).inv.app q) ≫
          (K.scalarIso c s).inv.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q) :=
    fun c s q => inverseScalarIso_map_hom_app LP LQ F K G hF ε c s q
  have hεrestr_all : ∀ {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) (q : Q.obj ⟨op c⟩),
      (ε d).hom.app ((Q.map f.op.toLoc).toFunctor.obj q) =
        (((F.toStrongTrans.app ⟨op d⟩).toFunctor)).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
          (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((((G.toStrongTrans.app ⟨op c⟩).toFunctor)).obj q) ≫
          (Q.map f.op.toLoc).toFunctor.map ((ε c).hom.app q) := by
    intro c d f s q
    have hn := modification_naturality_app (P := Q) (Q := Q) eGF
      (X := ⟨op c⟩) (Y := ⟨op d⟩) (f := f.op.toLoc) q
    simp only [PicardStackMorphism.id, PicardStackMorphism.comp] at hn
    have hid : (((Pseudofunctor.StrongTrans.id QD.diagram).naturality f.op.toLoc).hom.toNatTrans).app q =
        𝟙 ((Q.map f.op.toLoc).toFunctor.obj q) :=
      Pseudofunctor.StrongTrans.id_naturality_hom_app (F := QD.diagram) f.op.toLoc q
    have hcomp : (((G.toStrongTrans.vcomp F.toStrongTrans).naturality f.op.toLoc).hom.toNatTrans).app q =
        ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map
            ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
          (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
            (((G.toStrongTrans.app ⟨op c⟩).toFunctor).obj q) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app G.toStrongTrans F.toStrongTrans
        f.op.toLoc q
    rw [hid, hcomp] at hn
    rw [← hε_app c q, ← hε_app d ((Q.map f.op.toLoc).toFunctor.obj q)] at hn
    have hcomp_id :
        (ε d).hom.app ((Q.map f.op.toLoc).toFunctor.obj q) ≫
            𝟙 ((Q.map f.op.toLoc).toFunctor.obj q) =
          (ε d).hom.app ((Q.map f.op.toLoc).toFunctor.obj q) :=
      Category.comp_id _
    have hassoc :
        (((F.toStrongTrans.app ⟨op d⟩).toFunctor).map
              ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
            (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
              (((G.toStrongTrans.app ⟨op c⟩).toFunctor).obj q)) ≫
            (Q.map f.op.toLoc).toFunctor.map ((ε c).hom.app q) =
          ((F.toStrongTrans.app ⟨op d⟩).toFunctor).map
              ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
            (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
              (((G.toStrongTrans.app ⟨op c⟩).toFunctor).obj q) ≫
            (Q.map f.op.toLoc).toFunctor.map ((ε c).hom.app q) :=
      Category.assoc _ _ _
    exact hcomp_id.symm.trans (hn.trans hassoc)
  let KG : PicardStackScalarCompatibility LQ LP G :=
    { scalarIso := fun c s => inverseScalarIso LP LQ F K G hF ε c s
      restriction := fun {c d} f s p =>
        inverseScalarIso_restriction LP LQ F K G hF ε hKG hεrestr_all f s p
      one := fun c p => inverseScalarIso_one LP LQ F K G hF ε c p
      zero := fun c p => inverseScalarIso_zero LP LQ F K G hF ε c (hunit_family c) p
      mul := fun c s t p => inverseScalarIso_mul LP LQ F K G hF ε hKG c s t p
      scalarOnUnit := fun c s =>
        inverseScalarIso_scalarOnUnit LP LQ F K G hF ε c (hunit_family c) s }
  exact ⟨G, KG, hFG_iso, hGF_iso⟩

end Inverse

end HodgeAtoms.Stack

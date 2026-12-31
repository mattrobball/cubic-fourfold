module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom

public section

/-! # API for the slice-map construction

Unfolding equations and unit/composition comparison bridges for
`slice_of_stack_over_hom`, needed to reason across the seal. -/

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {S : Scheme.{u}}

section SliceMap

variable {Fv Hv : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Fv.obj ⟨U⟩)}
  {hFS : Fv.IsStack (Scheme.fppfTopology.over S)}
  {hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Hv.obj ⟨U⟩)}
  {hHS : Hv.IsStack (Scheme.fppfTopology.over S)}

variable (f : StackOver.Hom (StackOver.ofSlice Fv hFG hFS) (StackOver.ofSlice Hv hHG hHS))

/-- The extended slice stack's underlying pseudofunctor is the slice extension. -/
theorem StackOver.ofSlice_toSchPseudofunctor
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S)) :
    (StackOver.ofSlice F hG hs).toOver.left.toSchPseudofunctor = sliceExtension F := rfl

private theorem sliceLeftFun_apply_aux (T : Scheme.{u}) :
    sliceLeftFun f T = (f.left.app ⟨op T⟩).toFunctor := by rfl

/-- The underlying functor of `sliceLeftFun` is the given morphism's map. -/
theorem sliceLeftFun_apply (T : Scheme.{u}) :
    sliceLeftFun f T = (f.left.app ⟨op T⟩).toFunctor :=
  sliceLeftFun_apply_aux f T

/-- `sliceMapMor` is the preimage along the fibre inclusion of the conjugated map. -/
theorem map_sliceMapMor (U : Over S) {x₁ x₂ : Fv.obj ⟨op U⟩} (φ : x₁ ⟶ x₂) :
    (inclFibre (F := Hv) U.left U.hom).map (sliceMapMor f U φ) =
      eqToHom (sliceMapMkObj f U x₁) ≫
        (sliceLeftFun f U.left).map ((inclFibre (F := Fv) U.left U.hom).map φ) ≫
        eqToHom (sliceMapMkObj f U x₂).symm :=
  Functor.map_preimage _ _

private theorem sliceMapNatIso_hom_toNatTrans_app_aux {U V : Over S} (h : V ⟶ U)
    (x : Fv.obj ⟨op U⟩) :
    (sliceMapNatIso f h).hom.toNatTrans.app x = (sliceMapNatApp f h x).hom := by
  rfl

/-- The components of `sliceMapNatIso` are the `sliceMapNatApp` isomorphisms. -/
theorem sliceMapNatIso_hom_toNatTrans_app {U V : Over S} (h : V ⟶ U)
    (x : Fv.obj ⟨op U⟩) :
    (sliceMapNatIso f h).hom.toNatTrans.app x = (sliceMapNatApp f h x).hom :=
  sliceMapNatIso_hom_toNatTrans_app_aux f h x

/-- The fibre inclusion of a `sliceMapNatApp` is the `sliceMapNatFibre` isomorphism. -/
theorem map_sliceMapNatApp {U V : Over S} (h : V ⟶ U) (x : Fv.obj ⟨op U⟩) :
    (inclFibre (F := Hv) V.left V.hom).map (sliceMapNatApp f h x).hom =
      (sliceMapNatFibre f h x).hom :=
  Functor.map_preimage _ _

private theorem sliceLeftNat_hom_aux {U V : Over S} (h : V ⟶ U)
    (a : (totalProj Fv).Fiber U.left) :
    (sliceLeftNat f h a).hom =
      (f.left.naturality h.left.op.toLoc).hom.toNatTrans.app a := by
  rfl


private theorem sliceExtension_mapComp_hom_app_aux {C : Type*} [Category* C] {S' : C}
    {F : LocallyDiscrete (Over S')ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V₀ V₁ V₂ : LocallyDiscrete Cᵒᵖ}
    (p : V₀ ⟶ V₁) (q : V₁ ⟶ V₂) (a : (totalProj F).Fiber V₀.as.unop) :
    ((sliceExtension F).mapComp p q).hom.toNatTrans.app a =
      (SliceExtension.pullCompComponent p.as.unop q.as.unop a).hom := by
  simp only [sliceExtension, LocallyDiscrete.mkPseudofunctor_mapComp, Cat.Hom.isoMk_hom,
    NatTrans.toCatHom₂_toNatTrans, SliceExtension.pullComp_hom_app]
  rfl

/-- The composition comparison of the slice extension at a fibre object is the
hom component of the composition comparison of the slice pullbacks. -/
theorem sliceExtension_mapComp_hom_app {C : Type*} [Category* C] {S' : C}
    {F : LocallyDiscrete (Over S')ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V₀ V₁ V₂ : LocallyDiscrete Cᵒᵖ}
    (p : V₀ ⟶ V₁) (q : V₁ ⟶ V₂) (a : (totalProj F).Fiber V₀.as.unop) :
    ((sliceExtension F).mapComp p q).hom.toNatTrans.app a =
      (SliceExtension.pullCompComponent p.as.unop q.as.unop a).hom :=
  sliceExtension_mapComp_hom_app_aux p q a

private theorem sliceExtension_map_toFunctor_aux {C : Type*} [Category* C] {S' : C}
    {F : LocallyDiscrete (Over S')ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V₀ V₁ : LocallyDiscrete Cᵒᵖ}
    (p : V₀ ⟶ V₁) :
    Cat.Hom.toFunctor ((sliceExtension F).map p) = SliceExtension.pull p.as.unop := by
  rfl

/-- The underlying functor of the slice extension's map on a 1-morphism
is the slice pullback. -/
theorem sliceExtension_map_toFunctor {C : Type*} [Category* C] {S' : C}
    {F : LocallyDiscrete (Over S')ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {V₀ V₁ : LocallyDiscrete Cᵒᵖ}
    (p : V₀ ⟶ V₁) :
    Cat.Hom.toFunctor ((sliceExtension F).map p) = SliceExtension.pull p.as.unop :=
  sliceExtension_map_toFunctor_aux p

set_option backward.isDefEq.respectTransparency false

private theorem sliceLeftNat_id_coherence_aux {U : Over S}
    (a : (totalProj Fv).Fiber U.left) :
    (sliceLeftNat f (𝟙 U) a).hom ≫
        (SliceExtension.pullIdApp (F := Hv)
          ((sliceLeftFun f U.left).obj a)).hom =
      (sliceLeftFun f U.left).map
        (SliceExtension.pullIdApp (F := Fv) a).hom := by
  have h := CategoryTheory.Pseudofunctor.StrongTrans.naturality_id_hom_app
    f.left (⟨op U.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) a
  simp only [StackOver.ofSlice_toSchPseudofunctor] at h
  erw [sliceExtension_mapId_hom_app (F := Fv)
    (⟨op U.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ) a] at h
  have h' := (sliceLeftNat_hom_aux f (𝟙 U) a).trans h
  change (sliceLeftNat f (𝟙 U) a).hom ≫
        (((sliceExtension Hv).mapId (⟨op U.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).hom.toNatTrans.app
          (((f.left.app (⟨op U.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).toFunctor).obj a)) =
      ((f.left.app (⟨op U.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).toFunctor).map
        (SliceExtension.pullIdApp (F := Fv) a).hom
  rw [h']
  have hcancel := CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app
    ((sliceExtension Hv).mapId (⟨op U.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ))
    (((f.left.app (⟨op U.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).toFunctor).obj a)
  simp only [Category.assoc]
  rw [hcancel]
  erw [Category.comp_id]

/-- The unit coherence of the slice-level naturality isomorphism: it is compatible
with the pullback unit isomorphisms on both sides. -/
theorem sliceLeftNat_id_coherence {U : Over S}
    (a : (totalProj Fv).Fiber U.left) :
    (sliceLeftNat f (𝟙 U) a).hom ≫
        (SliceExtension.pullIdApp (F := Hv)
          ((sliceLeftFun f U.left).obj a)).hom =
      (sliceLeftFun f U.left).map
        (SliceExtension.pullIdApp (F := Fv) a).hom :=
  sliceLeftNat_id_coherence_aux f a

private theorem sliceLeftNat_comp_coherence_aux {V₀ V₁ V₂ : Over S}
    (h₁ : V₁ ⟶ V₀) (h₂ : V₂ ⟶ V₁) (a : (totalProj Fv).Fiber V₀.left) :
    (sliceLeftNat f (h₂ ≫ h₁) a).hom ≫
        (SliceExtension.pullCompComponent (F := Hv) h₁.left h₂.left
          ((sliceLeftFun f V₀.left).obj a)).hom =
      (sliceLeftFun f V₂.left).map
          (SliceExtension.pullCompComponent (F := Fv) h₁.left h₂.left a).hom ≫
        (sliceLeftNat f h₂ ((SliceExtension.pull (F := Fv) h₁.left).obj a)).hom ≫
        (SliceExtension.pull (F := Hv) h₂.left).map
          (sliceLeftNat f h₁ a).hom := by
  have h := CategoryTheory.Pseudofunctor.StrongTrans.naturality_comp_hom_app
    f.left (h₁.left.op.toLoc) (h₂.left.op.toLoc) a
  erw [sliceExtension_mapComp_hom_app (F := Fv)
    (h₁.left.op.toLoc) (h₂.left.op.toLoc) a] at h
  simp only [StackOver.ofSlice_toSchPseudofunctor] at h
  erw [← sliceExtension_mapComp_hom_app (F := Hv)
    (h₁.left.op.toLoc) (h₂.left.op.toLoc) ((sliceLeftFun f V₀.left).obj a)]
  change (f.left.naturality
        ((h₁.left.op.toLoc) ≫ (h₂.left.op.toLoc))).hom.toNatTrans.app a ≫
        (((sliceExtension Hv).mapComp (h₁.left.op.toLoc) (h₂.left.op.toLoc)).hom.toNatTrans.app
          (((f.left.app (⟨op V₀.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).toFunctor).obj a)) =
      (((f.left.app (⟨op V₂.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).toFunctor).map
          (SliceExtension.pullCompComponent (F := Fv)
            (h₁.left.op.toLoc).as.unop (h₂.left.op.toLoc).as.unop a).hom) ≫
        (f.left.naturality (h₂.left.op.toLoc)).hom.toNatTrans.app
          ((((sliceExtension Fv).map (h₁.left.op.toLoc)).toFunctor).obj a) ≫
        (((sliceExtension Hv).map (h₂.left.op.toLoc)).toFunctor).map
          ((f.left.naturality (h₁.left.op.toLoc)).hom.toNatTrans.app a)
  rw [h]
  have hcancel := CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app
    ((sliceExtension Hv).mapComp (h₁.left.op.toLoc) (h₂.left.op.toLoc))
    (((f.left.app (⟨op V₀.left⟩ : LocallyDiscrete (Scheme.{u})ᵒᵖ)).toFunctor).obj a)
  simp only [Category.assoc]
  rw [hcancel]
  erw [Category.comp_id]

/-- The composition coherence of the slice-level naturality isomorphism: it is
compatible with the pullback composition comparisons on both sides. -/
theorem sliceLeftNat_comp_coherence {V₀ V₁ V₂ : Over S}
    (h₁ : V₁ ⟶ V₀) (h₂ : V₂ ⟶ V₁) (a : (totalProj Fv).Fiber V₀.left) :
    (sliceLeftNat f (h₂ ≫ h₁) a).hom ≫
        (SliceExtension.pullCompComponent (F := Hv) h₁.left h₂.left
          ((sliceLeftFun f V₀.left).obj a)).hom =
      (sliceLeftFun f V₂.left).map
          (SliceExtension.pullCompComponent (F := Fv) h₁.left h₂.left a).hom ≫
        (sliceLeftNat f h₂ ((SliceExtension.pull (F := Fv) h₁.left).obj a)).hom ≫
        (SliceExtension.pull (F := Hv) h₂.left).map
          (sliceLeftNat f h₁ a).hom :=
  sliceLeftNat_comp_coherence_aux f h₁ h₂ a

end SliceMap

end HodgeAtoms.Stack

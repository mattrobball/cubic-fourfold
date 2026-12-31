module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core

public noncomputable section

open CategoryTheory Limits Opposite Bicategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe u

section SliceExtensionMapIso

variable {C : Type*} [Category C] {S : C}
variable {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}

/-- Invertible modification between `sliceExtensionMap α` and `sliceExtensionMap β` induced by
an invertible modification `e : α ≅ β`. -/
def sliceExtensionMapIso {α β : F ⟶ H} (e : α ≅ β) :
    sliceExtensionMap α ≅ sliceExtensionMap β := by
  have hbase_hom : ∀ (x : F.CoGrothendieck),
      (totalProj H).map ((coGrothendieckMapIso e).app x).hom = 𝟙 x.base.left := fun x => by
    change (totalProj H).map ((coGrothendieckMapIso e).hom.app x) = _
    rw [coGrothendieckMapIso_hom_app]
    exact (Over.forget S).map_id x.base
  have hbase_inv : ∀ (x : F.CoGrothendieck),
      (totalProj H).map ((coGrothendieckMapIso e).app x).inv = 𝟙 x.base.left := fun x => by
    have hcomp : (totalProj H).map ((coGrothendieckMapIso e).app x).hom ≫
        (totalProj H).map ((coGrothendieckMapIso e).app x).inv = 𝟙 x.base.left := by
      rw [← (totalProj H).map_comp, ((coGrothendieckMapIso e).app x).hom_inv_id,
        (totalProj H).map_id]
      rfl
    rw [hbase_hom x] at hcomp
    change 𝟙 x.base.left ≫ (totalProj H).map ((coGrothendieckMapIso e).app x).inv = 𝟙 x.base.left at hcomp
    rw [Category.id_comp] at hcomp
    exact hcomp
  let fibIso (T : C) (a : (totalProj F).Fiber T) :
      (sliceMapFib α T).obj a ≅ (sliceMapFib β T).obj a :=
    { hom := ⟨((coGrothendieckMapIso e).app a.1).hom, by
        refine IsHomLift.of_fac (p := totalProj H) (𝟙 T) _ a.2 a.2 ?_
        rw [hbase_hom a.1]
        simp⟩
      inv := ⟨((coGrothendieckMapIso e).app a.1).inv, by
        refine IsHomLift.of_fac (p := totalProj H) (𝟙 T) _ a.2 a.2 ?_
        rw [hbase_inv a.1]
        simp⟩
      hom_inv_id := SliceExtension.hom_ext (by
        rw [SliceExtension.comp_val]
        exact ((coGrothendieckMapIso e).app a.1).hom_inv_id)
      inv_hom_id := SliceExtension.hom_ext (by
        rw [SliceExtension.comp_val]
        exact ((coGrothendieckMapIso e).app a.1).inv_hom_id) }
  have hfibNat (T : C) {a b : (totalProj F).Fiber T} (φ : a ⟶ b) :
      (sliceMapFib α T).map φ ≫ (fibIso T b).hom =
        (fibIso T a).hom ≫ (sliceMapFib β T).map φ := by
    apply SliceExtension.hom_ext
    rw [SliceExtension.comp_val, SliceExtension.comp_val]
    exact (coGrothendieckMapIso e).hom.naturality φ.1
  refine Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents (fibIso T.as.unop)
      (fun φ => hfibNat T.as.unop φ)))
    (fun {T₁ T₂} h => ?_)
  apply Cat.Hom₂.ext
  ext a
  let bObj := (sliceMapFib β T₁.as.unop).obj a
  apply SliceExtension.ext_of_cart h.as.unop
    (let fB : Over.mk (h.as.unop ≫ SliceExtension.g bObj) ⟶ Over.mk (SliceExtension.g bObj) :=
       Over.homMk h.as.unop rfl
     let xB : H.obj ⟨op (Over.mk (SliceExtension.g bObj))⟩ :=
       (SliceExtension.base_eq bObj).symm ▸ bObj.1.fiber
     let d := Pseudofunctor.CoGrothendieck.domainCartesianLift xB fB
     (Eq.mp (congrArg (fun u => d ⟶ Subtype.val u) (SliceExtension.mk_eta bObj))
       (Pseudofunctor.CoGrothendieck.cartesianLift xB fB) : d ⟶ Subtype.val bObj))
  change ((fibIso T₂.as.unop ((SliceExtension.pull h.as.unop).obj a)).hom ≫
      sliceMapPsi β h.as.unop a).1 ≫ _ =
    (sliceMapPsi α h.as.unop a ≫
      (SliceExtension.pull h.as.unop).map (fibIso T₁.as.unop a).hom).1 ≫ _
  rw [SliceExtension.comp_val, SliceExtension.comp_val, Category.assoc, Category.assoc]
  rw [SliceExtension.pullMap_fac, sliceMapPsi_fac, ← Category.assoc, sliceMapPsi_fac]
  exact ((coGrothendieckMapIso e).hom.naturality _).symm

/-- On an object `(inclFibre T g).obj q`, the component of `sliceExtensionMapIso e` agrees with
`(inclFibre T g).map (e.hom.app q)` conjugated by `sliceMap_inclFibre_eq`. -/
theorem sliceExtensionMapIso_hom_app_inclFibre {α β : F ⟶ H} (e : α ≅ β)
    (T : C) (g : T ⟶ S) (q : F.obj ⟨op (Over.mk g)⟩) :
    ((sliceExtensionMapIso e).hom.as.app ⟨op T⟩).toNatTrans.app ((inclFibre T g).obj q) =
      eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq α T g) q) ≫
        (inclFibre T g).map ((e.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app q) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq β T g) q).symm := by
  apply SliceExtension.hom_ext
  have heq : ∀ {x y : (totalProj H).Fiber T} (h : x = y),
      (eqToHom h).1 = eqToHom (congrArg Subtype.val h) := by
    rintro x _ rfl; rfl
  rw [SliceExtension.comp_val, SliceExtension.comp_val, heq, heq]
  have h1 : congrArg Subtype.val (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq α T g) q) =
      rfl := rfl
  have h2 : congrArg Subtype.val (CategoryTheory.Functor.congr_obj (sliceMap_inclFibre_eq β T g) q).symm =
      rfl := rfl
  rw [h1, h2, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (coGrothendieckMapIso e).hom.app ((inclFibre T g).obj q).1 = _
  rw [coGrothendieckMapIso_hom_app]
  rfl

/-- `sliceExtensionMap α` preserves the underlying structure morphism `SliceExtension.g`. -/
theorem sliceExtensionMap_app_g (α : F ⟶ H) (T : C) (x : (totalProj F).Fiber T) :
    SliceExtension.g (((sliceExtensionMap α).app ⟨op T⟩).toFunctor.obj x) = SliceExtension.g x :=
  sliceMap_app_g α T x

end SliceExtensionMapIso

end HodgeAtoms.Stack

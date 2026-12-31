module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.section_transport

/-!
# Sections of quotient torsors transported to the iterated slice

A transformation from the quotient stack of `C`, restricted to `C/U`, to the quotient stack of the
restricted sheaves carries sections when the sections of a torsor correspond to those of its image
over the iterated slice. It then carries the scalar endofunctors of a map of modules to those of
its restriction.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)

/-- The correspondence between the sections of a quotient torsor and those of its image under a
transformation from the restricted quotient stack to the quotient stack of an arrow `Y`, along a map
from the restricted arrow to `Y` which is surjective on the sections of the first sheaf. -/
@[blueprint "slice_sections"]
structure SliceSections (d : Arrow (Sheaf J AddCommGrpCat.{w}))
    {Y : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})}
    (i : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ⟶ Y)
    (T : Pseudofunctor.StrongTrans
      ((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J d.left d.right d.hom))
      (abelianQuotientStack (J.over U) Y.left Y.right Y.hom)) where
  left_surjective (V : Over U) (W : Over V) : Function.Surjective
    ((((J.over U).overPullback AddCommGrpCat.{w} V).map i.left).hom.app (op W))
  /-- The section of the image attached to a section over the iterated slice. -/
  sec (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V) :
    x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W)) →
      ((show sliceQuotientObjects J d.left d.right d.hom V.left ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V from
        (T.app ⟨op V⟩).toFunctor).obj x).torsor.sheaf.obj.obj (op W)
  sec_bijective (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left)
    (W : Over V) : Function.Bijective (sec V x W)
  sec_res (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left) {W W' : Over V}
    (g : W' ⟶ W) (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    ((show sliceQuotientObjects J d.left d.right d.hom V.left ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V from
        (T.app ⟨op V⟩).toFunctor).obj x).torsor.sheaf.obj.map g.op (sec V x W p) =
      sec V x W' (x.torsor.sheaf.obj.map (V.iteratedSliceForward.map g).op p)
  sec_smul (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
    (a : ((d.left.over U).over V).obj.obj (op W))
    (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    sec V x W (abelianSheafToGrpSheafObjEquiv (d.left.over V.left)
        (op (V.iteratedSliceForward.obj W)) (Multiplicative.ofAdd a) • p) =
      abelianSheafToGrpSheafObjEquiv (Y.left.over V) (op W) (Multiplicative.ofAdd
        ((((J.over U).overPullback AddCommGrpCat.{w} V).map i.left).hom.app (op W) a)) •
        sec V x W p
  sec_toB (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    ((show sliceQuotientObjects J d.left d.right d.hom V.left ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V from
        (T.app ⟨op V⟩).toFunctor).obj x).toB W (sec V x W p) =
      (((J.over U).overPullback AddCommGrpCat.{w} V).map i.right).hom.app (op W)
        (x.toB (V.iteratedSliceForward.obj W) p)
  sec_map (V : Over U) {x y : sliceQuotientObjects J d.left d.right d.hom V.left} (f : x ⟶ y)
    (W : Over V) (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))) :
    ((show sliceQuotientObjects J d.left d.right d.hom V.left ⥤
        sliceQuotientObjects (J.over U) Y.left Y.right Y.hom V from
        (T.app ⟨op V⟩).toFunctor).map f).toIso.hom.hom.hom.app (op W) (sec V x W p) =
      sec V y W (f.toIso.hom.hom.hom.app (op (V.iteratedSliceForward.obj W)) p)
  sec_naturality {V V' : Over U} (g : V' ⟶ V)
    (x : sliceQuotientObjects J d.left d.right d.hom V.left) (W : Over V')
    (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj ((Over.map g).obj W)))) :
    ((T.naturality g.op.toLoc).inv.toNatTrans.app x).toIso.hom.hom.hom.app (op W)
        (sec V x ((Over.map g).obj W) p) =
      sec V' ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) W p

variable {J U}

section Scalar

variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {d : Arrow (SheafOfModules.{w} O)}
  {T : Pseudofunctor.StrongTrans
      ((Over.forget U).op.toPseudofunctor.comp (abelianQuotientStack J
        ((SheafOfModules.toSheaf O).obj d.left) ((SheafOfModules.toSheaf O).obj d.right)
        ((SheafOfModules.toSheaf O).map d.hom)))
      (abelianQuotientStack (J.over U) (((SheafOfModules.toSheaf O).obj d.left).over U)
        (((SheafOfModules.toSheaf O).obj d.right).over U)
        ((J.overPullback AddCommGrpCat.{w} U).map ((SheafOfModules.toSheaf O).map d.hom)))}

/-- Multiplication by a section over an object of `C/U` on the restriction of a module to the
iterated slice, as a map of the restricted abelian sheaf. -/
@[blueprint "slice_slice_smul"]
noncomputable abbrev sliceSliceSMul (M : SheafOfModules.{w} O) (V : Over U)
    (s : O.obj.obj (op V.left)) :
    (((SheafOfModules.toSheaf O).obj M).over U).over V ⟶
      (((SheafOfModules.toSheaf O).obj M).over U).over V :=
  _root_.SheafOfModules.sliceSMul (O := O.over U) ((SheafOfModules.overFunctor O U).obj M) V s

/-- Multiplication by a section commutes with the restriction of a map of modules to the iterated
slice. -/
theorem sliceSliceSMul_comm {M N : SheafOfModules.{w} O} (δ : M ⟶ N) (V : Over U)
    (s : O.obj.obj (op V.left)) :
    ((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map ((SheafOfModules.toSheaf O).map δ)) ≫
          sliceSliceSMul N V s =
      sliceSliceSMul M V s ≫ ((J.over U).overPullback AddCommGrpCat.{w} V).map
        ((J.overPullback AddCommGrpCat.{w} U).map ((SheafOfModules.toSheaf O).map δ)) :=
  sliceSMul_comm (J := J.over U) (O := O.over U) ((SheafOfModules.overFunctor O U).map δ) V s

/-- The scalar endofunctor of the restriction to `C/U` of a map of modules, on the quotient torsors
of the restricted abelian sheaves. -/
@[blueprint "slice_module_scalar"]
noncomputable abbrev sliceModuleScalar {M N : SheafOfModules.{w} O} (δ : M ⟶ N) (V : Over U)
    (s : O.obj.obj (op V.left)) :
    sliceQuotientObjects (J.over U) (((SheafOfModules.toSheaf O).obj M).over U)
        (((SheafOfModules.toSheaf O).obj N).over U)
        ((J.overPullback AddCommGrpCat.{w} U).map ((SheafOfModules.toSheaf O).map δ)) V ⥤
      sliceQuotientObjects (J.over U) (((SheafOfModules.toSheaf O).obj M).over U)
        (((SheafOfModules.toSheaf O).obj N).over U)
        ((J.overPullback AddCommGrpCat.{w} U).map ((SheafOfModules.toSheaf O).map δ)) V :=
  moduleScalar (J := J.over U) (O := O.over U) ((SheafOfModules.overFunctor O U).map δ) V s

/-- The class of a section in its scalar pushforward, over the slice. -/
@[blueprint "slice_module_scalar_gen"]
noncomputable abbrev sliceModuleScalarGen {M N : SheafOfModules.{w} O} (δ : M ⟶ N) (V : Over U)
    (s : O.obj.obj (op V.left))
    (x : sliceQuotientObjects (J.over U) (((SheafOfModules.toSheaf O).obj M).over U)
        (((SheafOfModules.toSheaf O).obj N).over U)
        ((J.overPullback AddCommGrpCat.{w} U).map ((SheafOfModules.toSheaf O).map δ)) V)
    (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((sliceModuleScalar δ V s).obj x).torsor.sheaf.obj.obj (op W) :=
  moduleScalarGen (J := J.over U) (O := O.over U)
    ((SheafOfModules.overFunctor O U).map δ) V s x W p

/-- A transformation carrying sections carries the scalar endofunctor of a map of modules to the
scalar endofunctor of its restriction to `C/U`, compatibly with the classes of sections. -/
@[blueprint "slice_sections_scalar"]
theorem SliceSections.exists_moduleScalar_iso
    (S : SliceSections J U ((SheafOfModules.toSheaf O).mapArrow.obj d)
      (𝟙 ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj
        ((SheafOfModules.toSheaf O).mapArrow.obj d))) T) (V : Over U)
    (s : O.obj.obj (op V.left)) :
    ∃ ρ : moduleScalar d.hom V.left s ⋙ (T.app ⟨op V⟩).toFunctor ≅
        (T.app ⟨op V⟩).toFunctor ⋙ sliceModuleScalar d.hom V s,
      ∀ (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) V.left)
        (W : Over V) (p : x.torsor.sheaf.obj.obj (op (V.iteratedSliceForward.obj W))),
        (ρ.inv.app x).toIso.hom.hom.hom.app (op W)
          (sliceModuleScalarGen d.hom V s ((T.app ⟨op V⟩).toFunctor.obj x) W (S.sec V x W p)) =
          S.sec V ((moduleScalar d.hom V.left s).obj x) W
            (moduleScalarGen d.hom V.left s x (V.iteratedSliceForward.obj W) p) := by
  have h := QuotientObject.exists_pushforward_iso_of_transport (J₁ := J.over V.left)
    (J₂ := (J.over U).over V) (A := ((SheafOfModules.toSheaf O).obj d.left).over V.left)
    (B := ((SheafOfModules.toSheaf O).obj d.right).over V.left)
    (A' := (((SheafOfModules.toSheaf O).obj d.left).over U).over V)
    (B' := (((SheafOfModules.toSheaf O).obj d.right).over U).over V)
    V.iteratedSliceForward
    (d := (J.overPullback AddCommGrpCat.{w} V.left).map ((SheafOfModules.toSheaf O).map d.hom))
    (d' := ((J.over U).overPullback AddCommGrpCat.{w} V).map
      ((J.overPullback AddCommGrpCat.{w} U).map ((SheafOfModules.toSheaf O).map d.hom)))
    (fun _ a => a) (fun _ b => b) (fun _ => Function.surjective_id)
    (_root_.SheafOfModules.sliceSMul d.left V.left s)
    (_root_.SheafOfModules.sliceSMul d.right V.left s) (sliceSMul_comm d.hom V.left s)
    (sliceSliceSMul d.left V s) (sliceSliceSMul d.right V s) (sliceSliceSMul_comm d.hom V s)
    (fun _ _ => rfl) (fun _ _ => rfl) (T.app ⟨op V⟩).toFunctor
  exact h (S.sec V) (S.sec_bijective V) (S.sec_res V) (S.sec_smul V) (S.sec_toB V) (S.sec_map V)

end Scalar

end HodgeAtoms.Stack

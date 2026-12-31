module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_scalar
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.local_ext

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice_zero

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Sl(" O ", " U ", " d ")" => (SheafOfModules.overFunctor (ringCatSheaf O) U).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  (U : C)
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  (d : Arrow (SheafOfModules.{w} (ringCatSheaf O)))
  (L : StructureSheafLinearPicardStack J O Quot(J, O, d))
  (R : StructureSheafLinearPicardStack (J.over U) (O.over U)
    Quot(J.over U, O.over U, Sl(O, U, d)))
  (l : QuotientScalarWitness O d.hom L)
  (r : QuotientScalarWitness (O.over U) (Sl(O, U, d)).hom R)
  (g : ((PicardStackDiagram.ofArrow J Arr(O, d)).reindex (Over.forget U).op).Hom
    (PicardStackDiagram.ofArrow (J.over U) Arr(O.over U, Sl(O, U, d)))
    (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J _))
    (quotientPicardRestriction (J.over U) _))
  (D : SliceTransportData (d := d)
    (Y := Arr(O.over U, Sl(O, U, d)))
    (fun V s => moduleScalar (J := J.over U) (O := (ringCatSheaf O).over U) (Sl(O, U, d)).hom V s)
    (fun V s x W p => moduleScalarGen (J := J.over U) (O := (ringCatSheaf O).over U)
      (Sl(O, U, d)).hom V s x W p) g)

local notation "G(" V ")" => (g.toStrongTrans.app ⟨op V⟩).toFunctor
local notation "Sec(" f ", " W ")" => (f).toIso.hom.hom.hom.app (op W)

local notation "Src(" V ")" =>
  sliceQuotientObjects J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom (Over.left V)
local notation "Tgt(" V ")" =>
  sliceQuotientObjects (J.over U) (Arr(O.over U, Sl(O, U, d))).left
    (Arr(O.over U, Sl(O, U, d))).right (Arr(O.over U, Sl(O, U, d))).hom V
local notation "sc(" V ", " s ")" => (sliceTransport_scalarIso O U d L R l r g D V s).choose
variable (hl : QuotientScalarLaws O d.hom L l)
  (hr : QuotientScalarLaws (O.over U) (Sl(O, U, d)).hom R r)

include hl hr in
/-- The scalar comparison on the slice respects the action on the monoidal unit. -/
theorem sliceTransport_scalarUnit :
    ∀ (V : Over U) (s : O.obj.obj (op V.left))
        (monG : @Functor.Monoidal _ _ (L.monoidal V.left) _ _ (R.monoidal V)
          G(V)),
      HEq monG (g.braided ⟨op V⟩).toMonoidal →
      (sc(V, s)).hom.app (@MonoidalCategoryStruct.tensorUnit _ _
          (L.monoidal V.left).toMonoidalCategoryStruct) ≫
          (R.scalar V s).map (@Functor.OplaxMonoidal.η _ _ (L.monoidal V.left) _ _ (R.monoidal V)
            G(V) monG.toOplaxMonoidal) ≫
          @Functor.OplaxMonoidal.η _ _ (R.monoidal V) _ _ (R.monoidal V)
            (R.scalar V s) (R.scalarMonoidal V s).toOplaxMonoidal =
        G(V).map
            (@Functor.OplaxMonoidal.η _ _ (L.monoidal V.left) _ _ (L.monoidal V.left)
              (L.scalar V.left s) (L.scalarMonoidal V.left s).toOplaxMonoidal) ≫
          @Functor.OplaxMonoidal.η _ _ (L.monoidal V.left) _ _ (R.monoidal V)
            G(V) monG.toOplaxMonoidal := by
  intro V s monG hm
  let x : Src(V) :=
    @MonoidalCategoryStruct.tensorUnit _ _ (L.monoidal V.left).toMonoidalCategoryStruct
  let uR : Tgt(V) :=
    @MonoidalCategoryStruct.tensorUnit _ _ (R.monoidal V).toMonoidalCategoryStruct
  let z : (L.scalar V.left 0).obj x ⟶ x := (L.scalarZero V.left).hom.app x
  let A : (L.scalar V.left (s * 0)).obj x ⟶
      (L.scalar V.left s).obj ((L.scalar V.left 0).obj x) :=
    (L.scalarMul V.left s 0).hom.app x
  let B : (L.scalar V.left s).obj ((L.scalar V.left 0).obj x) ⟶
      (L.scalar V.left s).obj x :=
    (L.scalar V.left s).map z
  let f : (L.scalar V.left (s * 0)).obj x ⟶ (L.scalar V.left s).obj x := A ≫ B
  let ηG : G(V).obj x ⟶ uR :=
    @Functor.OplaxMonoidal.η _ _ (L.monoidal V.left) _ _ (R.monoidal V)
      G(V) monG.toOplaxMonoidal
  let ηLS : (L.scalar V.left s).obj x ⟶ x :=
    @Functor.OplaxMonoidal.η _ _ (L.monoidal V.left) _ _ (L.monoidal V.left)
      (L.scalar V.left s) (L.scalarMonoidal V.left s).toOplaxMonoidal
  let ηRS : (R.scalar V s).obj uR ⟶ uR :=
    @Functor.OplaxMonoidal.η _ _ (R.monoidal V) _ _ (R.monoidal V)
      (R.scalar V s) (R.scalarMonoidal V s).toOplaxMonoidal
  let C := (sc(V, s)).hom.app x
  let C0 := (sc(V, s)).hom.app ((L.scalar V.left 0).obj x)
  let Cz := (sc(V, 0)).hom.app x
  let Cs0 := (sc(V, s * 0)).hom.app x
  let Rz : (R.scalar V 0).obj (G(V).obj x) ⟶ uR := (R.scalarZero V).hom.app (G(V).obj x)
  let Rmul0 : (R.scalar V (s * 0 : O.obj.obj (op V.left))).obj (G(V).obj x) ⟶
      (R.scalar V s).obj ((R.scalar V 0).obj (G(V).obj x)) :=
    (R.scalarMul V s 0).hom.app (G(V).obj x)
  let hL0 : (L.scalar V.left (s * 0)).obj x ⟶ (L.scalar V.left 0).obj x :=
    eqToHom (congrArg (fun q => (L.scalar V.left q).obj x) (MulZeroClass.mul_zero s))
  let hR0 : (R.scalar V (s * 0 : O.obj.obj (op V.left))).obj (G(V).obj x) ⟶ (R.scalar V 0).obj (G(V).obj x) :=
    eqToHom (congrArg (fun q => (R.scalar V q).obj (G(V).obj x)) (MulZeroClass.mul_zero s))
  have hsc_transport : ∀ {a b : O.obj.obj (op V.left)} (h : a = b),
      (sc(V, a)).hom.app x ≫
          eqToHom (congrArg (fun q => (R.scalar V q).obj (G(V).obj x)) h) =
        G(V).map (eqToHom (congrArg (fun q => (L.scalar V.left q).obj x) h)) ≫
          (sc(V, b)).hom.app x := by
    intro a b h
    cases h
    simp
  have hGz : G(V).map z ≫ ηG = Cz ≫ Rz := by
    exact (sliceTransport_scalarZero O U d L R l r g D hl hr V x monG hm).symm
  have hnat : G(V).map B ≫ C = C0 ≫ (R.scalar V s).map (G(V).map z) := by
    simpa only [B, C, C0, Functor.comp_map] using (sc(V, s)).hom.naturality z
  have hmul : Cs0 ≫ Rmul0 = G(V).map A ≫ C0 ≫ (R.scalar V s).map Cz := by
    simpa only [Cs0, Rmul0, A, C0, Cz] using
      sliceTransport_scalarMul O U d L R l r g D hl hr V s 0 x
  have hRmul : Rmul0 ≫ (R.scalar V s).map ((R.scalarZero V).hom.app (G(V).obj x)) ≫ ηRS =
      hR0 ≫ Rz := by
    simpa only [Rmul0, Rz, hR0, ηRS] using R.mul_zero V s (G(V).obj x)
  have hLmul : A ≫ B ≫ ηLS = hL0 ≫ z := by
    simpa only [A, B, z, hL0, ηLS] using L.mul_zero V.left s x
  have hgrp : IsGroupoid (Tgt(V)) := R.groupoid V
  haveI : Epi (G(V).map f) := inferInstance
  change C ≫ (R.scalar V s).map ηG ≫ ηRS = G(V).map ηLS ≫ ηG
  rw [← cancel_epi (G(V).map f)]
  change G(V).map f ≫ C ≫ (R.scalar V s).map ηG ≫ ηRS =
    G(V).map f ≫ G(V).map ηLS ≫ ηG
  have hLeft : G(V).map f ≫ C ≫ (R.scalar V s).map ηG ≫ ηRS = Cs0 ≫ hR0 ≫ Rz := by
    rw [show f = A ≫ B from rfl, Functor.map_comp, Category.assoc]
    rw [← Category.assoc (G(V).map B) C ((R.scalar V s).map ηG ≫ ηRS), hnat]
    rw [Category.assoc]
    rw [← Category.assoc ((R.scalar V s).map (G(V).map z)) ((R.scalar V s).map ηG) ηRS]
    rw [← Functor.map_comp, hGz, Functor.map_comp, Category.assoc]
    rw [← Category.assoc (G(V).map A) C0
      ((R.scalar V s).map Cz ≫ ((R.scalar V s).map Rz ≫ ηRS))]
    rw [← Category.assoc (G(V).map A ≫ C0) ((R.scalar V s).map Cz)
      ((R.scalar V s).map Rz ≫ ηRS)]
    rw [Category.assoc (G(V).map A) C0 ((R.scalar V s).map Cz)]
    rw [← hmul]
    rw [Category.assoc]
    rw [hRmul]
  have hRight : G(V).map f ≫ G(V).map ηLS ≫ ηG = Cs0 ≫ hR0 ≫ Rz := by
    rw [show f = A ≫ B from rfl]
    rw [← Category.assoc (G(V).map (A ≫ B)) (G(V).map ηLS) ηG]
    rw [← Functor.map_comp]
    rw [Category.assoc A B ηLS]
    rw [hLmul]
    rw [Functor.map_comp, Category.assoc]
    rw [hGz]
    rw [← Category.assoc (G(V).map hL0) Cz Rz]
    rw [← hsc_transport (MulZeroClass.mul_zero s)]
    rw [Category.assoc]
  exact hLeft.trans hRight.symm

end HodgeAtoms.Stack

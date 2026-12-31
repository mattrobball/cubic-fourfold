module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.coherent_slice_comparison_fibre_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data_public.IsCoherentSliceComparison
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_hom_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_inv_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "cartesianLift[" P ", " h ", " a "]" =>
  (let f : Over.mk (h ≫ SliceExtension.g a) ⟶ Over.mk (SliceExtension.g a) := Over.homMk h rfl
   let x : (P).obj ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
   let d := Pseudofunctor.CoGrothendieck.domainCartesianLift x f
   (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a))
     (Pseudofunctor.CoGrothendieck.cartesianLift x f) : d ⟶ Subtype.val a))

set_option backward.isDefEq.respectTransparency false in
private lemma ι_map_naturality_inv_comp_map_cartesianLift
    {S : Scheme.{u}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (q : F ⟶ G) {Y : Over S} {X : Scheme.{u}} (w : X ⟶ S)
    (f₀ : Y ⟶ Over.mk w) (x : F.obj ⟨op (Over.mk w)⟩) :
    (Pseudofunctor.CoGrothendieck.ι G Y).map
        ((q.naturality f₀.op.toLoc).inv.toNatTrans.app x) ≫
      (Pseudofunctor.CoGrothendieck.map q).map
        (Pseudofunctor.CoGrothendieck.cartesianLift x f₀) =
      Pseudofunctor.CoGrothendieck.cartesianLift
        ((q.app ⟨op (Over.mk w)⟩).toFunctor.obj x) f₀ := by
  have hιcart : (Pseudofunctor.CoGrothendieck.ι G Y).map
        ((q.naturality f₀.op.toLoc).hom.toNatTrans.app x) ≫
      Pseudofunctor.CoGrothendieck.cartesianLift
        ((q.app ⟨op (Over.mk w)⟩).toFunctor.obj x) f₀ =
      (Pseudofunctor.CoGrothendieck.map q).map
        (Pseudofunctor.CoGrothendieck.cartesianLift x f₀) := by
    have hι := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_fiber_comp_cartesianLift
      ((Pseudofunctor.CoGrothendieck.map q).map
        (Pseudofunctor.CoGrothendieck.cartesianLift x f₀))
    rw [Pseudofunctor.CoGrothendieck.map_map_cartesianLift_fiber] at hι
    exact hι
  calc (Pseudofunctor.CoGrothendieck.ι G Y).map
          ((q.naturality f₀.op.toLoc).inv.toNatTrans.app x) ≫
        (Pseudofunctor.CoGrothendieck.map q).map
          (Pseudofunctor.CoGrothendieck.cartesianLift x f₀)
      = (Pseudofunctor.CoGrothendieck.ι G Y).map
            ((q.naturality f₀.op.toLoc).inv.toNatTrans.app x) ≫
          ((Pseudofunctor.CoGrothendieck.ι G Y).map
              ((q.naturality f₀.op.toLoc).hom.toNatTrans.app x) ≫
            Pseudofunctor.CoGrothendieck.cartesianLift
              ((q.app ⟨op (Over.mk w)⟩).toFunctor.obj x) f₀) :=
        congrArg _ hιcart.symm
    _ = ((Pseudofunctor.CoGrothendieck.ι G Y).map
            ((q.naturality f₀.op.toLoc).inv.toNatTrans.app x) ≫
          (Pseudofunctor.CoGrothendieck.ι G Y).map
            ((q.naturality f₀.op.toLoc).hom.toNatTrans.app x)) ≫
          Pseudofunctor.CoGrothendieck.cartesianLift
            ((q.app ⟨op (Over.mk w)⟩).toFunctor.obj x) f₀ :=
        (Category.assoc _ _ _).symm
    _ = Pseudofunctor.CoGrothendieck.cartesianLift
          ((q.app ⟨op (Over.mk w)⟩).toFunctor.obj x) f₀ := by
        rw [← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app,
          CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private lemma coherentSliceComparison_coherence
    {S : Scheme.{u}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (qSlice : F ⟶ G)
    (qLeft : sliceExtension F ⟶ sliceExtension G)
    (totalComparison :
      Pseudofunctor.CoGrothendieck.map qLeft ⋙ sliceExtensionTotalComparison G ≅
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map qSlice)
    (hLiftHom : ∀ (R : Scheme.{u}) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (totalProj G).IsHomLift (𝟙 R) (totalComparison.hom.app
        (⟨R, (inclFibre (F := F) R g).obj x⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F))))
    (R R' : Scheme.{u}) (f : R' ⟶ R) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    (((sliceExtension G).map f.op.toLoc).toFunctor.map
          ⟨totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftHom R g x⟩).val ≫
        (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) (Over.homMk (U := Over.mk (f ≫ g)) (V := Over.mk g) f rfl)
          ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom.val ≫
        ((inclFibre (F := G) R' (f ≫ g)).map
          (((qSlice.naturality (Over.homMk (U := Over.mk (f ≫ g)) (V := Over.mk g) f rfl).op.toLoc).inv.toNatTrans).app x)).val =
      (((qLeft.naturality f.op.toLoc).inv.toNatTrans).app
          ((inclFibre (F := F) R g).obj x)).val ≫
        (((qLeft.app ⟨op R'⟩).toFunctor.map
          (eqToIso (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) (Over.homMk (U := Over.mk (f ≫ g)) (V := Over.mk g) f rfl) x).symm).hom)).val ≫
        totalComparison.hom.app (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
            ((F.map (Over.homMk (U := Over.mk (f ≫ g)) (V := Over.mk g) f rfl).op.toLoc).toFunctor.obj x)⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F)) := by
    set fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl with hfOver
    set m := (Pseudofunctor.CoGrothendieck.map qSlice).map
      ((sliceExtensionTotalComparison F).map
        (⟨f, eqToHom (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x)⟩ :
          (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
              ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶
          ⟨R, (inclFibre (F := F) R g).obj x⟩)) with hm
    have hnat := totalComparison.hom.naturality
      (⟨f, eqToHom (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x)⟩ :
        (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
            ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶
        ⟨R, (inclFibre (F := F) R g).obj x⟩)
    simp only [Functor.comp_map, ← hm] at hnat
    have hb : ((((sliceExtension G).map f.op.toLoc).toFunctor.map
            ⟨totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftHom R g x⟩).val ≫
          (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
            ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom.val ≫
          ((inclFibre (F := G) R' (f ≫ g)).map
            (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x)).val).base =
        ((((qLeft.naturality f.op.toLoc).inv.toNatTrans).app
            ((inclFibre (F := F) R g).obj x)).val ≫
          (((qLeft.app ⟨op R'⟩).toFunctor.map
            (eqToIso (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x).symm).hom)).val ≫
          totalComparison.hom.app (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
              ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F))).base := by
      apply Over.OverMorphism.ext
      have hleft : ∀ {a b : (totalProj G).Fiber R'} (φ : a ⟶ b),
          φ.val.base.left =
            eqToHom a.property ≫ 𝟙 R' ≫ eqToHom b.property.symm := by
        intro a b φ
        haveI := φ.2
        exact IsHomLift.fac' (totalProj G) (𝟙 R') φ.val
      have hhom : (totalComparison.hom.app (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
            ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F))).base.left =
          eqToHom ((qLeft.app ⟨op R'⟩).toFunctor.obj
            ((inclFibre (F := F) R' (f ≫ g)).obj
              ((F.map fOver.op.toLoc).toFunctor.obj x))).property ≫ 𝟙 R' ≫
          eqToHom ((inclFibre (F := G) R' (f ≫ g)).obj
            ((qSlice.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj
              ((F.map fOver.op.toLoc).toFunctor.obj x))).property.symm := by
        haveI := hLiftHom R' (f ≫ g) ((F.map fOver.op.toLoc).toFunctor.obj x)
        exact IsHomLift.fac' (totalProj G) (𝟙 R')
          (totalComparison.hom.app (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
            ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)))
      have heq : ∀ {X : Scheme.{u}} (h : X = X), eqToHom h = 𝟙 X := by
        intro X h
        cases h
        rfl
      have hL := hleft (((sliceExtension G).map f.op.toLoc).toFunctor.map
            ⟨totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftHom R g x⟩ ≫
          (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
            ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom ≫
          ((inclFibre (F := G) R' (f ≫ g)).map
            (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x)))
      have hR := hleft ((((qLeft.naturality f.op.toLoc).inv.toNatTrans).app
              ((inclFibre (F := F) R g).obj x)) ≫
          (((qLeft.app ⟨op R'⟩).toFunctor.map
            (eqToIso (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x).symm).hom)) ≫
          (⟨totalComparison.hom.app (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
              ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)),
            hLiftHom R' (f ≫ g) ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
            ((qLeft.app ⟨op R'⟩).toFunctor.obj
              ((inclFibre (F := F) R' (f ≫ g)).obj
                ((F.map fOver.op.toLoc).toFunctor.obj x))) ⟶
              (inclFibre (F := G) R' (f ≫ g)).obj
                ((qSlice.app ⟨op (Over.mk (f ≫ g))⟩).toFunctor.obj
                  ((F.map fOver.op.toLoc).toFunctor.obj x))))
      exact hL.trans hR.symm
    have hmiso : IsIso m.fiber := by
      haveI hφ : IsIso (((sliceExtensionTotalComparison F).map
          (⟨f, eqToHom (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x)⟩ :
            (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
                ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶
            ⟨R, (inclFibre (F := F) R g).obj x⟩)).fiber) := by
        show IsIso ((eqToHom (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x)).1 ≫
          cartesianLift[F, f, (inclFibre (F := F) R g).obj x]).fiber
        have hval : ∀ {a b : (totalProj F).Fiber R'} (e : a = b),
            (eqToHom e).1 = eqToHom (congrArg Subtype.val e) := by
          intro a b e; subst e; rfl
        rw [hval]
        erw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
        haveI hu : IsIso (eqToHom (congrArg Subtype.val
            (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x))).fiber :=
          Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso _
        haveI hv : IsIso (cartesianLift[F, f, (inclFibre (F := F) R g).obj x]).fiber := by
          have hcast : ∀ {d : Pseudofunctor.CoGrothendieck F}
              {a b : (totalProj F).Fiber R} (e : a = b) (φ : d ⟶ a.1),
              Eq.mp (congrArg (fun t => d ⟶ t.1) e) φ =
                φ ≫ eqToHom (congrArg Subtype.val e) := by
            intro d a b e φ; cases e; simp
          set a₀ := (inclFibre (F := F) R g).obj x with ha₀
          set x' : F.obj ⟨op (Over.mk (SliceExtension.g a₀))⟩ :=
            (SliceExtension.base_eq a₀).symm ▸ a₀.1.fiber with hx'
          set f' : Over.mk (f ≫ SliceExtension.g a₀) ⟶ Over.mk (SliceExtension.g a₀) :=
            Over.homMk f rfl with hf'
          set d := Pseudofunctor.CoGrothendieck.domainCartesianLift x' f' with hd
          show IsIso (Eq.mp (congrArg (fun b => d ⟶ Subtype.val b) (SliceExtension.mk_eta a₀))
            (Pseudofunctor.CoGrothendieck.cartesianLift x' f')).fiber
          haveI hc : IsIso (Pseudofunctor.CoGrothendieck.cartesianLift x' f').fiber :=
            Iso.isIso_hom (Iso.refl _)
          have hgen : ∀ {d : Pseudofunctor.CoGrothendieck F}
              {a b : (totalProj F).Fiber R} (e : a = b) (φ : d ⟶ a.1) [IsIso φ.fiber],
              IsIso (Eq.mp (congrArg (fun t => d ⟶ t.1) e) φ).fiber := by
            intro d a b e φ h; cases e; exact h
          exact @hgen _ _ _ (SliceExtension.mk_eta a₀)
            (Pseudofunctor.CoGrothendieck.cartesianLift x' f') hc
        rw [← Cat.Hom.toNatIso_inv]
        refine IsIso.comp_isIso' ?_ (IsIso.comp_isIso' ?_ ?_)
        · exact hu
        · exact @Functor.map_isIso _ _ _ _ _ _ _ _ hv
        · exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _) _
      rw [hm, Pseudofunctor.CoGrothendieck.map_map_fiber, ← Cat.Hom.toNatIso_hom]
      refine IsIso.comp_isIso' ?_ ?_
      · exact @Functor.map_isIso _ _ _ _ _ _ _ _ hφ
      · exact @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) _
    have hC : ((((sliceExtension G).map f.op.toLoc).toFunctor.map
            ⟨totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftHom R g x⟩).val ≫
          (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
            ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom.val ≫
          ((inclFibre (F := G) R' (f ≫ g)).map
            (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x)).val) ≫ m =
        ((((qLeft.naturality f.op.toLoc).inv.toNatTrans).app
            ((inclFibre (F := F) R g).obj x)).val ≫
          (((qLeft.app ⟨op R'⟩).toFunctor.map
            (eqToIso (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x).symm).hom)).val ≫
          totalComparison.hom.app (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
              ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F))) ≫ m := by
      have hvalF : ∀ {a b : (totalProj F).Fiber R'} (e : a = b),
          (eqToHom e).1 = eqToHom (congrArg Subtype.val e) := by
        intro a b e; subst e; rfl
      have hvalG : ∀ {a b : (totalProj G).Fiber R'} (e : a = b),
          (eqToHom e).1 = eqToHom (congrArg Subtype.val e) := by
        intro a b e; subst e; rfl
      have hm' : m = (Pseudofunctor.CoGrothendieck.map qSlice).map
          ((eqToHom (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x)).1 ≫
            cartesianLift[F, f, (inclFibre (F := F) R g).obj x]) := by
        rw [hm]; rfl
      set aG := (inclFibre (F := G) R g).obj
        ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x) with haG
      have hpullG : (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
            ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom.val =
          eqToHom (congrArg Subtype.val
            (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
              ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm) :=
        hvalG ((pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
          ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm)
      have hincl : ((inclFibre (F := G) R' (f ≫ g)).map
            (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x)).val =
          (Pseudofunctor.CoGrothendieck.ι G (Over.mk (f ≫ g))).map
            (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x) := rfl
      have hMeq : m = (Pseudofunctor.CoGrothendieck.map qSlice).map
          (Pseudofunctor.CoGrothendieck.cartesianLift x fOver) := by
        rw [hm']
        congr 1
        have h := isoP_hom_fac fOver x
        rw [isoP_hom] at h
        exact h
      have hT2 : (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
              ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom.val ≫
            ((inclFibre (F := G) R' (f ≫ g)).map
              (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x)).val ≫ m =
          cartesianLift[G, f, aG] := by
        have hgen := ι_map_naturality_inv_comp_map_cartesianLift qSlice g fOver x
        have hB : (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
              ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom.val =
            (isoP fOver ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).inv.1 := by
          rw [hpullG, isoP_inv, hvalG]
        have hfac := isoP_inv_fac fOver
          ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)
        rw [hB, hincl, hMeq, hgen]
        exact hfac
      have hL : ((((sliceExtension G).map f.op.toLoc).toFunctor.map
              ⟨totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
                Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftHom R g x⟩).val ≫
            (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
              ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom.val ≫
            ((inclFibre (F := G) R' (f ≫ g)).map
              (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x)).val) ≫ m =
          cartesianLift[G, f,
            ((qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj x))] ≫
            totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)) := by
        have step1 : ((((sliceExtension G).map f.op.toLoc).toFunctor.map
                ⟨totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
                  Pseudofunctor.CoGrothendieck (sliceExtension F)),
                  hLiftHom R g x⟩).val ≫
              (eqToIso (pullObj_mk (F := G) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver
                ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm).hom.val ≫
              ((inclFibre (F := G) R' (f ≫ g)).map
                (((qSlice.naturality fOver.op.toLoc).inv.toNatTrans).app x)).val) ≫ m =
            (((sliceExtension G).map f.op.toLoc).toFunctor.map
                ⟨totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
                  Pseudofunctor.CoGrothendieck (sliceExtension F)),
                  hLiftHom R g x⟩).val ≫ cartesianLift[G, f, aG] := by
          simp only [Category.assoc]
          rw [hT2]
        refine step1.trans ?_
        exact SliceExtension.pullMap_fac f
          (⟨totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftHom R g x⟩ :
            ((qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj x)) ⟶
              (inclFibre (F := G) R g).obj
                ((qSlice.app ⟨op (Over.mk g)⟩).toFunctor.obj x))
      have hR : ((((qLeft.naturality f.op.toLoc).inv.toNatTrans).app
              ((inclFibre (F := F) R g).obj x)).val ≫
            (((qLeft.app ⟨op R'⟩).toFunctor.map
              (eqToIso (pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x).symm).hom)).val ≫
            totalComparison.hom.app (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
                ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F))) ≫ m =
          cartesianLift[G, f,
            ((qLeft.app ⟨op R⟩).toFunctor.obj ((inclFibre (F := F) R g).obj x))] ≫
            totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)) := by
        set eF := pullObj_mk (F := F) (Y := Over.mk (f ≫ g)) (w₁ := g) fOver x with heF
        set α : (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
              ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
              Pseudofunctor.CoGrothendieck (sliceExtension F)) ⟶
            ⟨R, (inclFibre (F := F) R g).obj x⟩ := ⟨f, eqToHom eF⟩ with hαdef
        set Df := ((qLeft.naturality f.op.toLoc).inv.toNatTrans).app
          ((inclFibre (F := F) R g).obj x) with hDf
        set Ef := ((qLeft.app ⟨op R'⟩).toFunctor.map (eqToIso eF).symm.hom) with hEf
        have hfiber : ((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber =
            ((qLeft.app ⟨op R'⟩).toFunctor.map (eqToHom eF)) ≫
              (((qLeft.naturality f.op.toLoc).hom.toNatTrans).app
                ((inclFibre (F := F) R g).obj x)) :=
          Pseudofunctor.CoGrothendieck.map_map_fiber qLeft α
        have hEM : Ef ≫ ((qLeft.app ⟨op R'⟩).toFunctor.map (eqToHom eF)) = 𝟙 _ := by
          rw [hEf, ← CategoryTheory.Functor.map_comp]
          have hinv : (eqToIso eF).symm.hom ≫ eqToHom eF = 𝟙 _ :=
            (eqToIso eF).inv_hom_id
          rw [hinv, CategoryTheory.Functor.map_id]
        have hcancel : Df ≫ Ef ≫
            ((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber = 𝟙 _ := by
          calc Df ≫ Ef ≫ ((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber
              = Df ≫ (Ef ≫ ((qLeft.app ⟨op R'⟩).toFunctor.map (eqToHom eF))) ≫
                  (((qLeft.naturality f.op.toLoc).hom.toNatTrans).app
                    ((inclFibre (F := F) R g).obj x)) := by
                rw [hfiber]; simp only [Category.assoc]
            _ = Df ≫ 𝟙 _ ≫ (((qLeft.naturality f.op.toLoc).hom.toNatTrans).app
                  ((inclFibre (F := F) R g).obj x)) :=
                congrArg (fun t => Df ≫ t ≫ _) hEM
            _ = Df ≫ (((qLeft.naturality f.op.toLoc).hom.toNatTrans).app
                  ((inclFibre (F := F) R g).obj x)) := by simp
            _ = 𝟙 _ := Cat.Hom.inv_hom_id_toNatTrans_app
                (qLeft.naturality f.op.toLoc) ((inclFibre (F := F) R g).obj x)
        have htot : (sliceExtensionTotalComparison G).map
              ((Pseudofunctor.CoGrothendieck.map qLeft).map α) =
            (((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber).1 ≫
              cartesianLift[G, f,
                ((qLeft.app ⟨op R⟩).toFunctor.obj
                  ((inclFibre (F := F) R g).obj x))] := rfl
        have hcomp1 : ((Df ≫ Ef ≫
              ((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber).1) =
            Df.val ≫ Ef.val ≫
              (((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber).1 :=
          (SliceExtension.comp_val Df (Ef ≫
            ((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber)).trans
            (congrArg (Df.val ≫ ·) (SliceExtension.comp_val Ef
              ((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber))
        calc (Df.val ≫ Ef.val ≫ totalComparison.hom.app
                (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
                    ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
                  Pseudofunctor.CoGrothendieck (sliceExtension F))) ≫ m
            = Df.val ≫ Ef.val ≫ totalComparison.hom.app
                (⟨R', (inclFibre (F := F) R' (f ≫ g)).obj
                    ((F.map fOver.op.toLoc).toFunctor.obj x)⟩ :
                  Pseudofunctor.CoGrothendieck (sliceExtension F)) ≫ m := by
              simp only [Category.assoc]
          _ = Df.val ≫ Ef.val ≫
              ((sliceExtensionTotalComparison G).map
                ((Pseudofunctor.CoGrothendieck.map qLeft).map α) ≫
                totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
                  Pseudofunctor.CoGrothendieck (sliceExtension F))) := by
              rw [← hnat]
          _ = Df.val ≫ Ef.val ≫
              ((((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber).1 ≫
                cartesianLift[G, f,
                  ((qLeft.app ⟨op R⟩).toFunctor.obj
                    ((inclFibre (F := F) R g).obj x))] ≫
                totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
                  Pseudofunctor.CoGrothendieck (sliceExtension F))) := by
              rw [htot]; simp only [Category.assoc]
          _ = ((Df ≫ Ef ≫
                ((Pseudofunctor.CoGrothendieck.map qLeft).map α).fiber).1) ≫
              cartesianLift[G, f,
                ((qLeft.app ⟨op R⟩).toFunctor.obj
                  ((inclFibre (F := F) R g).obj x))] ≫
              totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
                Pseudofunctor.CoGrothendieck (sliceExtension F)) := by
              rw [hcomp1]; simp only [Category.assoc]
          _ = cartesianLift[G, f,
                ((qLeft.app ⟨op R⟩).toFunctor.obj
                  ((inclFibre (F := F) R g).obj x))] ≫
              totalComparison.hom.app (⟨R, (inclFibre (F := F) R g).obj x⟩ :
                Pseudofunctor.CoGrothendieck (sliceExtension F)) := by
              rw [hcancel]; exact Category.id_comp _
      exact hL.trans hR.symm
    exact Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.hom_ext_of_comp_right _ _ m hb hmiso hC


/-- A vertical total-category comparison between a morphism of slice extensions and a
slice strong transformation gives a coherent slice comparison. -/
@[blueprint "coherent_slice_comparison_of_total"]
theorem coherentSliceComparison_of_total
    {S : Scheme.{u}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (qSlice : F ⟶ G)
    (qLeft : sliceExtension F ⟶ sliceExtension G)
    (totalComparison :
      Pseudofunctor.CoGrothendieck.map qLeft ⋙ sliceExtensionTotalComparison G ≅
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map qSlice)
    (comparisonOverIdentity : ∀ x,
      (Pseudofunctor.CoGrothendieck.forget G).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F).obj x).base)
        (totalComparison.hom.app x)) :
    IsCoherentSliceComparison rfl rfl qSlice qLeft := by
  have liftTotal : ∀ {a b : Pseudofunctor.CoGrothendieck G} {R : Scheme.{u}}
      {B : Over S}, B.left = R → ∀ φ : a ⟶ b,
      (Pseudofunctor.CoGrothendieck.forget G).IsHomLift (𝟙 B) φ →
      (totalProj G).IsHomLift (𝟙 R) φ := by
    intro a b R B hB φ hφ
    haveI := hφ
    have hfac := IsHomLift.fac' (Pseudofunctor.CoGrothendieck.forget G) (𝟙 B) φ
    refine IsHomLift.of_fac' (totalProj G) (𝟙 R) φ
      ((congrArg Over.left (IsHomLift.domain_eq
        (Pseudofunctor.CoGrothendieck.forget G) (𝟙 B) φ)).trans hB)
      ((congrArg Over.left (IsHomLift.codomain_eq
        (Pseudofunctor.CoGrothendieck.forget G) (𝟙 B) φ)).trans hB) ?_
    simp only [totalProj, Functor.comp_map, hfac, Functor.map_comp, Functor.map_id,
      eqToHom_map, Over.forget_obj, eqToHom_trans, Category.comp_id,
      Category.id_comp]
  have hLiftHom : ∀ (R : Scheme.{u}) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (totalProj G).IsHomLift (𝟙 R) (totalComparison.hom.app
        (⟨R, (inclFibre (F := F) R g).obj x⟩ :
          Pseudofunctor.CoGrothendieck (sliceExtension F))) := by
    intro R g x
    exact liftTotal (B := ((sliceExtensionTotalComparison F).obj
      (⟨R, (inclFibre (F := F) R g).obj x⟩ :
        Pseudofunctor.CoGrothendieck (sliceExtension F))).base) rfl _
      (comparisonOverIdentity _)
  obtain ⟨qCoh, hqCoh⟩ := coherentSliceComparison_fibreIso qSlice qLeft
    totalComparison comparisonOverIdentity
  have hcomp : ∀ (R : Scheme.{u}) (g : R ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      (qCoh R g).hom.app x =
        ⟨totalComparison.hom.app
          (⟨R, (inclFibre (F := F) R g).obj x⟩ :
            Pseudofunctor.CoGrothendieck (sliceExtension F)), hLiftHom R g x⟩ := by
    intro R g x
    apply Functor.Fiber.hom_ext
    exact hqCoh R g x
  refine ⟨qCoh, fun R R' f g x => ?_⟩
  dsimp only []
  set fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl with hfOver
  apply Functor.Fiber.hom_ext
  rw [hcomp R g x, hcomp R' (f ≫ g) ((F.map fOver.op.toLoc).toFunctor.obj x)]
  exact coherentSliceComparison_coherence qSlice qLeft totalComparison hLiftHom R R' f g x

end HodgeAtoms.Stack

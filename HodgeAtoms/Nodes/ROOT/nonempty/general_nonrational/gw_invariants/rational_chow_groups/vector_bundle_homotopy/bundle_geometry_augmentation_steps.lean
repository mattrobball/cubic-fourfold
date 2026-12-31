module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra
public import HodgeAtoms.Nodes.«def».scheme_slice_augmented_functions
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_augmentation_chart_initial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.right_kan_extension_obj_iso_initial

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "𝒪[" X "]" =>
  Stack.StackBigFlatSite.structureSheaf (StackInGroupoids.toSchPseudofunctor X)
    (StackInGroupoids.isGroupoid X)

/-- The zero-section evaluation of a bundle function algebra is an augmentation that retracts
the unit. -/
@[blueprint "bundle_geometry_augmentation_base_exists"]
theorem bundleGeometry_augmentationBaseExists {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    {G : BundleTotalGeography X hX r E} (A : BundleFunctionAlgebra G) :
    ∃ augmentation : A.algebra ⟶ 𝒪[X],
      let zeroProj : (map G.zero).op ⋙ (map G.proj).op ≅ 𝟭 _ :=
        NatIso.op (mapCompIso G.zero G.proj) ≪≫
          (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op) G.proj_zero)) ≪≫
          (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm
      augmentation.hom =
        Functor.whiskerRight zeroProj.inv A.algebra.obj ≫
          Functor.whiskerLeft (map G.zero).op A.evaluate ∧
        A.unit ≫ augmentation = 𝟙 𝒪[X] := by
  let zeroProj : (map G.zero).op ⋙ (map G.proj).op ≅ 𝟭 _ :=
    NatIso.op (mapCompIso G.zero G.proj) ≪≫
      (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op) G.proj_zero)) ≪≫
      (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm
  refine ⟨{ hom := Functor.whiskerRight zeroProj.inv A.algebra.obj ≫
      Functor.whiskerLeft (map G.zero).op A.evaluate }, ?_, ?_⟩
  · rfl
  · apply CategoryTheory.Sheaf.hom_ext
    have hex : A.unit.hom ≫ Functor.whiskerRight zeroProj.inv A.algebra.obj =
        Functor.whiskerRight zeroProj.inv 𝒪[X].obj ≫
          Functor.whiskerLeft ((map G.zero).op ⋙ (map G.proj).op) A.unit.hom :=
      Functor.whiskerLeft_comp_whiskerRight _ _
    have hcomp : Functor.whiskerLeft ((map G.zero).op ⋙ (map G.proj).op) A.unit.hom ≫
          Functor.whiskerLeft (map G.zero).op A.evaluate =
        𝟙 ((map G.zero).op ⋙ 𝒪[G.total].obj) := by
      have h : Functor.whiskerLeft (map G.zero).op
            (Functor.whiskerLeft (map G.proj).op A.unit.hom ≫ A.evaluate) =
          Functor.whiskerLeft ((map G.zero).op ⋙ (map G.proj).op) A.unit.hom ≫
            Functor.whiskerLeft (map G.zero).op A.evaluate :=
        Functor.whiskerLeft_comp _ _ _
      rw [← h, A.unit_evaluate]
      exact Functor.whiskerLeft_id' _
    have hid : Functor.whiskerRight zeroProj.inv 𝒪[X].obj = 𝟙 𝒪[X].obj := by
      ext : 1
      funext y
      simp [zeroProj, mapCompIso, mapIdIso, CategoryTheory.eqToHom_map]
      exact CategoryTheory.eqToHom_refl _ _
    show A.unit.hom ≫ (Functor.whiskerRight zeroProj.inv A.algebra.obj ≫
        Functor.whiskerLeft (map G.zero).op A.evaluate) = 𝟙 𝒪[X].obj
    rw [← CategoryTheory.Category.assoc, hex, CategoryTheory.Category.assoc, hcomp]
    have hcompid : Functor.whiskerRight zeroProj.inv 𝒪[X].obj ≫
          𝟙 ((map G.zero).op ⋙ 𝒪[G.total].obj) =
        Functor.whiskerRight zeroProj.inv 𝒪[X].obj :=
      CategoryTheory.Category.comp_id _
    rw [hcompid, hid]

/-- On each scheme slice, an augmentation obtained from evaluation along the zero section
admits the chart isomorphism with the augmented function presheaf of the pulled-back
bundle's total space, compatible with evaluation. -/
@[blueprint "bundle_geometry_augmentation_chart_exists"]
theorem bundleGeometry_augmentationChartExists {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    {G : BundleTotalGeography X hX r E} (A : BundleFunctionAlgebra G)
    (augmentation : A.algebra ⟶ 𝒪[X])
    (hzero : let zeroProj : (map G.zero).op ⋙ (map G.proj).op ≅ 𝟭 _ :=
      NatIso.op (mapCompIso G.zero G.proj) ≪≫
        (eqToIso (congrArg (fun (f : StackInGroupoids.Hom X X) => (map f).op) G.proj_zero)) ≪≫
        (NatIso.op (mapIdIso X.toSchPseudofunctor)).symm
      augmentation.hom =
        Functor.whiskerRight zeroProj.inv A.algebra.obj ≫
          Functor.whiskerLeft (map G.zero).op A.evaluate)
    (hunit : A.unit ≫ augmentation = 𝟙 𝒪[X]) :
    ∀ (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor),
      let F := (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) (X := x)).op
      let G' := (Over.forget x).op
      let Y := (MorphismProperty.Over.forget _ _ x.base).obj ((totalSpaceScheme x.base).obj
        (E.pullback x))
      let A' := schemeSliceAugmentedFunctions Y AddMonObj.zero
      ∃ e : G' ⋙ A.algebra.obj ≅ F ⋙ A'.left.right,
        Functor.whiskerLeft G' A.unit.hom ≫ e.hom =
          Functor.whiskerLeft F A'.left.hom ∧
        e.hom ≫ Functor.whiskerLeft F A'.hom.right =
          Functor.whiskerLeft G' augmentation.hom ∧
        ∀ (y : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
          (a : (map G.proj).obj y ⟶ x),
          let w := Over.mk a
          let q := F.unop.obj w
          let s := (E.pullbackIso x).hom.app (op w) (G.universal.1 (op y))
          let M := (Scheme.Modules.pullback q.hom).obj (E.pullback x).obj
          let t : q ⟶ Y := (totalSpaceHomEquiv (E.pullback x) q).symm
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop M).symm s)
          let graph : q ⟶ Y ⨯ q := Limits.prod.lift t (𝟙 q)
          e.hom.app (op w) ≫ Scheme.Γ.map ((Over.forget x.base).map graph).op =
            A.evaluate.app (op y) := by
  intro x
  obtain ⟨i, hi, v, hnat, hzero', hprobe, heval⟩ :=
    bundleGeometry_augmentationChartInitial (G := G) x
  haveI : A.algebra.obj.IsRightKanExtension A.evaluate := A.isDirectImage
  haveI : (map G.proj).op.HasPointwiseRightKanExtension 𝒪[G.total].obj := by
    intro Y
    obtain ⟨iY, hiY, _v_Y, -, -, -, -⟩ :=
      bundleGeometry_augmentationChartInitial (G := G) Y.unop
    haveI : Limits.HasInitial (StructuredArrow Y (map G.proj).op) :=
      (hiY (op (Over.mk (𝟙 Y.unop)))).hasInitial
    infer_instance
  have hpt : ∀ Y, (Functor.RightExtension.mk A.algebra.obj A.evaluate).IsPointwiseRightKanExtensionAt Y :=
    Functor.isPointwiseRightKanExtensionOfIsRightKanExtension A.algebra.obj A.evaluate
  choose c hc using fun w => rightKanExtension_obj_iso_initial (hpt _) (hi w)
  refine ⟨NatIso.ofComponents (fun w => (c w) ≪≫ (v w)) ?_, ?_, ?_, ?_⟩
  · intro a b φ
    have hcb := hc b (i b)
    simp at hcb
    have key : A.algebra.obj.map ((Over.forget x).op.map φ) ≫ (c b).hom =
        (c a).hom ≫ 𝒪[G.total].obj.map
          ((hi a).to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i b))).right := by
      calc A.algebra.obj.map ((Over.forget x).op.map φ) ≫ (c b).hom
          = A.algebra.obj.map ((Over.forget x).op.map φ) ≫
              (A.algebra.obj.map (i b).hom ≫ A.evaluate.app (i b).right) := by
            rw [hcb]
        _ = A.algebra.obj.map (((Over.forget x).op.map φ) ≫ (i b).hom) ≫
              A.evaluate.app (i b).right := by
            simp only [← Category.assoc, ← Functor.map_comp]
        _ = (c a).hom ≫ 𝒪[G.total].obj.map
              ((hi a).to ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i b))).right := by
            rw [hc a ((StructuredArrow.map ((Over.forget x).op.map φ)).obj (i b))]
            rfl
    simp only [Iso.trans_hom, Functor.comp_map, Category.assoc]
    rw [hnat φ]
    simp only [← Category.assoc]
    rw [key]
  · apply NatTrans.ext
    funext w
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.ofComponents_hom_app]
    rw [← Iso.eq_comp_inv]
    apply (hpt _).hom_ext'
    intro U φ
    have hpr := hprobe w (StructuredArrow.mk φ)
    simp only [Functor.whiskerLeft_app, StructuredArrow.mk_hom_eq_self] at hpr
    have hcX := hc w (StructuredArrow.mk φ)
    simp at hcX
    have hcinv : (c w).inv ≫ A.algebra.obj.map φ ≫ A.evaluate.app U =
        𝒪[G.total].obj.map ((hi w).to (StructuredArrow.mk φ)).right := by
      rw [← hcX]
      simp [← Category.assoc]
    have hunitX : A.unit.hom.app ((Over.forget x).op.obj w) ≫ A.algebra.obj.map φ ≫
        A.evaluate.app U = 𝒪[X].obj.map φ := by
      have hu : A.unit.hom.app ((map G.proj).op.obj U) ≫ A.evaluate.app U =
          𝟙 (𝒪[G.total].obj.obj U) := by
        have hcc := NatTrans.congr_app A.unit_evaluate U
        simpa using hcc
      simp only [← Category.assoc]
      rw [← A.unit.hom.naturality φ, Category.assoc, hu]
      exact Category.comp_id _
    simp only [Iso.trans_inv, Category.assoc, Functor.RightExtension.mk_left,
      Functor.RightExtension.mk_hom]
    rw [hcinv]
    exact hunitX.trans hpr.symm
  · apply NatTrans.ext
    funext w
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatIso.ofComponents_hom_app,
      Iso.trans_hom, Category.assoc]
    have hz2 := NatTrans.congr_app hzero ((Over.forget x).op.obj w)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hz2
    exact (congrArg (fun f => (c w).hom ≫ f) (hzero' w)).trans
      ((hc w _).trans (by exact hz2.symm))
  · intro y a w q _s _M _t graph
    have hev : 𝒪[G.total].obj.map ((hi (op w)).to
          (StructuredArrow.mk (Y := op y) (𝟙 _))).right =
        (v (op w)).hom ≫ Scheme.Γ.map ((Over.forget x.base).map graph).op :=
      heval y a
    show ((c (op w)).hom ≫ (v (op w)).hom) ≫
        Scheme.Γ.map ((Over.forget x.base).map graph).op = A.evaluate.app (op y)
    have hcy := hc (op w) (StructuredArrow.mk (Y := op y) (𝟙 _))
    simp at hcy
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun f => (c (op w)).hom ≫ f) hev.symm).trans hcy)

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import StacksFrontier.AlgebraicGeometry.Morphisms.ConstantOnFibres
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A compatible first-mark contraction induces a full functor to the category of sections. -/
@[blueprint "qstab2_section_inverse_full"]
theorem qstab2SectionInverseFull
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap)))
    (n : ℕ) (h : β ≠ 0 ∨ 4 ≤ n + 1) :
    let sY := Y.structureMap
    let Stable (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      ((degreeStableMapProperty Y m β).prop
        (LocallyDiscrete.mk (op S))).FullSubcategory
    let curve (S : Over (Spec (.of ℂ))) (m : ℕ) : Stable S m ⥤ Over S.left :=
      ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver
    let Section (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      StructuredArrow (Over.mk (𝟙 S.left)) (curve S m)
    let inclusion (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Stable S m ⥤ MarkedMapObject sY S.hom m := ObjectProperty.ι _
    let proj (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Stable S m := StructuredArrow.proj _ _
    let sectionCurve (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Over S.left := proj S m ⋙ curve S m
    let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
    ∀ (Φ : ∀ S, Stable S (n + 1) ⥤ Section S n)
      (ρ : ∀ S, curve S (n + 1) ⟶ Φ S ⋙ sectionCurve S n),
      (∀ S (η : Stable S (n + 1)),
        let ξδ := (Φ S).obj η
        let G := underlying ξδ.right
        let F := underlying η
        let r : F.curve.total ⟶ G.curve.total := ((ρ S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        IsForgottenMarkFiberContraction F G 0 r (Over.w ((ρ S).app η)) ∧
        r ≫ G.map = F.map ∧
        (∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        δ = F.curve.marking 0 ≫ r)
      → ∀ S, (Φ S).Full := by
  intro sY StableDef curveDef SectionDef inclusionDef projDef sectionCurveDef
    underlyingDef Φ ρ hΦ S
  refine ⟨fun {η₁ η₂} f => ?_⟩
  obtain ⟨hfib1, hmap1, hmarks1, hδ1⟩ := hΦ S η₁
  obtain ⟨hfib2, hmap2, hmarks2, hδ2⟩ := hΦ S η₂
  -- The underlying prestable-map homomorphism of `f.right` and its total curve map.
  have hgmap : f.right.hom.iso.hom.hom.curve.hom ≫
        (underlyingDef ((Φ S).obj η₂).right).map =
      (underlyingDef ((Φ S).obj η₁).right).map :=
    f.right.hom.iso.hom.hom.hom_comp_map
  have hgbase : f.right.hom.iso.hom.hom.curve.hom ≫
        (underlyingDef ((Φ S).obj η₂).right).curve.toBase =
      (underlyingDef ((Φ S).obj η₁).right).curve.toBase :=
    f.right.hom.iso.hom.hom.curve.hom_comp_toBase
  have hgmarks : ∀ i : Fin n,
      (underlyingDef ((Φ S).obj η₁).right).curve.marking i ≫
          f.right.hom.iso.hom.hom.curve.hom =
        (underlyingDef ((Φ S).obj η₂).right).curve.marking i :=
    fun i ↦ f.right.hom.iso.hom.hom.curve.marking_comp_hom i
  haveI : IsIso f.right.hom.iso.hom.hom.curve.hom := inferInstance
  -- Transport the first contraction to the common target `G₂`.
  have hrbase1 : (((ρ S).app η₁).left ≫ f.right.hom.iso.hom.hom.curve.hom) ≫
        (underlyingDef ((Φ S).obj η₂).right).curve.toBase =
      (underlyingDef η₁).curve.toBase :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun t => ((ρ S).app η₁).left ≫ t) hgbase).trans
        (Over.w ((ρ S).app η₁)))
  have hfiber1g : IsForgottenMarkFiberContraction (underlyingDef η₁)
      (underlyingDef ((Φ S).obj η₂).right) 0
      (((ρ S).app η₁).left ≫ f.right.hom.iso.hom.hom.curve.hom) hrbase1 :=
    isForgottenMarkFiberContraction_postcomp_iso 0
      f.right.hom.iso.hom.hom.curve.hom hgbase hfib1
  have hmap1g : (((ρ S).app η₁).left ≫ f.right.hom.iso.hom.hom.curve.hom) ≫
        (underlyingDef ((Φ S).obj η₂).right).map =
      (underlyingDef η₁).map :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun t => ((ρ S).app η₁).left ≫ t) hgmap).trans hmap1)
  have hmarks1g : ∀ i : Fin n, (underlyingDef η₁).curve.marking i.succ ≫
      (((ρ S).app η₁).left ≫ f.right.hom.iso.hom.hom.curve.hom) =
      (underlyingDef ((Φ S).obj η₂).right).curve.marking i := fun i =>
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f.right.hom.iso.hom.hom.curve.hom) (hmarks1 i))).trans (hgmarks i)
  have hδsec2 : ((Φ S).obj η₂).hom.left ≫
        (underlyingDef ((Φ S).obj η₂).right).curve.toBase = 𝟙 S.left := by
    exact Over.w ((Φ S).obj η₂).hom
  have hδg : ((Φ S).obj η₁).hom.left ≫ f.right.hom.iso.hom.hom.curve.hom =
      ((Φ S).obj η₂).hom.left := by
    have hw := congrArg Over.Hom.left f.w
    exact hw
  have h01g : (underlyingDef η₁).curve.marking 0 ≫
      (((ρ S).app η₁).left ≫ f.right.hom.iso.hom.hom.curve.hom) =
      ((Φ S).obj η₂).hom.left :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f.right.hom.iso.hom.hom.curve.hom) hδ1.symm)).trans hδg
  have hF1 : Stack.GenusZero (underlyingDef η₁).curve.toBase := η₁.obj.of.property
  have hF2 : Stack.GenusZero (underlyingDef η₂).curve.toBase := η₂.obj.of.property
  have hG2 : Stack.GenusZero
      (underlyingDef ((Φ S).obj η₂).right).curve.toBase :=
    ((Φ S).obj η₂).right.obj.of.property
  have hstab1 : (underlyingDef η₁).IsStableMap :=
    stableMapObjectProperty_prop_iff.mp η₁.property.stable
  have hstab2 : (underlyingDef η₂).IsStableMap :=
    stableMapObjectProperty_prop_iff.mp η₂.property.stable
  obtain ⟨eTot, heTotr, heTotbase, heTotmarks, heTotmap⟩ :=
    qstab2ExpansionUniqueness hfiber1g hfib2 hmap1g hmap2 hmarks1g hmarks2
      ((Φ S).obj η₂).hom.left hδsec2 h01g hδ2.symm hF1 hF2 hG2 hstab1 hstab2
  -- Package the total-curve isomorphism as a morphism in `Stable S (n+1)`.
  let eCurve : (underlyingDef η₁).curve ≅ (underlyingDef η₂).curve :=
    PointedPrestableFamily.isoMk eTot heTotbase heTotmarks
  let eMap : underlyingDef η₁ ≅ underlyingDef η₂ :=
    PrestableMap.isoMk eCurve (by
      rw [PointedPrestableFamily.isoMk_hom_hom]; exact heTotmap)
  let eSlice : η₁.obj.of ≅ η₂.obj.of := ObjectProperty.isoMk _ eMap
  let eStable : η₁ ⟶ η₂ := ObjectProperty.homMk ⟨eSlice⟩
  refine ⟨eStable, ?_⟩
  -- It remains to identify the right component of `(Φ S).map eStable` with `f.right`.
  -- Both have the same underlying curve map, by naturality of `ρ` and cancellation of `r₁`.
  have hF1' : Stack.GenusZero (underlyingDef η₁).curve.toBase := hF1
  have hG1 : Stack.GenusZero
      (underlyingDef ((Φ S).obj η₁).right).curve.toBase :=
    ((Φ S).obj η₁).right.obj.of.property
  have hunit : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit
      ((ρ S).app η₁).left) :=
    isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib1 hF1' hG1
  haveI : AlgebraicGeometry.Surjective ((ρ S).app η₁).left :=
    ⟨isForgottenMarkFiberContraction_surjective hfib1⟩
  have hcurveleft : ∀ {m : ℕ} {x y : StableDef S m} (k : x ⟶ y),
      ((curveDef S m).map k).left = k.hom.iso.hom.hom.curve.hom := fun k => rfl
  have heKey : eStable.hom.iso.hom.hom.curve.hom = eTot.hom := by
    show (⟨eSlice⟩ : η₁.obj ⟶ η₂.obj).iso.hom.hom.curve.hom = eTot.hom
    show (eSlice : η₁.obj.of ≅ η₂.obj.of).hom.hom.curve.hom = eTot.hom
    show (ObjectProperty.isoMk _ eMap).hom.hom.curve.hom = eTot.hom
    show eMap.hom.curve.hom = eTot.hom
    show (PrestableMap.isoMk eCurve _).hom.curve.hom = eTot.hom
    rw [PrestableMap.isoMk_hom_curve]
    show (PointedPrestableFamily.isoMk eTot heTotbase heTotmarks).hom.hom = eTot.hom
    rw [PointedPrestableFamily.isoMk_hom_hom]
  have heleft : ((curveDef S (n + 1)).map eStable).left = eTot.hom := by
    rw [hcurveleft]
    exact heKey
  have hgleft : ((curveDef S n).map f.right).left =
      f.right.hom.iso.hom.hom.curve.hom := hcurveleft f.right
  have hleft : ((curveDef S n).map ((Φ S).map eStable).right).left =
      ((curveDef S n).map f.right).left := by
    apply Stacks.AlgebraicGeometry.Scheme.Hom.ext_of_comp_eq_comp ((ρ S).app η₁).left
      (fun U ↦ Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit
        ((ρ S).app η₁).left hunit U)
    have hnat := congrArg Over.Hom.left ((ρ S).naturality eStable)
    simp only [Over.comp_left] at hnat
    exact hnat.symm.trans
      ((congrArg (· ≫ ((ρ S).app η₂).left) heleft).trans
        (heTotr.trans (congrArg (((ρ S).app η₁).left ≫ ·) hgleft.symm)))
  apply StructuredArrow.hom_ext
  apply (ObjectProperty.faithful_ι _).map_injective
  apply Core.hom_ext
  apply (ObjectProperty.faithful_ι _).map_injective
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  simp only [ObjectProperty.ι_map]
  have hleft' : ((Φ S).map eStable).right.hom.iso.hom.hom.curve.hom =
      f.right.hom.iso.hom.hom.curve.hom := by
    rw [← hcurveleft ((Φ S).map eStable).right, ← hcurveleft f.right]
    exact hleft
  exact hleft'

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.FunLike.Fintype
import Mathlib.LinearAlgebra.TensorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms.Stack

/-- Extraction computations for the slice extension of the representable of `S`: a morphism in a
fibre preserves the extracted arrow, pullback precomposes it, the target point computes by
pullback, and fibre morphisms are unique. -/
private theorem sliceExtensionRepresentableAuxA (S : Over (Spec (.of ℂ))) :
    let HS : Pseudofunctor (LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) Cat.{1, 1} :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let E : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), Over.mk (SliceExtension.g a) ⟶ S :=
      fun a => pt (yoneda.obj S)
        (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk (SliceExtension.g a))⟩) from
          (SliceExtension.base_eq a).symm ▸ a.1.fiber))
    let αext : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), R ⟶ S.left :=
      fun a => (E a).left
    let tst : ∀ {R : Scheme.{0}}
        (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)), R ⟶ S.left :=
      fun y => pt (yoneda.obj S.left) (ULiftHom.objDown.{1, 1} y)
    (∀ {R : Scheme.{0}} {g₁ g₂ : R ⟶ Spec (.of ℂ)}
        {x₁ : (HS.obj ⟨op (Over.mk g₁)⟩)} {x₂ : (HS.obj ⟨op (Over.mk g₂)⟩)}
        (φ : SliceExtension.mk g₁ x₁ ⟶ SliceExtension.mk g₂ x₂), φ.1.base.left = 𝟙 R) ∧
    (∀ {R : Scheme.{0}} {a b : (totalProj HS).Fiber R} (φ : a ⟶ b), αext a = αext b) ∧
    (∀ {R R' : Scheme.{0}} (h : R' ⟶ R) (a : (totalProj HS).Fiber R),
      αext ((SliceExtension.pull h).obj a) = h ≫ αext a) ∧
    (∀ {R : Scheme.{0}}
        (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
      y = ULiftHom.objUp.{1, 1} ⟨⟨tst y⟩⟩) ∧
    (∀ {R R' : Scheme.{0}} (h : R' ⟶ R)
        (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
      tst ((((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).map h.op.toLoc).toFunctor.obj y) =
        h ≫ tst y) ∧
    (∀ {R : Scheme.{0}}
        {y z : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)}
        (ψ : y ⟶ z), tst y = tst z) ∧
    (∀ {R : Scheme.{0}} {a b : (totalProj HS).Fiber R} (φ ψ : a ⟶ b), φ = ψ) ∧
    (∀ {R : Scheme.{0}} (g : R ⟶ Spec (.of ℂ)) (p : (HS.obj ⟨op (Over.mk g)⟩)),
      ULiftHom.objUp.{1, 1} (show ULift.{1} (Discrete (R ⟶ S.left)) from ⟨⟨αext (SliceExtension.mk g p)⟩⟩) =
        ULiftHom.objUp.{1, 1} (show ULift.{1} (Discrete (R ⟶ S.left)) from ⟨⟨(pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} p)).left⟩⟩)) := by
  dsimp only
  let HS : Pseudofunctor (LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) Cat.{1, 1} :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
  let E : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), Over.mk (SliceExtension.g a) ⟶ S :=
    fun a => pt (yoneda.obj S)
      (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk (SliceExtension.g a))⟩) from
        (SliceExtension.base_eq a).symm ▸ a.1.fiber))
  let αext : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), R ⟶ S.left :=
    fun a => (E a).left
  let tst : ∀ {R : Scheme.{0}}
      (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)), R ⟶ S.left :=
    fun y => pt (yoneda.obj S.left) (ULiftHom.objDown.{1, 1} y)
  have hbase_mk : ∀ {R : Scheme.{0}} {g₁ g₂ : R ⟶ Spec (.of ℂ)}
      {x₁ : (HS.obj ⟨op (Over.mk g₁)⟩)} {x₂ : (HS.obj ⟨op (Over.mk g₂)⟩)}
      (φ : SliceExtension.mk g₁ x₁ ⟶ SliceExtension.mk g₂ x₂), φ.1.base.left = 𝟙 R := by
    intro R g₁ g₂ x₁ x₂ φ
    have := φ.2
    have h := IsHomLift.fac' (totalProj HS) (𝟙 R) φ.1
    simp at h
    exact h.trans (eqToHom_refl _ _)
  have hhom : ∀ {R : Scheme.{0}} {a b : (totalProj HS).Fiber R} (φ : a ⟶ b),
      αext a = αext b := by
    intro R a b φ
    rw [← SliceExtension.mk_eta a, ← SliceExtension.mk_eta b] at φ
    have hsec : pt (yoneda.obj S)
        (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk (SliceExtension.g a))⟩) from
          (SliceExtension.base_eq a).symm ▸ a.1.fiber)) =
        φ.1.base ≫ pt (yoneda.obj S)
          (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk (SliceExtension.g b))⟩) from
            (SliceExtension.base_eq b).symm ▸ b.1.fiber)) :=
      Pseudofunctor.ofPresheaf.eq_of_hom ((ULiftHom.down).map φ.1.fiber)
    have h1 : (E a).left = φ.1.base.left ≫ (E b).left := by
      have h2 := congrArg Over.Hom.left hsec
      rw [Over.comp_left] at h2
      exact h2
    exact h1.trans ((congrArg (· ≫ αext b) (hbase_mk φ)).trans (Category.id_comp _))
  have hpull_pt : ∀ {R R' : Scheme.{0}} (h : R' ⟶ R) (g : R ⟶ Spec (.of ℂ))
      (p : (HS.obj ⟨op (Over.mk g)⟩)),
      pt (yoneda.obj S) (ULiftHom.objDown.{1, 1}
        ((SliceExtension.base_eq ((SliceExtension.pull h).obj (SliceExtension.mk g p))).symm ▸
          ((SliceExtension.pull h).obj (SliceExtension.mk g p)).1.fiber)) =
        Over.homMk h rfl ≫ pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} p) := by
    intro R R' h g p
    rfl
  have hpull : ∀ {R R' : Scheme.{0}} (h : R' ⟶ R) (a : (totalProj HS).Fiber R),
      αext ((SliceExtension.pull h).obj a) = h ≫ αext a := by
    intro R R' h a
    rw [← SliceExtension.mk_eta a]
    have h1 := congrArg Over.Hom.left (hpull_pt h (SliceExtension.g a)
      (show (HS.obj ⟨op (Over.mk (SliceExtension.g a))⟩) from
        (SliceExtension.base_eq a).symm ▸ a.1.fiber))
    rw [Over.comp_left] at h1
    exact h1
  have htarget_obj : ∀ {R : Scheme.{0}}
      (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
      y = ULiftHom.objUp.{1, 1} ⟨⟨tst y⟩⟩ := by
    intro R y
    have h1 : ULiftHom.objDown.{1, 1} y =
        (⟨⟨tst y⟩⟩ : (((schemeStack S.left).toSchPseudofunctor).obj ⟨op R⟩)) := by
      apply ULift.ext
      apply Discrete.ext
      rfl
    exact (objUp_objDown y).symm.trans (congrArg ULiftHom.objUp.{1, 1} h1)
  have htarget_pull : ∀ {R R' : Scheme.{0}} (h : R' ⟶ R)
      (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
      tst ((((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).map h.op.toLoc).toFunctor.obj y) =
        h ≫ tst y := by
    intro R R' h y
    obtain ⟨α, rfl⟩ : ∃ α : R ⟶ S.left, y = ULiftHom.objUp.{1, 1} ⟨⟨α⟩⟩ := ⟨tst y, htarget_obj y⟩
    rfl
  have htst_of_hom : ∀ {R : Scheme.{0}}
      {y z : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)}
      (ψ : y ⟶ z), tst y = tst z := by
    intro R y z ψ
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((ULiftHom.down).map ψ)
  have hHS_sub : ∀ {B : Over (Spec (.of ℂ))} {x y : (HS.obj ⟨op B⟩)} (f g : x ⟶ y), f = g := by
    intro B x y f g
    apply ULift.ext
    exact Discrete.hom_eq
  have hsrc_sub : ∀ {R : Scheme.{0}} {a b : (totalProj HS).Fiber R} (φ ψ : a ⟶ b), φ = ψ := by
    intro R a b φ ψ
    apply SliceExtension.hom_ext
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · apply Over.OverMorphism.ext
      have hφ := φ.2
      have hψ := ψ.2
      have eφ := IsHomLift.fac' (totalProj HS) (𝟙 R) φ.1
      have eψ := IsHomLift.fac' (totalProj HS) (𝟙 R) ψ.1
      simp at eφ eψ
      exact eφ.trans eψ.symm
    · exact hHS_sub _ _
  have hcomp_mk : ∀ {R : Scheme.{0}} (g : R ⟶ Spec (.of ℂ)) (p : (HS.obj ⟨op (Over.mk g)⟩)),
      αext (SliceExtension.mk g p) =
        (pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} p)).left :=
    fun g p => rfl
  have hcomp_fwd : ∀ {R : Scheme.{0}} (g : R ⟶ Spec (.of ℂ)) (p : (HS.obj ⟨op (Over.mk g)⟩)),
      ULiftHom.objUp.{1, 1} (show ULift.{1} (Discrete (R ⟶ S.left)) from ⟨⟨αext (SliceExtension.mk g p)⟩⟩) =
        ULiftHom.objUp.{1, 1} (show ULift.{1} (Discrete (R ⟶ S.left)) from ⟨⟨(pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} p)).left⟩⟩) :=
    fun {R} g p => congrArg (fun α => ULiftHom.objUp.{1, 1} (show ULift.{1} (Discrete (R ⟶ S.left)) from ⟨⟨α⟩⟩)) (hcomp_mk g p)
  exact ⟨hbase_mk, hhom, hpull, htarget_obj, htarget_pull, htst_of_hom, hsrc_sub, hcomp_fwd⟩

/-- Inverse computations for the slice extension of the representable of `S`: the inverse
construction is two-sided inverse to extraction, and it is compatible with pullback. -/
private theorem sliceExtensionRepresentableAuxB (S : Over (Spec (.of ℂ))) :
    let HS : Pseudofunctor (LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) Cat.{1, 1} :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
    let E : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), Over.mk (SliceExtension.g a) ⟶ S :=
      fun a => pt (yoneda.obj S)
        (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk (SliceExtension.g a))⟩) from
          (SliceExtension.base_eq a).symm ▸ a.1.fiber))
    let αext : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), R ⟶ S.left :=
      fun a => (E a).left
    let tst : ∀ {R : Scheme.{0}}
        (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)), R ⟶ S.left :=
      fun y => pt (yoneda.obj S.left) (ULiftHom.objDown.{1, 1} y)
    let pointOf : ∀ {R : Scheme.{0}} (α : R ⟶ S.left), (HS.obj ⟨op (Over.mk (α ≫ S.hom))⟩) :=
      fun α => ULiftHom.objUp.{1, 1} (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj
        ⟨op (Over.mk (α ≫ S.hom))⟩) from ⟨⟨Over.homMk α rfl⟩⟩)
    let fwdObj : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R),
        (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩) :=
      fun a => ULiftHom.objUp.{1, 1} ⟨⟨αext a⟩⟩
    let invObj : ∀ {R : Scheme.{0}}
        (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
        (totalProj HS).Fiber R :=
      fun y => SliceExtension.mk (tst y ≫ S.hom) (pointOf (tst y))
    (∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), invObj (fwdObj a) = a) ∧
    (∀ {R : Scheme.{0}}
        (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
      fwdObj (invObj y) = y) ∧
    (∀ {R R' : Scheme.{0}} (h : R' ⟶ R) (a : (totalProj HS).Fiber R),
      fwdObj ((SliceExtension.pull h).obj a) =
        ((((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).map h.op.toLoc).toFunctor.obj
          (fwdObj a))) ∧
    (∀ {R : Scheme.{0}}
        {y z : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)},
      tst y = tst z → invObj y = invObj z) ∧
    (∀ {R : Scheme.{0}}
        {x y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)}
        (f g : x ⟶ y), f = g) := by
  dsimp only
  let HS : Pseudofunctor (LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) Cat.{1, 1} :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
  let E : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), Over.mk (SliceExtension.g a) ⟶ S :=
    fun a => pt (yoneda.obj S)
      (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk (SliceExtension.g a))⟩) from
        (SliceExtension.base_eq a).symm ▸ a.1.fiber))
  let αext : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), R ⟶ S.left :=
    fun a => (E a).left
  let tst : ∀ {R : Scheme.{0}}
      (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)), R ⟶ S.left :=
    fun y => pt (yoneda.obj S.left) (ULiftHom.objDown.{1, 1} y)
  let pointOf : ∀ {R : Scheme.{0}} (α : R ⟶ S.left), (HS.obj ⟨op (Over.mk (α ≫ S.hom))⟩) :=
    fun α => ULiftHom.objUp.{1, 1} (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj
      ⟨op (Over.mk (α ≫ S.hom))⟩) from ⟨⟨Over.homMk α rfl⟩⟩)
  let fwdObj : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R),
      (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩) :=
    fun a => ULiftHom.objUp.{1, 1} ⟨⟨αext a⟩⟩
  let invObj : ∀ {R : Scheme.{0}}
      (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
      (totalProj HS).Fiber R :=
    fun y => SliceExtension.mk (tst y ≫ S.hom) (pointOf (tst y))
  have hA := sliceExtensionRepresentableAuxA S
  dsimp only at hA
  obtain ⟨-, -, hpullA, htarget_objA, htarget_pullA, -, -, -⟩ := hA
  have hcast : ∀ {R : Scheme.{0}} {G g : R ⟶ Spec (.of ℂ)} (h : G = g) (f : Over.mk G ⟶ S),
      ((congrArg Over.mk h) ▸ f).left = f.left := by
    intro R G g h f
    cases h
    rfl
  have hpt_cast : ∀ {R : Scheme.{0}} {G g : R ⟶ Spec (.of ℂ)} (h : G = g)
      (p : (HS.obj ⟨op (Over.mk G)⟩)),
      pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} ((congrArg Over.mk h) ▸ p)) =
        (congrArg Over.mk h) ▸ pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} p) := by
    intro R G g h p
    cases h
    rfl
  have hmk_cast : ∀ {R : Scheme.{0}} {G g : R ⟶ Spec (.of ℂ)} (h : G = g)
      (p : (HS.obj ⟨op (Over.mk G)⟩)),
      SliceExtension.mk G p = SliceExtension.mk g ((congrArg Over.mk h) ▸ p) := by
    intro R G g h p
    cases h
    rfl
  have hinv_fwd : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R),
      invObj (fwdObj a) = a := by
    intro R a
    rcases a with ⟨A, hA⟩
    rcases A with ⟨B, x⟩
    change B.left = R at hA
    cases hA
    rcases B with ⟨R, _, g⟩
    show SliceExtension.mk ((pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x)).left ≫ S.hom)
        (pointOf (pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x)).left) =
      SliceExtension.mk g x
    have hw : (pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x)).left ≫ S.hom = g :=
      Over.w (pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x))
    have hxcast : (show (HS.obj ⟨op (Over.mk g)⟩) from (congrArg Over.mk hw) ▸
        pointOf (pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x)).left) = x := by
      apply ULiftHom.objEquiv.{1, 1}.symm.injective
      apply ULift.ext
      apply Discrete.ext
      show pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk g)⟩) from
          (congrArg Over.mk hw) ▸ pointOf (pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x)).left)) =
        pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x)
      calc pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk g)⟩) from
            (congrArg Over.mk hw) ▸ pointOf (pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x)).left)) =
          (congrArg Over.mk hw) ▸
            Over.homMk (pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x)).left rfl :=
        hpt_cast hw _
        _ = pt (yoneda.obj S) (ULiftHom.objDown.{1, 1} x) :=
          Over.OverMorphism.ext (hcast hw _)
    exact (hmk_cast hw _).trans (congrArg (SliceExtension.mk g) hxcast)
  have hfwd_inv : ∀ {R : Scheme.{0}}
      (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
      fwdObj (invObj y) = y := by
    intro R y
    obtain ⟨α, rfl⟩ : ∃ α : R ⟶ S.left, y = ULiftHom.objUp.{1, 1} ⟨⟨α⟩⟩ := ⟨tst y, htarget_objA y⟩
    rfl
  have hnat_obj : ∀ {R R' : Scheme.{0}} (h : R' ⟶ R) (a : (totalProj HS).Fiber R),
      fwdObj ((SliceExtension.pull h).obj a) =
        ((((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).map h.op.toLoc).toFunctor.obj
          (fwdObj a)) := by
    intro R R' h a
    have key : αext ((SliceExtension.pull h).obj a) =
        tst ((((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).map h.op.toLoc).toFunctor.obj
          (fwdObj a)) :=
      (hpullA h a).trans (htarget_pullA h (fwdObj a)).symm
    exact (congrArg (fun α => (ULiftHom.objUp.{1, 1} ⟨⟨α⟩⟩ :
        (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R'⟩))) key).trans
      (htarget_objA _).symm
  have htgt_sub : ∀ {R : Scheme.{0}}
      {x y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)}
      (f g : x ⟶ y), f = g := by
    intro R x y f g
    apply ULift.ext
    exact Discrete.hom_eq
  have hinvObj_eq : ∀ {R : Scheme.{0}}
      {y z : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)},
      tst y = tst z → invObj y = invObj z := by
    intro R y z h
    show SliceExtension.mk (tst y ≫ S.hom) (pointOf (tst y)) =
      SliceExtension.mk (tst z ≫ S.hom) (pointOf (tst z))
    rw [h]
  exact ⟨hinv_fwd, hfwd_inv, hnat_obj, hinvObj_eq, htgt_sub⟩

/-- Generic thin-fibre assembly: object maps between fibres of two pseudofunctors on schemes,
preserving morphisms, mutually inverse on objects, unique fibre morphisms, and compatible
with pullback, give a strong transformation with equivalence components. -/
private theorem sliceExtensionRepresentableAssembly
    {F G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{1, 1}}
    (fwdObj : ∀ {R : Scheme.{0}}, F.obj ⟨op R⟩ → G.obj ⟨op R⟩)
    (invObj : ∀ {R : Scheme.{0}}, G.obj ⟨op R⟩ → F.obj ⟨op R⟩)
    (hhom : ∀ {R : Scheme.{0}} {a b : F.obj ⟨op R⟩} (φ : a ⟶ b), fwdObj a = fwdObj b)
    (hinv_hom : ∀ {R : Scheme.{0}} {y z : G.obj ⟨op R⟩} (ψ : y ⟶ z), invObj y = invObj z)
    (hsrc_sub : ∀ {R : Scheme.{0}} {a b : F.obj ⟨op R⟩} (φ ψ : a ⟶ b), φ = ψ)
    (htgt_sub : ∀ {R : Scheme.{0}} {y z : G.obj ⟨op R⟩} (φ ψ : y ⟶ z), φ = ψ)
    (hinv_fwd : ∀ {R : Scheme.{0}} (a : F.obj ⟨op R⟩), invObj (fwdObj a) = a)
    (hfwd_inv : ∀ {R : Scheme.{0}} (y : G.obj ⟨op R⟩), fwdObj (invObj y) = y)
    (hnat_obj : ∀ {R R' : Scheme.{0}} (h : R' ⟶ R) (a : F.obj ⟨op R⟩),
      fwdObj (((F.map h.op.toLoc).toFunctor).obj a) =
        (((G.map h.op.toLoc).toFunctor).obj (fwdObj a))) :
    ∃ (represent : F.StrongTrans G),
      (∀ (R : Scheme.{0}), (represent.app ⟨op R⟩).toFunctor.IsEquivalence) ∧
      (∀ {R : Scheme.{0}} (a : F.obj ⟨op R⟩),
        (represent.app ⟨op R⟩).toFunctor.obj a = fwdObj a) := by
  let fwd : ∀ (R : Scheme.{0}), F.obj ⟨op R⟩ ⥤ G.obj ⟨op R⟩ :=
    fun R => {
      obj := fun a => fwdObj a
      map := fun {a b} φ => eqToHom (hhom φ)
      map_id := fun a => htgt_sub _ _
      map_comp := fun φ ψ => htgt_sub _ _ }
  let invf : ∀ (R : Scheme.{0}), G.obj ⟨op R⟩ ⥤ F.obj ⟨op R⟩ :=
    fun R => {
      obj := fun y => invObj y
      map := fun {y z} ψ => eqToHom (hinv_hom ψ)
      map_id := fun y => hsrc_sub _ _
      map_comp := fun ψ θ => hsrc_sub _ _ }
  refine ⟨{
    app := fun T => Functor.toCatHom (fwd T.as.unop)
    naturality := fun {T U} f => Cat.Hom.isoMk (NatIso.ofComponents
      (fun a => eqToIso (hnat_obj f.as.unop a))
      (fun φ => htgt_sub _ _))
    naturality_naturality := fun {_a _b _f _g} _θ => by
      ext x
      exact htgt_sub _ _
    naturality_id := fun _T => by
      ext x
      exact htgt_sub _ _
    naturality_comp := fun {_a _b _c} _f _g => by
      ext x
      exact htgt_sub _ _
  }, ?_, ?_⟩
  · intro R
    apply Functor.IsEquivalence.mk' (invf R)
    · exact NatIso.ofComponents (fun a => eqToIso (hinv_fwd a).symm) (fun φ => hsrc_sub _ _)
    · exact NatIso.ofComponents (fun y => eqToIso (hfwd_inv y)) (fun ψ => htgt_sub _ _)
  · intro R a
    rfl

/-- Extending the relative representable of a scheme over `Spec ℂ` gives its scheme stack. -/
@[blueprint "slice_extension_representable_scheme_stack"]
theorem sliceExtensionRepresentableSchemeStack (S : Over (Spec (.of ℂ))) :
    let B := Over (Spec (.of ℂ))
    let h := fun T : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift
    let absolute := fun T : Scheme.{0} =>
      (schemeStack T).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R T : Scheme.{0}} (b : R ⟶ T) =>
      (show (absolute T).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let arrow := fun {R T : B} (x : (h T).obj ⟨op R⟩) =>
      pt (yoneda.obj T) (T := R) (ULiftHom.objDown.{1, 0} x)
    ∃ (represent : (sliceExtension (h S)).StrongTrans (absolute S.left)),
      (∀ (R : Scheme.{0}),
        (represent.app ⟨op R⟩).toFunctor.IsEquivalence) ∧
      (∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
          (p : (h S).obj ⟨op (Over.mk g)⟩),
        (represent.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
          absolutePoint (arrow p).left) := by
  dsimp only
  let HS : Pseudofunctor (LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) Cat.{1, 1} :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift.{1}
  let E : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), Over.mk (SliceExtension.g a) ⟶ S :=
    fun a => pt (yoneda.obj S)
      (ULiftHom.objDown.{1, 1} (show (HS.obj ⟨op (Over.mk (SliceExtension.g a))⟩) from
        (SliceExtension.base_eq a).symm ▸ a.1.fiber))
  let αext : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R), R ⟶ S.left :=
    fun a => (E a).left
  let tst : ∀ {R : Scheme.{0}}
      (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)), R ⟶ S.left :=
    fun y => pt (yoneda.obj S.left) (ULiftHom.objDown.{1, 1} y)
  let pointOf : ∀ {R : Scheme.{0}} (α : R ⟶ S.left), (HS.obj ⟨op (Over.mk (α ≫ S.hom))⟩) :=
    fun α => ULiftHom.objUp.{1, 1} (show ((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj
      ⟨op (Over.mk (α ≫ S.hom))⟩) from ⟨⟨Over.homMk α rfl⟩⟩)
  let fwdObj : ∀ {R : Scheme.{0}} (a : (totalProj HS).Fiber R),
      (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩) :=
    fun a => ULiftHom.objUp.{1, 1} ⟨⟨αext a⟩⟩
  let invObj : ∀ {R : Scheme.{0}}
      (y : (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩)),
      (totalProj HS).Fiber R :=
    fun y => SliceExtension.mk (tst y ≫ S.hom) (pointOf (tst y))
  have hA := sliceExtensionRepresentableAuxA S
  dsimp only at hA
  obtain ⟨_, hhom, _, _, _, htst_of_hom, hsrc_sub, hmk⟩ := hA
  have hB := sliceExtensionRepresentableAuxB S
  dsimp only at hB
  obtain ⟨hinv_fwd, hfwd_inv, hnat_obj, hinvObj_eq, htgt_sub⟩ := hB
  obtain ⟨represent, hequiv, hrepobj⟩ := sliceExtensionRepresentableAssembly
    (F := sliceExtension HS)
    (G := (schemeStack S.left).toSchPseudofunctor.comp catULift.{1})
    (fwdObj := fun {R} a => fwdObj a)
    (invObj := fun {R} y => invObj y)
    (hhom := fun {R} {a b} φ => congrArg
      (fun α => (ULiftHom.objUp.{1, 1} ⟨⟨α⟩⟩ :
        (((schemeStack S.left).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩))) (hhom φ))
    (hinv_hom := fun {R} {y z} ψ => hinvObj_eq (htst_of_hom ψ))
    (hsrc_sub := fun {R} {a b} φ ψ => hsrc_sub φ ψ)
    (htgt_sub := fun {R} {y z} φ ψ => htgt_sub φ ψ)
    (hinv_fwd := fun {R} a => hinv_fwd a)
    (hfwd_inv := fun {R} y => hfwd_inv y)
    (hnat_obj := fun {R R'} h a => hnat_obj h a)
  refine ⟨represent, hequiv, ?_⟩
  intro R g p
  exact (hrepobj (SliceExtension.mk g p)).trans (hmk g p)

end HodgeAtoms.Stack

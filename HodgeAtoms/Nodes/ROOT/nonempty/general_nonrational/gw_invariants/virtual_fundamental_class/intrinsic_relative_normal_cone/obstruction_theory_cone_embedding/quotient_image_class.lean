module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_quasi_iso_slice_fp_steps
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.quotient_lift_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws
import Mathlib.CategoryTheory.Functor.Const
import StacksFrontier.CategoryTheory.Sites.AbelianSheavesAbelian

public section

universe w
open CategoryTheory Limits Opposite
namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (kernel.map d d' φ₀ φ₁ comm))
    (hcoker : Mono (cokernel.map d d' φ₀ φ₁ comm.symm))
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d'))

include hker hcoker in
theorem quotient_image_of_local_classes
    (hc : ∀ (V : Over U) (p : y.torsor.sheaf.obj.obj (op V)),
      ∃ c : (cokernel d).obj.obj (op V.left),
        (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op V.left) c =
          (cokernel.π d').hom.app (op V.left) (y.toB V p)) :
    let restrict := J.overPullback AddCommGrpCat U
    (QuotientObject.pushforward (restrict.map φ₀) (restrict.map φ₁)
      (restrict.map_commSq (CommSq.mk comm)).w).essImage y := by
  intro restrict
  have hcov := twoTermEssSurjFpSheaf_coversTop_of_class φ₀ φ₁ comm U y hc
  have hbij := twoTermEssSurjFpSheaf_bijective_of_mono φ₀ φ₁ comm hker hcoker U y
  have hmap := twoTermEssSurjFpTorsor_map_smul_slice φ₀ φ₁ comm U y
  let hx : QuotientObject (J.over U) (A.over U) (B.over U) (restrict.map d) :=
    { torsor := twoTermEssSurjFpTorsor (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w y hcov hbij hmap
      toB := fun W q => q.1.2
      toB_natural := by
        intro W V f q
        rfl
      equivariant := by
        intro W a q
        change (twoTermEssSurjFpSmulAdd (restrict.map φ₀) (restrict.map φ₁)
          (restrict.map_commSq (CommSq.mk comm)).w y
          ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd a))).toAdd q).1.2 =
          (restrict.map d).hom.app (op W) a + q.1.2
        rw [(abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm_apply_apply, toAdd_ofAdd]
        rfl
    }
  refine ⟨hx, ?_⟩
  obtain ⟨e, -⟩ := QuotientObject.exists_pushforward_iso_of_sections
    (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w
    ((Functor.const C).obj hx) ((Functor.const C).obj y)
    (fun _ _ q => q.1.1) (by intros; rfl) (by
      intro _ W a q
      change (twoTermEssSurjFpSmulAdd (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w y
        ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
            (Multiplicative.ofAdd a))).toAdd q).1.1 = _
      rw [MulEquiv.symm_apply_apply]
      rfl) (fun _ _ q => q.2) (by intros; rfl)
  exact ⟨e.app U⟩

include hker hcoker in
theorem quotient_image_iff_class :
    (QuotientObject.slicePushforward φ₀ φ₁ comm U).essImage y ↔
    ∃ c, (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op U) c = quotientObjectClass U y := by
  constructor
  · rintro ⟨x, ⟨e⟩⟩
    exact ⟨quotientObjectClass U x, (quotientObjectClass_slicePushforward φ₀ φ₁ comm U x).symm.trans
      (quotientObjectClass_eq_of_hom U e.hom)⟩
  · rintro ⟨c, hc⟩
    apply quotient_image_of_local_classes φ₀ φ₁ comm hker hcoker U y
    intro V p
    let m := cokernel.map d d' φ₀ φ₁ comm.symm
    refine ⟨(cokernel d).obj.map V.hom.op c, ?_⟩
    exact (ConcreteCategory.congr_hom (m.hom.naturality V.hom.op) c).trans
      ((congrArg ((cokernel d').obj.map V.hom.op) hc).trans (quotientObjectClass_spec U y V p).symm)

end HodgeAtoms.Stack

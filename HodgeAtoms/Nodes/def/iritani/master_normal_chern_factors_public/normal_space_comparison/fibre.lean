module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Hironaka.Algebra.RegularSmooth.Stalk

public section

open AlgebraicGeometry CategoryTheory Topology
open scoped AlgebraicGeometry Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

/-- Evaluation of a regular function at complex points in the open over `U`. -/
theorem evaluate_of_mem {Y : Over (Spec (CommRingCat.of ℂ))} (U : Y.left.Opens)
    (s : Γ(Y.left, U)) (w : ComplexPoint Y) (hw : w.underlying ∈ U) :
    Point.evaluate U s w =
      w.stalkHom (Y.left.presheaf.germ U w.underlying hw s) := by
  rw [Point.evaluate, dite_eq_left hw]

/-- The data of a representative of a germ of a regular function at a complex point: an
open subset `U` containing the point and a section `s` on `U` whose germ at the point is `α`. -/
structure GermRepresentative {Y : Over (Spec (CommRingCat.of ℂ))} (w : ComplexPoint Y)
    (α : Y.left.presheaf.stalk w.underlying) where
  U : Y.left.Opens
  hU : w.underlying ∈ U
  s : Γ(Y.left, U)
  hs : Y.left.presheaf.germ U w.underlying hU s = α

noncomputable def germRep {Y : Over (Spec (CommRingCat.of ℂ))} (w : ComplexPoint Y)
    (α : Y.left.presheaf.stalk w.underlying) : GermRepresentative w α :=
  ⟨(TopCat.Presheaf.exists_germ_eq Y.left.presheaf α).choose,
    (TopCat.Presheaf.exists_germ_eq Y.left.presheaf α).choose_spec.choose,
    (TopCat.Presheaf.exists_germ_eq Y.left.presheaf α).choose_spec.choose_spec.choose,
    (TopCat.Presheaf.exists_germ_eq Y.left.presheaf α).choose_spec.choose_spec.choose_spec⟩

/-- The derivative of a germ of a regular function at a complex point in direction `v`,
computed from a chosen representing section. -/
noncomputable def germDerivFun {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (α : Y.left.presheaf.stalk w.underlying) : ℂ :=
  mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
    (fun x => Point.evaluate (germRep w α).U (germRep w α).s x) w v

theorem germDerivFun_eq {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (α : Y.left.presheaf.stalk w.underlying)
    (U : Y.left.Opens) (hU : w.underlying ∈ U) (s : Γ(Y.left, U))
    (hs : Y.left.presheaf.germ U w.underlying hU s = α) :
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) (fun x => Point.evaluate U s x) w v =
      germDerivFun d w v α := by
  obtain ⟨V, hxV, iVU, iVU₀, hres⟩ := Y.left.presheaf.germ_eq w.underlying hU
    (germRep w α).hU s (germRep w α).s (by rw [hs, (germRep w α).hs])
  have hwV : w ∈ Point.overOpen V := hxV
  have hev : (fun x => Point.evaluate U s x) =ᶠ[𝓝 w]
      (fun x => Point.evaluate (germRep w α).U (germRep w α).s x) := by
    filter_upwards [(Point.isOpen_overOpen V).mem_nhds hwV] with x hx
    rw [Point.evaluate_res iVU.le s x hx, Point.evaluate_res iVU₀.le (germRep w α).s x hx,
      show homOfLE iVU.le = iVU from Subsingleton.elim _ _,
      show homOfLE iVU₀.le = iVU₀ from Subsingleton.elim _ _, hres]
  exact Filter.EventuallyEq.mfderiv_apply_eq hev v

theorem evaluate_add_of_mem {Y : Over (Spec (CommRingCat.of ℂ))} (U : Y.left.Opens)
    (s t : Γ(Y.left, U)) (w : ComplexPoint Y) (hw : w.underlying ∈ U) :
    Point.evaluate U (s + t) w = Point.evaluate U s w + Point.evaluate U t w := by
  rw [evaluate_of_mem _ _ _ hw, evaluate_of_mem _ _ _ hw, evaluate_of_mem _ _ _ hw]
  simp [map_add]

theorem evaluate_mul_of_mem {Y : Over (Spec (CommRingCat.of ℂ))} (U : Y.left.Opens)
    (s t : Γ(Y.left, U)) (w : ComplexPoint Y) (hw : w.underlying ∈ U) :
    Point.evaluate U (s * t) w = Point.evaluate U s w * Point.evaluate U t w := by
  rw [evaluate_of_mem _ _ _ hw, evaluate_of_mem _ _ _ hw, evaluate_of_mem _ _ _ hw]
  simp [map_mul]

theorem germDerivFun_add {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (α β : Y.left.presheaf.stalk w.underlying) :
    germDerivFun d w v (α + β) = germDerivFun d w v α + germDerivFun d w v β := by
  set A := germRep w α with hA
  set B := germRep w β with hB
  have hwAB : w.underlying ∈ A.U ⊓ B.U := ⟨A.hU, B.hU⟩
  have hs : Y.left.presheaf.germ (A.U ⊓ B.U) w.underlying hwAB
      (Y.left.presheaf.map (homOfLE inf_le_left).op A.s +
        Y.left.presheaf.map (homOfLE inf_le_right).op B.s) = α + β := by
    simp [map_add, TopCat.Presheaf.germ_res_apply, A.hs, B.hs]
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
      (fun x => Point.evaluate (A.U ⊓ B.U)
        (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) x) w :=
    mdifferentiableAt_evaluate w _ hwAB _
  have h2 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
      (fun x => Point.evaluate (A.U ⊓ B.U)
        (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) w :=
    mdifferentiableAt_evaluate w _ hwAB _
  have hev : (fun x => Point.evaluate (A.U ⊓ B.U)
        (Y.left.presheaf.map (homOfLE inf_le_left).op A.s +
          Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) =ᶠ[𝓝 w]
      (fun x => Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) x +
        Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) := by
    filter_upwards [(Point.isOpen_overOpen (A.U ⊓ B.U)).mem_nhds hwAB] with x hx
    exact evaluate_add_of_mem _ _ _ x (show x.underlying ∈ A.U ⊓ B.U from hx)
  have step1 : germDerivFun d w v (α + β) =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_left).op A.s +
            Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) w v :=
    (germDerivFun_eq d w v (α + β) _ hwAB _ hs).symm
  have e1 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) x) w v =
      germDerivFun d w v α :=
    germDerivFun_eq d w v α _ hwAB _ (by
      simp [TopCat.Presheaf.germ_res_apply, A.hs])
  have e2 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) w v =
      germDerivFun d w v β :=
    germDerivFun_eq d w v β _ hwAB _ (by
      simp [TopCat.Presheaf.germ_res_apply, B.hs])
  have step2 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_left).op A.s +
            Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) w v =
      germDerivFun d w v α + germDerivFun d w v β := by
    rw [Filter.EventuallyEq.mfderiv_apply_eq hev]
    exact (congrFun (congrArg DFunLike.coe (HasMFDerivAt.add h1.hasMFDerivAt h2.hasMFDerivAt).mfderiv) v).trans
      (congrArg₂ (fun x y : ℂ => x + y)
        (show (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
            (fun x => Point.evaluate (A.U ⊓ B.U)
              (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) x) w v : ℂ) =
          germDerivFun d w v α from e1)
        (show (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
            (fun x => Point.evaluate (A.U ⊓ B.U)
              (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) w v : ℂ) =
          germDerivFun d w v β from e2))
  exact step1.trans step2

theorem germ_algebraMap {Y : Over (Spec (CommRingCat.of ℂ))} (w : ComplexPoint Y)
    (U : Y.left.Opens) (hU : w.underlying ∈ U) (c : ℂ) :
    Y.left.presheaf.germ U w.underlying hU
        (@algebraMap ℂ Γ(Y.left, U) _ _ (overSpecAlgebra Y U) c) =
      @algebraMap ℂ (Y.left.presheaf.stalk w.underlying) _ _
        (Y.hom.stalkAlgebra w.underlying) c := by
  calc Y.left.presheaf.germ U w.underlying hU
        (@algebraMap ℂ Γ(Y.left, U) _ _ (overSpecAlgebra Y U) c)
      = Y.left.presheaf.germ (Y.hom ⁻¹ᵁ ⊤) w.underlying (by simp)
          (Y.hom.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
        show Y.left.presheaf.germ U w.underlying hU
            (Y.left.presheaf.map (homOfLE (by simp : U ≤ Y.hom ⁻¹ᵁ ⊤)).op
              (Y.hom.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c))) = _
        exact TopCat.Presheaf.germ_res_apply ..
    _ = @algebraMap ℂ (Y.left.presheaf.stalk w.underlying) _ _
          (Y.hom.stalkAlgebra w.underlying) c := rfl

theorem evaluate_overSpecAlgebraMap {Y : Over (Spec (CommRingCat.of ℂ))}
    (U : Y.left.Opens) (c : ℂ) (w : ComplexPoint Y) (hw : w.underlying ∈ U) :
    Point.evaluate U (@algebraMap ℂ Γ(Y.left, U) _ _ (overSpecAlgebra Y U) c) w = c := by
  rw [evaluate_of_mem _ _ _ hw, germ_algebraMap w U hw c]
  have hyΓ : Y.left.presheaf.germ ⊤ w.underlying trivial ≫ w.stalkHom =
      w.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
    convert! (Scheme.germ_stalkClosedPointTo w.left ⊤ trivial) using 1
  have hstalk : ∀ t : Γ(Spec (CommRingCat.of ℂ), ⊤),
      w.stalkHom (Y.left.presheaf.germ ⊤ w.underlying trivial
        (Y.hom.appTop t)) = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (w.left.appTop (Y.hom.appTop t)) := by
    intro t
    rw [← CategoryTheory.ConcreteCategory.comp_apply, hyΓ,
      CategoryTheory.ConcreteCategory.comp_apply]
  show w.stalkHom (@algebraMap ℂ (Y.left.presheaf.stalk w.underlying) _ _
      (Y.hom.stalkAlgebra w.underlying) c) = c
  have h1 : @algebraMap ℂ (Y.left.presheaf.stalk w.underlying) _ _
        (Y.hom.stalkAlgebra w.underlying) c =
      Y.left.presheaf.germ ⊤ w.underlying trivial
        (Y.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
    show Y.left.presheaf.germ (Y.hom ⁻¹ᵁ ⊤) w.underlying (by simp)
        (Y.hom.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) = _
    have hpre : Y.hom ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) = ⊤ := by
      ext x
      simp
    congr 1
  rw [h1, hstalk]
  nth_rewrite 2 [← CategoryTheory.ConcreteCategory.comp_apply]
  rw [← Scheme.Hom.comp_appTop, w.w]
  show (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) = c
  rw [← CategoryTheory.ConcreteCategory.comp_apply, Iso.inv_hom_id]
  rfl

theorem germDerivFun_smul {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (c : ℂ)
    (α : Y.left.presheaf.stalk w.underlying) :
    letI : Algebra ℂ (Y.left.presheaf.stalk w.underlying) :=
      Y.hom.stalkAlgebra w.underlying
    germDerivFun d w v (c • α) = c • germDerivFun d w v α := by
  letI : Algebra ℂ (Y.left.presheaf.stalk w.underlying) :=
    Y.hom.stalkAlgebra w.underlying
  set A := germRep w α with hA
  have hs : Y.left.presheaf.germ A.U w.underlying A.hU
      ((@algebraMap ℂ Γ(Y.left, A.U) _ _ (overSpecAlgebra Y A.U) c) * A.s) = c • α := by
    rw [map_mul, germ_algebraMap w A.U A.hU c, A.hs, Algebra.smul_def]
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
      (fun x => Point.evaluate A.U A.s x) w :=
    mdifferentiableAt_evaluate w A.U A.hU A.s
  have hev : (fun x => Point.evaluate A.U
        ((@algebraMap ℂ Γ(Y.left, A.U) _ _ (overSpecAlgebra Y A.U) c) * A.s) x) =ᶠ[𝓝 w]
      (fun x => c * Point.evaluate A.U A.s x) := by
    filter_upwards [(Point.isOpen_overOpen A.U).mem_nhds A.hU] with x hx
    rw [evaluate_mul_of_mem _ _ _ x (show x.underlying ∈ A.U from hx),
      evaluate_overSpecAlgebraMap A.U c x (show x.underlying ∈ A.U from hx)]
  have step1 : germDerivFun d w v (c • α) =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate A.U
          ((@algebraMap ℂ Γ(Y.left, A.U) _ _ (overSpecAlgebra Y A.U) c) * A.s) x) w v :=
    (germDerivFun_eq d w v (c • α) A.U A.hU _ hs).symm
  have step2 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate A.U
          ((@algebraMap ℂ Γ(Y.left, A.U) _ _ (overSpecAlgebra Y A.U) c) * A.s) x) w v =
      c • germDerivFun d w v α := by
    rw [Filter.EventuallyEq.mfderiv_apply_eq hev]
    exact (congrFun (congrArg DFunLike.coe
      (HasMFDerivAt.const_smul h1.hasMFDerivAt c).mfderiv) v).trans (by
      show (c • (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
          (fun x => Point.evaluate A.U A.s x) w v : ℂ)) =
        c • germDerivFun d w v α
      rw [germDerivFun_eq d w v α A.U A.hU A.s A.hs]
      rfl)
  exact step1.trans step2

theorem germDerivFun_mul {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (α β : Y.left.presheaf.stalk w.underlying) :
    letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
    germDerivFun d w v (α * β) =
      α • germDerivFun d w v β + β • germDerivFun d w v α := by
  letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
  set A := germRep w α with hA
  set B := germRep w β with hB
  have hwAB : w.underlying ∈ A.U ⊓ B.U := ⟨A.hU, B.hU⟩
  have hs : Y.left.presheaf.germ (A.U ⊓ B.U) w.underlying hwAB
      ((Y.left.presheaf.map (homOfLE inf_le_left).op A.s) *
        (Y.left.presheaf.map (homOfLE inf_le_right).op B.s)) = α * β := by
    simp [map_mul, TopCat.Presheaf.germ_res_apply, A.hs, B.hs]
  have h1 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
      (fun x => Point.evaluate (A.U ⊓ B.U)
        (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) x) w :=
    mdifferentiableAt_evaluate w _ hwAB _
  have h2 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
      (fun x => Point.evaluate (A.U ⊓ B.U)
        (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) w :=
    mdifferentiableAt_evaluate w _ hwAB _
  have hev : (fun x => Point.evaluate (A.U ⊓ B.U)
        ((Y.left.presheaf.map (homOfLE inf_le_left).op A.s) *
          (Y.left.presheaf.map (homOfLE inf_le_right).op B.s)) x) =ᶠ[𝓝 w]
      (fun x => Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) x *
        Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) := by
    filter_upwards [(Point.isOpen_overOpen (A.U ⊓ B.U)).mem_nhds hwAB] with x hx
    exact evaluate_mul_of_mem _ _ _ x (show x.underlying ∈ A.U ⊓ B.U from hx)
  have step1 : germDerivFun d w v (α * β) =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate (A.U ⊓ B.U)
          ((Y.left.presheaf.map (homOfLE inf_le_left).op A.s) *
            (Y.left.presheaf.map (homOfLE inf_le_right).op B.s)) x) w v :=
    (germDerivFun_eq d w v (α * β) _ hwAB _ hs).symm
  have evA : Point.evaluate (A.U ⊓ B.U)
      (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) w = w.stalkHom.hom α := by
    rw [evaluate_of_mem _ _ _ hwAB, TopCat.Presheaf.germ_res_apply, A.hs]
  have evB : Point.evaluate (A.U ⊓ B.U)
      (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) w = w.stalkHom.hom β := by
    rw [evaluate_of_mem _ _ _ hwAB, TopCat.Presheaf.germ_res_apply, B.hs]
  have e1 : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) x) w v : ℂ) =
      germDerivFun d w v α :=
    germDerivFun_eq d w v α _ hwAB _ (by
      simp [TopCat.Presheaf.germ_res_apply, A.hs])
  have e2 : (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) w v : ℂ) =
      germDerivFun d w v β :=
    germDerivFun_eq d w v β _ hwAB _ (by
      simp [TopCat.Presheaf.germ_res_apply, B.hs])
  have step2 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
        (fun x => Point.evaluate (A.U ⊓ B.U)
          ((Y.left.presheaf.map (homOfLE inf_le_left).op A.s) *
            (Y.left.presheaf.map (homOfLE inf_le_right).op B.s)) x) w v =
      (Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) w : ℂ) •
        (show ℂ from mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
          (fun x => Point.evaluate (A.U ⊓ B.U)
            (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) x) w v) +
      (Point.evaluate (A.U ⊓ B.U)
          (Y.left.presheaf.map (homOfLE inf_le_right).op B.s) w : ℂ) •
        (show ℂ from mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ)
          (fun x => Point.evaluate (A.U ⊓ B.U)
            (Y.left.presheaf.map (homOfLE inf_le_left).op A.s) x) w v) := by
    rw [Filter.EventuallyEq.mfderiv_apply_eq hev]
    exact congrFun (congrArg DFunLike.coe
      (HasMFDerivAt.mul h1.hasMFDerivAt h2.hasMFDerivAt).mfderiv) v
  refine step1.trans (step2.trans ?_)
  rw [e1, e2, evA, evB]
  rfl

/-- The derivation at a complex point in direction `v`, sending a germ of a regular
function to its derivative in direction `v`. -/
noncomputable def germDerivation {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) :
    letI : Algebra ℂ (Y.left.presheaf.stalk w.underlying) :=
      Y.hom.stalkAlgebra w.underlying
    letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
    Derivation ℂ (Y.left.presheaf.stalk w.underlying) ℂ :=
  letI : Algebra ℂ (Y.left.presheaf.stalk w.underlying) :=
    Y.hom.stalkAlgebra w.underlying
  letI : Algebra (Y.left.presheaf.stalk w.underlying) ℂ := w.stalkHom.hom.toAlgebra
  Derivation.mk' ⟨⟨germDerivFun d w v, germDerivFun_add d w v⟩, germDerivFun_smul d w v⟩
    (germDerivFun_mul d w v)

theorem germDerivation_apply {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (α : Y.left.presheaf.stalk w.underlying) :
    germDerivation d w v α = germDerivFun d w v α := by
  simp [germDerivation, Derivation.mk']

theorem germDerivation_apply_germ {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] (w : ComplexPoint Y)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) w) (α : Y.left.presheaf.stalk w.underlying)
    (U : Y.left.Opens) (hU : w.underlying ∈ U) (s : Γ(Y.left, U))
    (hs : Y.left.presheaf.germ U w.underlying hU s = α) :
    germDerivation d w v α =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) (fun x => Point.evaluate U s x) w v := by
  rw [germDerivation_apply]
  exact (germDerivFun_eq d w v α U hU s hs).symm

end HodgeAtoms

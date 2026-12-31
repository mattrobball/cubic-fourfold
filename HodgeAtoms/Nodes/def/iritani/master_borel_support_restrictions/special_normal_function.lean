module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.RingTheory.DualNumber
import HodgeAtoms.Nodes.«def».iritani.master_blowup.centre_def.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.zero_coordinate
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.infinity_normal_function
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import Hironaka.Scheme.BlowUp.Glue.BlowUp

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Wbl[" X "," I "]" => Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- **The normal function of the strict transform of the zero slice.** On the master blowup there
is an open neighbourhood of the component `X̃` and a holomorphic function on it of torus weight
`1` which vanishes on the component and has nonzero derivative at its points away from the
exceptional divisor. -/
theorem exists_masterSpecial_normal_function
    (X : Over S) [IsProjective X.hom] (I : X.left.IdealSheafData) (g : G[X,I]) (n : ℕ)
    [SmoothOfRelativeDimension n Wbl[X,I].hom] :
    letI := g.action
    let α := masterBlowupIso X I
    letI actWbl : ModObj (Grp.X T) Wbl[X,I] :=
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) α
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Wbl[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let j : Bl[X,I] ⟶ Wbl[X,I] := g.special ≫ α.hom
    ∃ (w : ComplexPoint Wbl[X,I] → ℂ) (U : Set (ComplexPoint Wbl[X,I])), IsOpen U ∧
      (∀ x : ComplexPoint Bl[X,I], Point.map j x ∈ U) ∧
      ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) ω w U ∧
      (∀ x : ComplexPoint Bl[X,I], w (Point.map j x) = 0) ∧
      (∀ x : ComplexPoint Bl[X,I], I.blowUpπ x.underlying ∉
        (I.support : Set X.left) → mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) w (Point.map j x) ≠ 0) ∧
      (∀ (t : ℂˣ) (y : ComplexPoint Wbl[X,I]), y ∈ U → w (t • y) = (t : ℂ) * w y) ∧
      ∀ (t : ℂˣ) (y : ComplexPoint Wbl[X,I]),
        MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (fun y => t • y) y := by
  dsimp only
  letI := g.action
  let α : W[X,I] ≅ Wbl[X,I] := masterBlowupIso X I
  let actWbl : ModObj (Grp.X T) Wbl[X,I] :=
    letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
    ModObj.ofIso (Iso.refl (Grp.X T)) α
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Wbl[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Wbl[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let j : Bl[X,I] ⟶ Wbl[X,I] := g.special ≫ α.hom
  let φ0 : Bl[X,I] ⟶ X := Over.homMk I.blowUpπ rfl
  obtain ⟨D, c, hval, hsurj, heps⟩ := exists_projectiveLine_zero_coordinate
  let ε1 : 𝟙_ (Over S) ⟶ Pline := scalingActionEndpoint (B := S) (0 : Fin 2)
  have h01 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun h => by simpa using congrFun h 0
  have hε1 : (ε1 : ComplexPoint Pline) = vectorToComplexPoint (n := 1) ![1, 0] h01 := by
    refine (scalingActionEndpoint_eq_vector 0).trans ?_
    have : (Pi.single 0 1 : Fin 2 → ℂ) = ![1, 0] := by
      funext i
      fin_cases i <;> simp
    congr 1
  let bl : Wbl[X,I] ⟶ X ⊗ Pline := Over.homMk (C[X,I]).blowUpπ rfl
  let q : Wbl[X,I] ⟶ Pline := bl ≫ snd X Pline
  have hjbl : j ≫ bl = lift φ0 (φ0 ≫ toUnit X ≫ ε1) := by
    rw [show j ≫ bl = g.special ≫ α.hom ≫ bl from Category.assoc _ _ _,
      masterBlowupIso_hom_comp_blowdown, g.special_over, comp_lift, Category.comp_id]
  have hjq : j ≫ q = φ0 ≫ toUnit X ≫ ε1 := by
    rw [show j ≫ q = (j ≫ bl) ≫ snd X Pline from (Category.assoc _ _ _).symm, hjbl,
      lift_snd]
  have hpt : ∀ x : ComplexPoint Bl[X,I], x ≫ φ0 ≫ toUnit X ≫ ε1 = ε1 := by
    intro x
    rw [← Category.assoc, ← Category.assoc, toUnit_unique ((x ≫ φ0) ≫ toUnit X) (𝟙 _),
      Category.id_comp]
  have hqj : ∀ x : ComplexPoint Bl[X,I], Point.map q (Point.map j x) = (ε1 : ComplexPoint Pline) := by
    intro x
    show (x ≫ j) ≫ q = ε1
    rw [Category.assoc, hjq]
    exact hpt x
  let V := q.left ⁻¹ᵁ D
  let c' : Γ((Wbl[X,I]).left, V) := q.left.app D c
  have hw : ∀ y : ComplexPoint Wbl[X,I],
      Point.evaluate V c' y = Point.evaluate D c (Point.map q y) := fun y =>
    (Point.evaluate_map (R := ℂ) q D c y).symm
  have hεD := hval ![1, 0] h01 (by simp)
  have hjU : ∀ x : ComplexPoint Bl[X,I], Point.map j x ∈ (Point.overOpen V : Set (ComplexPoint Wbl[X,I])) := by
    intro x
    show (Point.map q (Point.map j x)).underlying ∈ D
    rw [hqj, hε1]
    exact hεD.1
  have hw0 : ∀ x : ComplexPoint Bl[X,I], Point.evaluate V c' (Point.map j x) = 0 := by
    intro x
    rw [hw, hqj, hε1, hεD.2]
    simp
  refine ⟨fun y => Point.evaluate V c' y, Point.overOpen V, Point.isOpen_overOpen V, hjU,
    contMDiffOn_evaluate V c', hw0, ?_, ?_, ?_⟩
  · intro x hxZ
    let y : ComplexPoint X := x ≫ φ0
    let u : ComplexPoint Wbl[X,I] := Point.map j x
    refine mfderiv_evaluate_ne_zero_of_germ_notMem_sq (n := n) u V (hjU x) c' (hw0 x) ?_
    intro hgerm
    let s : Γ((X ⊗ Pline).left, (snd X Pline).left ⁻¹ᵁ D) := (snd X Pline).left.app D c
    let π := (C[X,I]).blowUpπ
    let p : ComplexPoint (X ⊗ Pline) := lift y (ε1 : ComplexPoint Pline)
    have hp : Point.map bl u = p := by
      show (x ≫ j) ≫ bl = p
      rw [Category.assoc, hjbl, comp_lift, hpt]
    have hπu : π u.underlying = p.underlying := by
      rw [← hp]
      rfl
    have hε1U : p.underlying ∈ (snd X Pline).left ⁻¹ᵁ D := by
      show (Point.map (snd X Pline) p).underlying ∈ D
      have : Point.map (snd X Pline) p = (ε1 : ComplexPoint Pline) := lift_snd _ _
      rw [this, hε1]
      exact hεD.1
    have hsupp : π u.underlying ∉ ((C[X,I]).support : Set (X ⊗ Pline).left) := by
      intro hmem
      let i : Over.mk (I.subschemeι ≫ X.hom) ⟶ X := Over.homMk I.subschemeι rfl
      let m := i ⊗ₘ scalingActionEndpoint (B := S) (0 : Fin 2)
      have hrange : Set.range m.left ⊆
          ((fst X Pline).left ⁻¹' (I.support : Set X.left) : Set (X ⊗ Pline).left) := by
        rintro _ ⟨a, rfl⟩
        have hms : m.left ≫ (fst X Pline).left =
            (fst _ _ : (Over.mk (I.subschemeι ≫ X.hom)) ⊗ 𝟙_ (Over S) ⟶ _).left ≫
              I.subschemeι := by
          rw [← Over.comp_left]
          exact congrArg CommaMorphism.left (CartesianMonoidalCategory.tensorHom_fst i (scalingActionEndpoint (B := S) (0 : Fin 2)))
        show (m.left ≫ (fst X Pline).left) a ∈ (I.support : Set X.left)
        rw [hms, ← I.range_subschemeι]
        exact ⟨_, rfl⟩
      haveI : QuasiCompact m.left := by
        haveI : QuasiCompact (m.left ≫ (X ⊗ Pline).hom) := by
          rw [Over.w m]
          change QuasiCompact (pullback.fst (I.subschemeι ≫ X.hom) (𝟙 (S)) ≫
            (I.subschemeι ≫ X.hom))
          haveI : IsProper X.hom := by infer_instance
          infer_instance
        haveI : IsProper X.hom := by infer_instance
        haveI : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) := inferInstance
        haveI : QuasiSeparated (X ⊗ Pline).hom := by
          change QuasiSeparated (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S) ≫ X.hom)
          infer_instance
        exact QuasiCompact.of_comp m.left (X ⊗ Pline).hom
      have h1 : ((C[X,I]).support : Set (X ⊗ Pline).left) = closure (Set.range m.left) := by
        rw [masterBlowupCentre_def]
        exact Scheme.Hom.support_ker m.left
      rw [h1] at hmem
      have h4 := closure_minimal hrange
        (I.support.isClosed.preimage (fst X Pline).left.continuous) hmem
      rw [hπu] at h4
      have h5 : (Point.map (fst X Pline) p).underlying ∈ (I.support : Set X.left) := h4
      have h6 : Point.map (fst X Pline) p = y := lift_fst _ _
      rw [h6] at h5
      exact hxZ h5
    have hiso : IsIso (π.stalkMap u.underlying) :=
      isIso_stalkMap_of_isBlowUp (Scheme.IdealSheafData.blowUp.isBlowUp (C[X,I])) _ hsupp
    let M := (X ⊗ Pline).left
    let U0 : M.Opens := (snd X Pline).left ⁻¹ᵁ D
    have hπU : π u.underlying ∈ U0 := by
      rw [hπu]
      exact hε1U
    have hg1 : (π.stalkMap u.underlying).hom (M.presheaf.germ U0 (π u.underlying) hπU s) =
        (Wbl[X,I]).left.presheaf.germ V u.underlying (hjU x) c' :=
      Scheme.Hom.germ_stalkMap_apply π U0 u.underlying hπU s
    have hg2 : M.presheaf.germ U0 (π u.underlying) hπU s ∈
        IsLocalRing.maximalIdeal (M.presheaf.stalk (π u.underlying)) ^ 2 := by
      rw [← hg1] at hgerm
      let e : M.presheaf.stalk (π u.underlying) ≃+*
          (Wbl[X,I]).left.presheaf.stalk u.underlying :=
        (asIso (π.stalkMap u.underlying)).commRingCatIsoToRingEquiv
      have hmap : (IsLocalRing.maximalIdeal ((Wbl[X,I]).left.presheaf.stalk u.underlying) ^ 2).map
          (e.symm : (Wbl[X,I]).left.presheaf.stalk u.underlying →+* M.presheaf.stalk (π u.underlying)) =
          IsLocalRing.maximalIdeal (M.presheaf.stalk (π u.underlying)) ^ 2 := by
        rw [Ideal.map_pow]
        congr 1
        exact IsLocalRing.map_ringEquiv_maximalIdeal e.symm
      rw [← hmap]
      have h := Ideal.mem_map_of_mem
        (e.symm : (Wbl[X,I]).left.presheaf.stalk u.underlying →+* M.presheaf.stalk (π u.underlying))
        hgerm
      have h2 : ∀ a, e.symm ((π.stalkMap u.underlying).hom a) = a := fun a => e.symm_apply_apply a
      rw [← h2 (M.presheaf.germ U0 (π u.underlying) hπU s)]
      exact h
    have h01' := h01
    obtain ⟨h0, h0S, h0pt, hh, h0eps⟩ := heps h01
    have hcompat : (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ y.left) ≫ X.hom =
        h0 ≫ (Pline).hom := by
      rw [Category.assoc, Over.w y, h0S]
      exact Category.comp_id _
    let h : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ M :=
      pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) ≫ y.left) h0 hcompat
    have hsnd : h ≫ (snd X Pline).left = h0 := pullback.lift_snd _ _ _
    have hfst : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫ h = p.left := by
      have hid : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp (algebraMap ℂ (DualNumber ℂ)) =
          RingHom.id ℂ := by
        ext r
        simp [TrivSqZeroExt.algebraMap_eq_inl]
      have hspec : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) = 𝟙 (S) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hid]
        exact Spec.map_id _
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ?_
        erw [pullback.lift_fst]
        refine (Category.assoc _ _ _).symm.trans ?_
        rw [hspec]
        refine (Category.id_comp _).trans ?_
        exact (congrArg CommaMorphism.left (lift_fst y (ε1 : ComplexPoint Pline))).symm
      · refine (Category.assoc _ _ _).trans ?_
        erw [pullback.lift_snd]
        refine h0pt.trans ?_
        refine (congrArg CommaMorphism.left hε1).symm.trans ?_
        exact (congrArg CommaMorphism.left (lift_snd y (ε1 : ComplexPoint Pline))).symm
    have hcp : h (IsLocalRing.closedPoint (DualNumber ℂ)) = π u.underlying := by
      haveI : IsLocalHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom :=
        ⟨fun a ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr ha⟩
      have hc : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
          (IsLocalRing.closedPoint ℂ) = IsLocalRing.closedPoint (DualNumber ℂ) :=
        IsLocalRing.comap_closedPoint (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom
      rw [hπu, ← hc]
      exact congrArg (fun m : (S) ⟶ M => m (IsLocalRing.closedPoint ℂ)) hfst
    have hmem : h (IsLocalRing.closedPoint (DualNumber ℂ)) ∈ U0 := hcp ▸ hπU
    have hg3 : M.presheaf.germ U0 (h (IsLocalRing.closedPoint (DualNumber ℂ))) hmem s ∈
        IsLocalRing.maximalIdeal (M.presheaf.stalk (h (IsLocalRing.closedPoint (DualNumber ℂ)))) ^ 2 := by
      have key : ∀ (z : M) (hz : z = π u.underlying) (hzU : z ∈ U0),
          M.presheaf.germ U0 z hzU s ∈ IsLocalRing.maximalIdeal (M.presheaf.stalk z) ^ 2 := by
        intro z hz hzU
        subst hz
        exact hg2
      exact key _ hcp hmem
    let φ := Scheme.stalkClosedPointTo (R := CommRingCat.of (DualNumber ℂ)) h
    have hzero := localHom_dualNumber_eq_zero_of_mem_sq φ.hom hg3
    have hval' : φ.hom (M.presheaf.germ U0 (h (IsLocalRing.closedPoint (DualNumber ℂ))) hmem s) =
        DualNumber.eps := by
      have h7 : φ.hom (M.presheaf.germ U0 (h (IsLocalRing.closedPoint (DualNumber ℂ))) hmem s) =
          (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom
            (h.appLE U0 ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem h hmem).ge s) := by
        have h8 := ConcreteCategory.congr_hom
          (Scheme.germ_stalkClosedPointTo (R := CommRingCat.of (DualNumber ℂ)) h U0 hmem) s
        refine h8.trans ?_
        rw [Scheme.Hom.appLE]
        rfl
      have h9 : ∀ (m : Spec (CommRingCat.of (DualNumber ℂ)) ⟶ (Pline).left)
          (hm : h ≫ (snd X Pline).left = m) (hm' : ⊤ ≤ m ⁻¹ᵁ D) (e : ⊤ ≤ h ⁻¹ᵁ U0),
          h.appLE U0 ⊤ e s = m.appLE D ⊤ hm' c := by
        intro m hm hm' e
        subst hm
        rw [Scheme.Hom.comp_appLE]
        rfl
      rw [h7, h9 h0 hsnd hh, h0eps]
      exact (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv_hom_id_apply _
    rw [hval'] at hzero
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hzero)
  · intro t y hy
    let τ : 𝟙_ (Over S) ⟶ Grp.X T := ClosedPointAction.pointsEquiv.symm t
    letI : ModObj (Grp.X T) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    have hsmul : (actWbl.smul) ≫ q = (Grp.X T ◁ q) ≫ (ModObj.smul (M := Grp.X T) (X := Pline)) := by
      letI := projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))
      haveI : IsModHom (Grp.X T) (masterBlowupBlowdown X I) := g.blowdown_equivariant
      have h1 : g.action.smul ≫ masterBlowupBlowdown X I =
          (Grp.X T ◁ masterBlowupBlowdown X I) ≫
            projectiveLineScalingProductMorphism X
              (projectiveLineChartAction (k := ℂ) (index := Fin 1)) := by
        rw [← projectiveLineScalingProductAction_smul]
        exact IsModHom.smul_hom
      have h2 : actWbl.smul = (𝟙 (Grp.X T) ⊗ₘ α.inv) ≫ g.action.smul ≫ α.hom := rfl
      have h3 : α.hom ≫ bl = masterBlowupBlowdown X I := masterBlowupIso_hom_comp_blowdown X I
      have h4 : α.inv ≫ masterBlowupBlowdown X I = bl := by rw [← h3, Iso.inv_hom_id_assoc]
      have h5 : g.action.smul ≫ α.hom ≫ q = (Grp.X T ◁ (masterBlowupBlowdown X I ≫ snd X Pline)) ≫
          ModObj.smul (M := Grp.X T) (X := Pline) := by
        rw [show α.hom ≫ q = (α.hom ≫ bl) ≫ snd X Pline from (Category.assoc _ _ _).symm, h3,
          ← Category.assoc, h1, Category.assoc, projectiveLineScalingProductMorphism_def, lift_snd,
          whiskerLeft_comp, Category.assoc]
        congr 1
      rw [h2, Category.assoc, Category.assoc, h5, id_tensorHom, ← MonoidalCategory.whiskerLeft_comp_assoc]
      rw [← Category.assoc α.inv, h4]
    have heq : Point.map q (t • y) = t • Point.map q y := by
      show (lift τ y ≫ actWbl.smul) ≫ q = lift τ (y ≫ q) ≫ ModObj.smul (M := Grp.X T) (X := Pline)
      rw [Category.assoc, hsmul, lift_whiskerLeft_assoc]
    have hfix : ∀ t : ℂˣ,
        t • (show ComplexPoint Pline from scalingActionEndpoint (B := S) (1 : Fin 2)) =
          scalingActionEndpoint (B := S) (1 : Fin 2) := by
      intro t
      have h := congrArg (fun m => lift (ClosedPointAction.pointsEquiv.symm t) (𝟙 (𝟙_ (Over S))) ≫ m)
        (scalingActionEndpoint_fixed (k := ℂ) (index := Fin 1) (1 : Fin 2))
      show lift (ClosedPointAction.pointsEquiv.symm t) (scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
        ModObj.smul (M := Grp.X T) (X := Pline) = scalingActionEndpoint (B := S) (1 : Fin 2)
      rw [show ModObj.smul (M := Grp.X T) (X := Pline) =
        projectiveLineScalingMorphism (k := ℂ) (index := Fin 1) from projectiveLineChartAction_smul]
      simpa only [lift_whiskerLeft_assoc, Category.id_comp, lift_snd_assoc] using h
    obtain ⟨v, hv, h1, hz⟩ := hsurj (Point.map q y) hy
    have hv' : (![v 0, (t : ℂ) * v 1] : Fin 2 → ℂ) ≠ 0 := by
      intro h
      exact h1 (by simpa using congrFun h 0)
    have h1' : (![v 0, (t : ℂ) * v 1] : Fin 2 → ℂ) 0 ≠ 0 := by simpa using h1
    have hact := projectiveLineChartAction_vector hfix t v hv hv'
    show Point.evaluate V c' (t • y) = (t : ℂ) * Point.evaluate V c' y
    rw [hw, hw, heq, hz]
    erw [hact]
    rw [(hval _ hv' h1').2, (hval v hv h1).2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_div_assoc]
  · intro t y
    let τ : 𝟙_ (Over S) ⟶ Grp.X T := ClosedPointAction.pointsEquiv.symm t
    let a : Wbl[X,I] ⟶ Wbl[X,I] := lift (toUnit _ ≫ τ) (𝟙 _) ≫ actWbl.smul
    have ha : (fun y : ComplexPoint Wbl[X,I] => t • y) = Point.map a := by
      funext z
      show lift τ z ≫ actWbl.smul = z ≫ lift (toUnit _ ≫ τ) (𝟙 _) ≫ actWbl.smul
      rw [comp_lift_assoc, ← Category.assoc, toUnit_unique (z ≫ toUnit _) (𝟙 _), Category.id_comp,
        Category.comp_id]
    rw [ha]
    exact (complexPoint_map_contMDiff _ _ a n n).mdifferentiableAt (by simp)

end HodgeAtoms

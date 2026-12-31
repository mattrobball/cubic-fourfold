module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent.homeomorph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import Hironaka.AnalyticSpace.Manifold.Defs
public import Hironaka.AnalyticSpace.ClosedSubspace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Oka.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Hironaka.Scheme.Smooth.SubschemeStalk
import Hironaka.AnalyticSpace.QuotientMap
import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothAffineLocal
import Hironaka.AnalyticSpace.Glue.OverFamily
import Hironaka.Manifold.Snc.VanishingSpaceBridge
import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso.api

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

theorem closed_subscheme_quotient_descent_lrs_germext {T : TopCat}
    {F : TopCat.Presheaf CommRingCat T} (hF : F.IsSheafUniqueGluing)
    {W : Opens T} {s t : ToType (F.obj (op W))}
    (hst : ∀ (x : T) (hx : x ∈ W), (F.germ W x hx) s = (F.germ W x hx) t) : s = t :=
  TopCat.Presheaf.section_ext
    ⟨F, (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing F).mpr hF⟩ W s t hst

theorem closed_subscheme_quotient_descent_lrs_aux_rho (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
      (pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom :
        Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
            (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)))
    let ρ : ∀ z : ComplexPoint Y, (Y.left.presheaf.stalk (a z)) →+* (O.presheaf.stalk z) :=
      fun z => ((TopCat.Presheaf.stalkFunctor CommRingCat (a z)).map φ.hom ≫
        O.presheaf.stalkPushforward CommRingCat a z).hom
    (∀ (z : ComplexPoint Y) (V : Y.left.Opens)
        (hz : Point.underlying z ∈ V) (s : Γ(Y.left, V)),
      (O.presheaf.germ ((Opens.map a).obj V) z hz) (φ.hom.app (op V) s) =
        ρ z ((Y.left.presheaf.germ V (a z) hz).hom s)) ∧
    ∀ z : ComplexPoint Y, IsLocalHom (ρ z) := by
  intro S₀ Y O a φ ρ
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  have hρgerm : ∀ (z : ComplexPoint Y) (V : Y.left.Opens)
      (hz : Point.underlying z ∈ V) (s : Γ(Y.left, V)),
      (O.presheaf.germ ((Opens.map a).obj V) z hz) (φ.hom.app (op V) s) =
        ρ z ((Y.left.presheaf.germ V (a z) hz).hom s) := by
      intro z V hz s
      have he : Y.left.presheaf.germ V (a z) hz ≫
          ((TopCat.Presheaf.stalkFunctor CommRingCat (a z)).map φ.hom ≫
            O.presheaf.stalkPushforward CommRingCat a z) =
          φ.hom.app (op V) ≫ O.presheaf.germ ((Opens.map a).obj V) z hz := by
        refine (TopCat.Presheaf.stalkFunctor_map_germ_assoc V (a z) hz φ.hom
          (O.presheaf.stalkPushforward CommRingCat a z)).trans ?_
        exact congrArg (φ.hom.app (op V) ≫ ·)
          (TopCat.Presheaf.stalkPushforward_germ CommRingCat a O.presheaf V z hz)
      exact (ConcreteCategory.congr_hom he s).symm
  refine ⟨hρgerm, fun z => ?_⟩
  refine ⟨fun g hg => ?_⟩
  obtain ⟨U, hzU, s, rfl⟩ := Y.left.presheaf.exists_germ_eq g
  rw [← hρgerm z U hzU s] at hg
  have hgerm : (O.presheaf.germ ((Opens.map a).obj U) z hzU) (φ.hom.app (op U) s) ∈
      IsLocalRing.maximalIdeal (O.presheaf.stalk z) ↔
      Manifold.extendSection ℂ (Fin N → ℂ) (φ.hom.app (op U) s) z = 0 :=
    Manifold.germ_mem_maximalIdeal_iff_extendSection
      (show z ∈ (Opens.map a).obj U from hzU) _
  have hne : Manifold.extendSection ℂ (Fin N → ℂ) (φ.hom.app (op U) s) z ≠ 0 := by
    intro h0
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (hgerm.mpr h0) hg)
  have hval : Manifold.extendSection ℂ (Fin N → ℂ) (φ.hom.app (op U) s) z =
      Point.evaluate U s z := by
    refine (Manifold.extendSection_of_mem ℂ (Fin N → ℂ) (φ.hom.app (op U) s)
      (show z ∈ (Opens.map a).obj U from hzU)).trans ?_
    show ((holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom.hom.app
        (op ((Opens.map a).obj U))
        ((pointwiseEvaluationSheafMorphism Y N).hom.app (op U) s)) ⟨z, hzU⟩ =
      Point.evaluate U s z
    refine (holomorphicStructureSheafHironakaIso_hom_app_apply (ComplexPoint Y)
      (op ((Opens.map a).obj U))
      ((pointwiseEvaluationSheafMorphism Y N).hom.app (op U) s) ⟨z, hzU⟩).trans ?_
    exact pointwiseEvaluationSheafMorphism_apply Y N U s z hzU
  rw [hval] at hne
  have hunit : IsUnit (Point.evaluate U s z) := isUnit_iff_ne_zero.mpr hne
  exact (Y.left.mem_basicOpen s _ hzU).mp
    ((AlgebraicGeometry.Point.mem_overOpen_basicOpen_iff_isUnit_evaluate s z hzU).mpr hunit)

theorem closed_subscheme_quotient_descent_lrs_cover (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    ∀ (W : Z.left.Opens) (w : Z.left) (hw : w ∈ W),
      ∃ U : Y.left.affineOpens, w ∈ J.subschemeι ⁻¹ᵁ U.1 ∧ J.subschemeι ⁻¹ᵁ U.1 ≤ W := by
  intro S₀ Y Z W w hw
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  obtain ⟨t0, ht0, hpre⟩ := isOpen_induced_iff.mp
    (show IsOpen[TopologicalSpace.induced Subtype.val
      (inferInstance : TopologicalSpace Y.left.toTopCat)] W.carrier from W.isOpen)
  let U0 : Y.left.Opens := ⟨t0, ht0⟩
  have hU0eq : J.subschemeι ⁻¹ᵁ U0 = W :=
    TopologicalSpace.Opens.ext hpre
  have hwU0 : J.subschemeι.base w ∈ U0.carrier := by
    have hw' : w ∈ J.subschemeι ⁻¹ᵁ U0 := hU0eq.symm ▸ hw
    exact hw'
  have hmem : J.subschemeι.base w ∈
      (⨆ U : {V : Y.left.affineOpens // V.1 ≤ U0}, U.1.1).carrier := by
    rw [Stacks.Smooth.iSup_affineOpens_le_eq]
    exact hwU0
  obtain ⟨U, hU⟩ := Opens.mem_iSup.mp hmem
  refine ⟨U.1, hU, ?_⟩
  rw [← hU0eq]
  intro x hx
  exact U.2 hx

theorem closed_subscheme_quotient_descent_lrs_thetaU (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
    let Jan : Manifold.IdealSheaf O :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
      (pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom :
        Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
            (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)))
    let e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z :=
      closedSubschemeQuotientDescentHomeomorph N J hJ
    let f : Q.toLocallyRingedSpace.toTopCat → Z.left := fun q => Point.underlying (e q)
    let fb : Q.toLocallyRingedSpace.toTopCat ⟶ Z.left.toTopCat :=
      TopCat.ofHom ⟨f, (ComplexPoint.continuous_underlying_to_zariski Z).comp e.continuous_toFun⟩
    let QP := Q.toLocallyRingedSpace.toPresheafedSpace.presheaf
    let hfΨ' : ∀ q : Q.toLocallyRingedSpace.toTopCat,
        J.subschemeι.base (f q) = Point.underlying (ιQ.1.base q) := fun q => by
      have h1 : Point.underlying (Point.map ιZ (e q)) =
          J.subschemeι.base (Point.underlying (e q)) :=
        AlgebraicGeometry.Point.underlying_map ιZ (e q)
      have h2 : Point.map ιZ (e q) = ιQ.1.base q :=
        closedSubschemeQuotientDescentHomeomorph_comm N J hJ q
      show J.subschemeι.base (Point.underlying (e q)) = _
      rw [← h1, h2]
    let hΨU' : ∀ U : Y.left.affineOpens, (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1) =
        (Opens.map ιQ.1.base).obj ((Opens.map a).obj U.1) := fun U => by
      apply TopologicalSpace.Opens.ext
      ext q
      show J.subschemeι.base (f q) ∈ U.1.1 ↔ Point.underlying (ιQ.1.base q) ∈ U.1.1
      exact Iff.of_eq (congrArg (· ∈ U.1.1) (hfΨ' q))
    ∀ (U : Y.left.affineOpens), ∃ θ :
        Γ(Z.left, J.subschemeι ⁻¹ᵁ U.1) →+* ToType (QP.obj (op ((Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1)))),
      ∀ s : Γ(Y.left, U.1), θ ((J.subschemeι.app U.1).hom s) =
        QP.map (eqToHom (congrArg Opposite.op (hΨU' U).symm))
          ((ιQ.1.c.app (op ((Opens.map a).obj U.1))).hom ((φ.hom.app (op U.1)).hom s)) := by
  intro S₀ Y M ambient O Jan Q ιQ Z ιZ a φ e f fb QP hfΨ' hΨU' U
  have hQF : QP.IsSheafUniqueGluing := by
    rw [← TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    exact Q.toLocallyRingedSpace.𝒪.property
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  let σU' : Γ(Y.left, U.1) →+* ToType (QP.obj (op ((Opens.map ιQ.1.base).obj ((Opens.map a).obj U.1)))) :=
    ((φ.hom.app (op U.1)) ≫ (ιQ.1.c.app (op ((Opens.map a).obj U.1)))).hom
  have hker : ∀ s : Γ(Y.left, U.1), (J.subschemeι.app U.1).hom s = 0 → σU' s = 0 := by
    intro s hs0
    have hsJ : s ∈ J.ideal U := by
      have hkerι : RingHom.ker (J.subschemeι.app U.1).hom = J.ideal U :=
        J.ker_subschemeι_app U
      exact hkerι ▸ hs0
    apply closed_subscheme_quotient_descent_lrs_germext hQF
    intro q hq
    have h1 : (QP.germ _ q hq) (σU' s) =
        (ιQ.1.stalkMap q).hom ((O.presheaf.germ ((Opens.map a).obj U.1) (ιQ.1.base q) hq)
          ((φ.hom.app (op U.1)).hom s)) :=
      (LocallyRingedSpace.stalkMap_germ_apply ιQ.1 _ q hq ((φ.hom.app (op U.1)).hom s)).symm
    have h2 : (O.presheaf.germ ((Opens.map a).obj U.1) (ιQ.1.base q) hq)
        ((φ.hom.app (op U.1)).hom s) ∈ Jan.stalkIdeal (ιQ.1.base q) := by
      have hJan := idealAnalytification_stalkIdeal N J hJ (ιQ.1.base q)
      rw [hJan]
      apply Ideal.subset_span
      exact ⟨⟨⟨U, ⟨s, hsJ⟩⟩, hq⟩, rfl⟩
    have hkerιQ := AnalyticSpace.QuotientSpace.ker_stalkMap_ι
      (X := ambient.toLocallyRingedSpace) (J := Jan) ⟨ιQ.1.base q, q.2⟩
    have hw : (O.presheaf.germ ((Opens.map a).obj U.1) (ιQ.1.base q) hq)
        ((φ.hom.app (op U.1)).hom s) ∈ RingHom.ker (ιQ.1.stalkMap q).hom :=
      hkerιQ.symm ▸ h2
    calc (QP.germ _ q hq) (σU' s)
        = (ιQ.1.stalkMap q).hom ((O.presheaf.germ ((Opens.map a).obj U.1)
            (ιQ.1.base q) hq) ((φ.hom.app (op U.1)).hom s)) := h1
      _ = 0 := RingHom.mem_ker.mp hw
      _ = (QP.germ _ q hq) 0 := (map_zero _).symm
  let σU : Γ(Y.left, U.1) →+* ToType (QP.obj (op ((Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1)))) :=
    RingHom.comp (QP.map (eqToHom (congrArg Opposite.op (hΨU' U).symm))).hom σU'
  refine ⟨RingHom.liftOfSurjective (J.subschemeι.app U.1).hom
    (J.subschemeι_app_surjective U) ⟨σU, fun s hs0 => ?_⟩, fun s => ?_⟩
  · show σU s = 0
    rw [show σU s = QP.map (eqToHom (congrArg Opposite.op (hΨU' U).symm)) (σU' s) from rfl,
      hker s hs0, map_zero]
  · exact RingHom.liftOfRightInverse_comp_apply _ _ _ _ s

theorem closed_subscheme_quotient_descent_lrs_thetaStalk (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
    let Jan : Manifold.IdealSheaf O :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
      (pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom :
        Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
            (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)))
    let e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z :=
      closedSubschemeQuotientDescentHomeomorph N J hJ
    let f : Q.toLocallyRingedSpace.toTopCat → Z.left := fun q => Point.underlying (e q)
    let fb : Q.toLocallyRingedSpace.toTopCat ⟶ Z.left.toTopCat :=
      TopCat.ofHom ⟨f, (ComplexPoint.continuous_underlying_to_zariski Z).comp e.continuous_toFun⟩
    let QP := Q.toLocallyRingedSpace.toPresheafedSpace.presheaf
    let hfΨ' : ∀ q : Q.toLocallyRingedSpace.toTopCat,
        J.subschemeι.base (f q) = Point.underlying (ιQ.1.base q) := fun q => by
      have h1 : Point.underlying (Point.map ιZ (e q)) =
          J.subschemeι.base (Point.underlying (e q)) :=
        AlgebraicGeometry.Point.underlying_map ιZ (e q)
      have h2 : Point.map ιZ (e q) = ιQ.1.base q :=
        closedSubschemeQuotientDescentHomeomorph_comm N J hJ q
      show J.subschemeι.base (Point.underlying (e q)) = _
      rw [← h1, h2]
    let hΨU' : ∀ U : Y.left.affineOpens, (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1) =
        (Opens.map ιQ.1.base).obj ((Opens.map a).obj U.1) := fun U => by
      apply TopologicalSpace.Opens.ext
      ext q
      show J.subschemeι.base (f q) ∈ U.1.1 ↔ Point.underlying (ιQ.1.base q) ∈ U.1.1
      exact Iff.of_eq (congrArg (· ∈ U.1.1) (hfΨ' q))
  let ρ : ∀ z : ComplexPoint Y, (Y.left.presheaf.stalk (a z)) →+* (O.presheaf.stalk z) :=
    fun z => ((TopCat.Presheaf.stalkFunctor CommRingCat (a z)).map φ.hom ≫
      O.presheaf.stalkPushforward CommRingCat a z).hom
    ∀ q : Q.toLocallyRingedSpace.toTopCat,
      ∃ θ : (Z.left.presheaf.stalk (f q)) →+* (QP.stalk q),
        (∀ a, θ ((J.subschemeι.stalkMap (f q)).hom a) =
          (ιQ.1.stalkMap q).hom (ρ (ιQ.1.base q)
            ((CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom) a))) ∧
        IsLocalHom θ := by
  intro S₀ Y M ambient O Jan Q ιQ Z ιZ a φ e f fb QP hfΨ' hΨU' ρ q
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  have hρall := closed_subscheme_quotient_descent_lrs_aux_rho N J hJ
  have hρgerm := hρall.1
  have hρloc := hρall.2
  have hsurj : ∀ q : Q.toLocallyRingedSpace.toTopCat,
      Function.Surjective (J.subschemeι.stalkMap (f q)).hom := by
    intro q b
    obtain ⟨W, hW, sZ, rfl⟩ := Z.left.presheaf.exists_germ_eq b
    obtain ⟨U, hUmem, hUW⟩ := (closed_subscheme_quotient_descent_lrs_cover N J hJ) W (f q) hW
    obtain ⟨ŝ, hŝ⟩ := J.subschemeι_app_surjective U
      (Z.left.presheaf.map (homOfLE hUW).op sZ)
    refine ⟨(Y.left.presheaf.germ U.1 (J.subschemeι.base (f q)) hUmem).hom ŝ, ?_⟩
    calc (J.subschemeι.stalkMap (f q)).hom
          ((Y.left.presheaf.germ U.1 (J.subschemeι.base (f q)) hUmem).hom ŝ)
        = (Z.left.presheaf.germ (J.subschemeι ⁻¹ᵁ U.1) (f q) hUmem)
            ((J.subschemeι.app U.1).hom ŝ) :=
          J.subschemeι.germ_stalkMap_apply U.1 (f q) hUmem ŝ
      _ = (Z.left.presheaf.germ (J.subschemeι ⁻¹ᵁ U.1) (f q) hUmem)
            (Z.left.presheaf.map (homOfLE hUW).op sZ) := by rw [hŝ]
      _ = (Z.left.presheaf.germ W (f q) hW) sZ :=
          Z.left.presheaf.germ_res_apply (homOfLE hUW) (f q) hUmem sZ
  show ∃ θ : (Z.left.presheaf.stalk (f q)) →+* (Q.toLocallyRingedSpace.presheaf.stalk q),
      (∀ a, θ ((J.subschemeι.stalkMap (f q)).hom a) =
        (ιQ.1.stalkMap q).hom (ρ (ιQ.1.base q)
          ((CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom) a))) ∧
      IsLocalHom θ
  set z0 : ComplexPoint Y := ιQ.1.base q with hz0def
  let ρq : (Y.left.presheaf.stalk (Point.underlying (z0))) →+*
      (O.presheaf.stalk (z0)) := ρ (z0)
  let σstalk : (Y.left.presheaf.stalk (J.subschemeι.base (f q))) →+* (Q.toLocallyRingedSpace.presheaf.stalk q) :=
    RingHom.comp (ιQ.1.stalkMap q).hom (RingHom.comp ρq (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom))
  have hkerstalk : ∀ t, (J.subschemeι.stalkMap (f q)).hom t = 0 → σstalk t = 0 := by
    intro t ht
    have htJ : t ∈ (Scheme.IdealSheafData.stalkIdeal J) (J.subschemeι.base (f q)) :=
      (AlgebraicGeometry.Scheme.IdealSheafData.ker_stalkMap_subschemeι J) (f q) ▸ RingHom.mem_ker.mpr ht
    have hcongmem : CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom t ∈
        (Scheme.IdealSheafData.stalkIdeal J) (Point.underlying (z0)) := by
      let U : Y.left.affineOpens := ⟨_, isAffineOpen_opensRange
        (Y.left.affineCover.f (Y.left.affineCover.idx (Point.underlying (z0))))⟩
      have hx : Point.underlying (z0) ∈ U.1 := Y.left.affineCover.covers _
      have hx' : J.subschemeι.base (f q) ∈ U.1 := (hfΨ' q).symm ▸ hx
      rw [J.stalkIdeal_eq_map U _ hx'] at htJ
      rw [J.stalkIdeal_eq_map U _ hx]
      have hmaple : Ideal.map
          (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom)
          (Ideal.map (Y.left.presheaf.germ U.1 (J.subschemeι.base (f q)) hx').hom
            (J.ideal U)) ≤
          Ideal.map (Y.left.presheaf.germ U.1 (Point.underlying (z0)) hx).hom
            (J.ideal U) := by
        rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
        intro s hs
        show (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr
            (Inseparable.of_eq (hfΨ' q))).hom)
            ((Y.left.presheaf.germ U.1 (J.subschemeι.base (f q)) hx').hom s) ∈
          Ideal.map (Y.left.presheaf.germ U.1 (Point.underlying (z0)) hx).hom
            (J.ideal U)
        rw [show (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr
              (Inseparable.of_eq (hfΨ' q))).hom)
              ((Y.left.presheaf.germ U.1 (J.subschemeι.base (f q)) hx').hom s) =
            ((Y.left.presheaf.germ U.1 (Point.underlying (z0)) hx).hom s) from
          TopCat.Presheaf.stalkCongr_hom_germ _ _ _ _ _ s]
        exact Ideal.mem_map_of_mem _ hs
      exact hmaple (Ideal.mem_map_of_mem _ htJ)
    have hJanmem : ρ (z0)
        (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom t) ∈
        Jan.stalkIdeal (z0) := by
      let U : Y.left.affineOpens := ⟨_, isAffineOpen_opensRange
        (Y.left.affineCover.f (Y.left.affineCover.idx (Point.underlying (z0))))⟩
      have hx : Point.underlying (z0) ∈ U.1 := Y.left.affineCover.covers _
      have hx' : (z0) ∈ (Opens.map a).obj U.1 := hx
      have hle : Ideal.map (ρ (z0))
          ((Scheme.IdealSheafData.stalkIdeal J) (Point.underlying (z0))) ≤
          Jan.stalkIdeal (z0) := by
        rw [J.stalkIdeal_eq_map U _ hx, Ideal.map_map, Ideal.map_le_iff_le_comap]
        intro s hs
        show ρ (z0)
          ((Y.left.presheaf.germ U.1 (Point.underlying (z0)) hx).hom s) ∈
          Jan.stalkIdeal (z0)
        have hρe : ρ (z0)
            ((Y.left.presheaf.germ U.1 (Point.underlying (z0)) hx).hom s) =
            (O.presheaf.germ ((Opens.map a).obj U.1) (z0) hx')
              ((φ.hom.app (op U.1)).hom s) :=
          (hρgerm (z0) U.1 hx s).symm
        rw [hρe]
        have hJan := idealAnalytification_stalkIdeal N J hJ (z0)
        rw [hJan]
        apply Ideal.subset_span
        exact ⟨⟨⟨U, ⟨s, hs⟩⟩, hx⟩, rfl⟩
      exact hle (Ideal.mem_map_of_mem _ hcongmem)
    have hkerιQ := AnalyticSpace.QuotientSpace.ker_stalkMap_ι
      (X := ambient.toLocallyRingedSpace) (J := Jan) ⟨z0, q.2⟩
    have hw : ρ (z0)
        (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom t) ∈
        RingHom.ker (ιQ.1.stalkMap q).hom := hkerιQ.symm ▸ hJanmem
    show (ιQ.1.stalkMap q).hom (ρ (z0)
      ((CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom) t)) = 0
    exact RingHom.mem_ker.mp hw
  haveI : IsLocalHom (ιQ.1.stalkMap q).hom := inferInstance
  haveI : IsLocalHom (ρ (z0)) := hρloc _
  refine ⟨RingHom.liftOfSurjective (J.subschemeι.stalkMap (f q)).hom (hsurj q)
    ⟨σstalk, hkerstalk⟩, fun a => RingHom.liftOfRightInverse_comp_apply _ _ _ _ a,
    ⟨fun g hg => ?_⟩⟩
  obtain ⟨t, rfl⟩ := hsurj q g
  have hchar : (RingHom.liftOfSurjective (J.subschemeι.stalkMap (f q)).hom (hsurj q)
      ⟨σstalk, hkerstalk⟩) ((J.subschemeι.stalkMap (f q)).hom t) = σstalk t :=
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ t
  rw [hchar] at hg
  have h1 : IsUnit (ρ (z0)
      (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom t)) :=
    (isUnit_map_iff (ιQ.1.stalkMap q).hom _).mp hg
  have h2 : IsUnit (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom t) :=
    (isUnit_map_iff (ρ (z0)) _).mp h1
  have h3 : IsUnit t := by
    have hinv : t = (Y.left.presheaf.stalkCongr
        (Inseparable.of_eq (hfΨ' q))).symm.hom
        (CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom t) :=
      (CategoryTheory.ConcreteCategory.congr_hom
        (CategoryTheory.Iso.inv_hom_id _) t).symm
    rw [hinv]
    exact IsUnit.map _ h2
  exact IsUnit.map _ h3

theorem closed_subscheme_quotient_descent_lrs_thetaUgerm (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
    let Jan : Manifold.IdealSheaf O :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
      (pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom :
        Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
            (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)))
    let e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z :=
      closedSubschemeQuotientDescentHomeomorph N J hJ
    let f : Q.toLocallyRingedSpace.toTopCat → Z.left := fun q => Point.underlying (e q)
    let fb : Q.toLocallyRingedSpace.toTopCat ⟶ Z.left.toTopCat :=
      TopCat.ofHom ⟨f, (ComplexPoint.continuous_underlying_to_zariski Z).comp e.continuous_toFun⟩
    let QP := Q.toLocallyRingedSpace.toPresheafedSpace.presheaf
    let hfΨ' : ∀ q : Q.toLocallyRingedSpace.toTopCat,
        J.subschemeι.base (f q) = Point.underlying (ιQ.1.base q) := fun q => by
      have h1 : Point.underlying (Point.map ιZ (e q)) =
          J.subschemeι.base (Point.underlying (e q)) :=
        AlgebraicGeometry.Point.underlying_map ιZ (e q)
      have h2 : Point.map ιZ (e q) = ιQ.1.base q :=
        closedSubschemeQuotientDescentHomeomorph_comm N J hJ q
      show J.subschemeι.base (Point.underlying (e q)) = _
      rw [← h1, h2]
    let hΨU' : ∀ U : Y.left.affineOpens, (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1) =
        (Opens.map ιQ.1.base).obj ((Opens.map a).obj U.1) := fun U => by
      apply TopologicalSpace.Opens.ext
      ext q
      show J.subschemeι.base (f q) ∈ U.1.1 ↔ Point.underlying (ιQ.1.base q) ∈ U.1.1
      exact Iff.of_eq (congrArg (· ∈ U.1.1) (hfΨ' q))
  let ρ : ∀ z : ComplexPoint Y, (Y.left.presheaf.stalk (a z)) →+* (O.presheaf.stalk z) :=
    fun z => ((TopCat.Presheaf.stalkFunctor CommRingCat (a z)).map φ.hom ≫
      O.presheaf.stalkPushforward CommRingCat a z).hom
    ∀ (θU : ∀ U : Y.left.affineOpens,
        Γ(Z.left, J.subschemeι ⁻¹ᵁ U.1) →+* ToType (QP.obj (op ((Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1)))))
      (hθUchar : ∀ (U : Y.left.affineOpens) (s : Γ(Y.left, U.1)),
        θU U ((J.subschemeι.app U.1).hom s) =
          QP.map (eqToHom (congrArg Opposite.op (hΨU' U).symm))
            ((ιQ.1.c.app (op ((Opens.map a).obj U.1))).hom ((φ.hom.app (op U.1)).hom s)))
      (θstalk : ∀ q : Q.toLocallyRingedSpace.toTopCat,
        (Z.left.presheaf.stalk (f q)) →+* (QP.stalk q))
      (hθchar : ∀ (q : Q.toLocallyRingedSpace.toTopCat) (a : Y.left.presheaf.stalk (J.subschemeι.base (f q))),
        θstalk q ((J.subschemeι.stalkMap (f q)).hom a) =
          (ιQ.1.stalkMap q).hom (ρ (ιQ.1.base q)
            ((CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom) a))),
    ∀ (U : Y.left.affineOpens) (t : Γ(Z.left, J.subschemeι ⁻¹ᵁ U.1))
        (q : Q.toLocallyRingedSpace.toTopCat) (hq : q ∈ (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1)),
      (QP.germ _ q hq) (θU U t) = θstalk q ((Z.left.presheaf.germ _ (f q) hq) t) := by
  intro S₀ Y M ambient O Jan Q ιQ Z ιZ a φ e f fb QP hfΨ' hΨU' ρ θU hθUchar θstalk hθchar U t q hq
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  have hρall := closed_subscheme_quotient_descent_lrs_aux_rho N J hJ
  have hρgerm := hρall.1
  obtain ⟨ŝ, hŝ⟩ := J.subschemeι_app_surjective U t
  have ht : t = (J.subschemeι.app U.1).hom ŝ := hŝ.symm
  have hq' : q ∈ (Opens.map ιQ.1.base).obj ((Opens.map a).obj U.1) := (hΨU' U) ▸ hq
  have hz : Point.underlying (ιQ.1.base q) ∈ U.1 := (hfΨ' q) ▸ hq
  calc (QP.germ _ q hq) (θU U t)
      = (QP.germ _ q hq) (QP.map (eqToHom (congrArg Opposite.op (hΨU' U).symm))
          ((ιQ.1.c.app (op ((Opens.map a).obj U.1))).hom ((φ.hom.app (op U.1)).hom ŝ))) := by
        rw [ht, hθUchar U ŝ]
    _ = (QP.germ _ q hq') ((ιQ.1.c.app (op ((Opens.map a).obj U.1))).hom
          ((φ.hom.app (op U.1)).hom ŝ)) :=
        AnalyticSpace.GlueOver.germ_map_eqToHom QP (congrArg Opposite.op (hΨU' U).symm) q hq _
    _ = (ιQ.1.stalkMap q).hom ((O.presheaf.germ ((Opens.map a).obj U.1)
          (ιQ.1.base q) hq') ((φ.hom.app (op U.1)).hom ŝ)) :=
        (LocallyRingedSpace.stalkMap_germ_apply ιQ.1 _ q hq' _).symm
    _ = (ιQ.1.stalkMap q).hom (ρ (ιQ.1.base q)
          ((Y.left.presheaf.germ U.1 (Point.underlying (ιQ.1.base q)) hz).hom ŝ)) :=
        congrArg (ιQ.1.stalkMap q).hom (hρgerm (ιQ.1.base q) U.1 hz ŝ)
    _ = θstalk q ((Z.left.presheaf.germ _ (f q) hq) ((J.subschemeι.app U.1).hom ŝ)) :=
        (congrArg (ιQ.1.stalkMap q).hom (congrArg (ρ (ιQ.1.base q))
          (TopCat.Presheaf.stalkCongr_hom_germ Y.left.presheaf
            (Inseparable.of_eq (hfΨ' q)) U.1 hq hz ŝ).symm)).trans
          ((hθchar q _).symm.trans (congrArg (θstalk q)
            (J.subschemeι.germ_stalkMap_apply U.1 (f q) hq ŝ)))
    _ = θstalk q ((Z.left.presheaf.germ _ (f q) hq) t) := by rw [ht]

theorem closed_subscheme_quotient_descent_lrs_capp (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
    let Jan : Manifold.IdealSheaf O :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
      (pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom :
        Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
            (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)))
    let e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z :=
      closedSubschemeQuotientDescentHomeomorph N J hJ
    let f : Q.toLocallyRingedSpace.toTopCat → Z.left := fun q => Point.underlying (e q)
    let fb : Q.toLocallyRingedSpace.toTopCat ⟶ Z.left.toTopCat :=
      TopCat.ofHom ⟨f, (ComplexPoint.continuous_underlying_to_zariski Z).comp e.continuous_toFun⟩
    let QP := Q.toLocallyRingedSpace.toPresheafedSpace.presheaf
    let hfΨ' : ∀ q : Q.toLocallyRingedSpace.toTopCat,
        J.subschemeι.base (f q) = Point.underlying (ιQ.1.base q) := fun q => by
      have h1 : Point.underlying (Point.map ιZ (e q)) =
          J.subschemeι.base (Point.underlying (e q)) :=
        AlgebraicGeometry.Point.underlying_map ιZ (e q)
      have h2 : Point.map ιZ (e q) = ιQ.1.base q :=
        closedSubschemeQuotientDescentHomeomorph_comm N J hJ q
      show J.subschemeι.base (Point.underlying (e q)) = _
      rw [← h1, h2]
    let hΨU' : ∀ U : Y.left.affineOpens, (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1) =
        (Opens.map ιQ.1.base).obj ((Opens.map a).obj U.1) := fun U => by
      apply TopologicalSpace.Opens.ext
      ext q
      show J.subschemeι.base (f q) ∈ U.1.1 ↔ Point.underlying (ιQ.1.base q) ∈ U.1.1
      exact Iff.of_eq (congrArg (· ∈ U.1.1) (hfΨ' q))
  let ρ : ∀ z : ComplexPoint Y, (Y.left.presheaf.stalk (a z)) →+* (O.presheaf.stalk z) :=
    fun z => ((TopCat.Presheaf.stalkFunctor CommRingCat (a z)).map φ.hom ≫
      O.presheaf.stalkPushforward CommRingCat a z).hom
    ∀ (θU : ∀ U : Y.left.affineOpens,
        Γ(Z.left, J.subschemeι ⁻¹ᵁ U.1) →+* ToType (QP.obj (op ((Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1)))))
      (hθUchar : ∀ (U : Y.left.affineOpens) (s : Γ(Y.left, U.1)),
        θU U ((J.subschemeι.app U.1).hom s) =
          QP.map (eqToHom (congrArg Opposite.op (hΨU' U).symm))
            ((ιQ.1.c.app (op ((Opens.map a).obj U.1))).hom ((φ.hom.app (op U.1)).hom s)))
      (θstalk : ∀ q : Q.toLocallyRingedSpace.toTopCat,
        (Z.left.presheaf.stalk (f q)) →+* (QP.stalk q))
      (hθchar : ∀ (q : Q.toLocallyRingedSpace.toTopCat) (a : Y.left.presheaf.stalk (J.subschemeι.base (f q))),
        θstalk q ((J.subschemeι.stalkMap (f q)).hom a) =
          (ιQ.1.stalkMap q).hom (ρ (ιQ.1.base q)
            ((CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom) a)))
    (hθUgerm : ∀ (U : Y.left.affineOpens) (t : Γ(Z.left, J.subschemeι ⁻¹ᵁ U.1))
        (q : Q.toLocallyRingedSpace.toTopCat) (hq : q ∈ (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1)),
      (QP.germ _ q hq) (θU U t) = θstalk q ((Z.left.presheaf.germ _ (f q) hq) t)),
    ∀ (W : Z.left.Opens) (s : Γ(Z.left, W)),
      ∃ t : ToType (QP.obj (op ((Opens.map fb).obj W))),
        (∀ (q : Q.toLocallyRingedSpace.toTopCat)
          (hq : q ∈ (Opens.map fb).obj W),
          (QP.germ _ q hq) t = θstalk q ((Z.left.presheaf.germ _ (f q) hq) s)) ∧
        (∀ (U : Y.left.affineOpens) (hUW : J.subschemeι ⁻¹ᵁ U.1 ≤ W),
          (QP.map (homOfLE (show (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1) ≤
            (Opens.map fb).obj W from fun q hq => hUW hq)).op).hom t =
            (θU U (Z.left.presheaf.map (homOfLE hUW).op s))) := by
  intro S₀ Y M ambient O Jan Q ιQ Z ιZ a φ e f fb QP hfΨ' hΨU' ρ θU hθUchar θstalk hθchar hθUgerm W s
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  have hQF : QP.IsSheafUniqueGluing := by
    rw [← TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    exact Q.toLocallyRingedSpace.𝒪.property
  let ιfam : {U : Y.left.affineOpens // J.subschemeι ⁻¹ᵁ U.1 ≤ W} →
      TopologicalSpace.Opens Q.toLocallyRingedSpace.toTopCat :=
    fun U => (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1.1)
  let sf : ∀ i : {U : Y.left.affineOpens // J.subschemeι ⁻¹ᵁ U.1 ≤ W},
      ToType (QP.obj (op (ιfam i))) :=
    fun i => θU i.1 (Z.left.presheaf.map (homOfLE i.2).op s)
  have hcompat : TopCat.Presheaf.IsCompatible QP ιfam sf := by
    intro i j
    apply closed_subscheme_quotient_descent_lrs_germext hQF
    intro q hq
    have hqi : q ∈ ιfam i :=
      TopologicalSpace.Opens.infLELeft (ιfam i) (ιfam j) |>.le hq
    have hqj : q ∈ ιfam j :=
      TopologicalSpace.Opens.infLERight (ιfam i) (ιfam j) |>.le hq
    have hqW : f q ∈ W.1 := i.2 hqi
    calc (QP.germ _ q hq) (QP.map (TopologicalSpace.Opens.infLELeft (ιfam i) (ιfam j)).op (sf i))
        = (QP.germ _ q hqi) (sf i) :=
          QP.germ_res_apply (TopologicalSpace.Opens.infLELeft (ιfam i) (ιfam j)) q hq (sf i)
      _ = θstalk q ((Z.left.presheaf.germ _ (f q) hqi)
            (Z.left.presheaf.map (homOfLE i.2).op s)) :=
          hθUgerm i.1 _ q hqi
      _ = θstalk q ((Z.left.presheaf.germ _ (f q) hqW) s) :=
          congrArg _ (Z.left.presheaf.germ_res_apply (homOfLE i.2) (f q) hqi s)
      _ = θstalk q ((Z.left.presheaf.germ _ (f q) hqj)
            (Z.left.presheaf.map (homOfLE j.2).op s)) :=
          congrArg _ (Z.left.presheaf.germ_res_apply (homOfLE j.2) (f q) hqj s).symm
      _ = (QP.germ _ q hqj) (sf j) := (hθUgerm j.1 _ q hqj).symm
      _ = (QP.germ _ q hq) (QP.map (TopologicalSpace.Opens.infLERight (ιfam i) (ιfam j)).op (sf j)) :=
          (QP.germ_res_apply (TopologicalSpace.Opens.infLERight (ιfam i) (ιfam j)) q hq (sf j)).symm
  have hsup : iSup ιfam = (Opens.map fb).obj W := by
    apply le_antisymm
    · exact iSup_le fun i q hq => i.2 hq
    · intro q hq
      obtain ⟨U, hUmem, hle⟩ :=
        (closed_subscheme_quotient_descent_lrs_cover N J hJ) W (f q) hq
      exact le_iSup ιfam ⟨U, hle⟩ hUmem
  obtain ⟨t0, ht0, -⟩ := hQF ιfam sf hcompat
  let t : ToType (QP.obj (op ((Opens.map fb).obj W))) :=
    (QP.map (eqToHom (congrArg Opposite.op hsup))) t0
  have hgerm : ∀ (q : Q.toLocallyRingedSpace.toTopCat)
      (hq : q ∈ (Opens.map fb).obj W),
      (QP.germ _ q hq) t = θstalk q ((Z.left.presheaf.germ _ (f q) hq) s) := by
    intro q hq
    obtain ⟨U, hUmem, hle⟩ :=
      (closed_subscheme_quotient_descent_lrs_cover N J hJ) W (f q) hq
    have hqi : q ∈ ιfam ⟨U, hle⟩ := hUmem
    have hqW : f q ∈ W.1 := hle hUmem
    calc (QP.germ _ q hq) t
        = (QP.germ _ q (le_iSup ιfam ⟨U, hle⟩ hqi)) t0 :=
          AnalyticSpace.GlueOver.germ_map_eqToHom QP
            (congrArg Opposite.op hsup) q hq t0
      _ = (QP.germ _ q hqi) (sf ⟨U, hle⟩) := by
          rw [← ht0 ⟨U, hle⟩]
          exact (QP.germ_res_apply (Opens.leISup ιfam ⟨U, hle⟩) q hqi t0).symm
      _ = θstalk q ((Z.left.presheaf.germ _ (f q) hqi)
            (Z.left.presheaf.map (homOfLE hle).op s)) :=
          hθUgerm U _ q hqi
      _ = θstalk q ((Z.left.presheaf.germ _ (f q) hqW) s) :=
          congrArg _ (Z.left.presheaf.germ_res_apply (homOfLE hle) (f q) hqi s)
  refine ⟨t, hgerm, fun U hUW => ?_⟩
  apply closed_subscheme_quotient_descent_lrs_germext hQF
  intro q hq
  have hqW : q ∈ (Opens.map fb).obj W := hUW hq
  calc (QP.germ _ q hq)
        ((QP.map (homOfLE (show (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1) ≤
          (Opens.map fb).obj W from fun q hq => hUW hq)).op).hom t)
      = (QP.germ _ q hqW) t :=
          QP.germ_res_apply (homOfLE (show (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1) ≤
            (Opens.map fb).obj W from fun q hq => hUW hq)) q hq t
    _ = θstalk q ((Z.left.presheaf.germ _ (f q) hqW) s) := hgerm q hqW
    _ = θstalk q ((Z.left.presheaf.germ _ (f q) hq)
          (Z.left.presheaf.map (homOfLE hUW).op s)) :=
        congrArg _ (Z.left.presheaf.germ_res_apply (homOfLE hUW) (f q) hq s).symm
    _ = (QP.germ _ q hq) (θU U (Z.left.presheaf.map (homOfLE hUW).op s)) :=
        (hθUgerm U _ q hq).symm

theorem closed_subscheme_quotient_descent_lrs_germ_hypothesis (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
    let Jan : Manifold.IdealSheaf O :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
      (pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom :
        Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
            (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)))
    let e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z :=
      closedSubschemeQuotientDescentHomeomorph N J hJ
    let f : Q.toLocallyRingedSpace.toTopCat → Z.left := fun q => Point.underlying (e q)
    let fb : Q.toLocallyRingedSpace.toTopCat ⟶ Z.left.toTopCat :=
      TopCat.ofHom ⟨f, (ComplexPoint.continuous_underlying_to_zariski Z).comp e.continuous_toFun⟩
    let QP := Q.toLocallyRingedSpace.toPresheafedSpace.presheaf
    let hfΨ' : ∀ q : Q.toLocallyRingedSpace.toTopCat,
        J.subschemeι.base (f q) = Point.underlying (ιQ.1.base q) := fun q => by
      have h1 : Point.underlying (Point.map ιZ (e q)) =
          J.subschemeι.base (Point.underlying (e q)) :=
        AlgebraicGeometry.Point.underlying_map ιZ (e q)
      have h2 : Point.map ιZ (e q) = ιQ.1.base q :=
        closedSubschemeQuotientDescentHomeomorph_comm N J hJ q
      show J.subschemeι.base (Point.underlying (e q)) = _
      rw [← h1, h2]
    let hΨU' : ∀ U : Y.left.affineOpens, (Opens.map fb).obj (J.subschemeι ⁻¹ᵁ U.1) =
        (Opens.map ιQ.1.base).obj ((Opens.map a).obj U.1) := fun U => by
      apply TopologicalSpace.Opens.ext
      ext q
      show J.subschemeι.base (f q) ∈ U.1.1 ↔ Point.underlying (ιQ.1.base q) ∈ U.1.1
      exact Iff.of_eq (congrArg (· ∈ U.1.1) (hfΨ' q))
  let ρ : ∀ z : ComplexPoint Y, (Y.left.presheaf.stalk (a z)) →+* (O.presheaf.stalk z) :=
    fun z => ((TopCat.Presheaf.stalkFunctor CommRingCat (a z)).map φ.hom ≫
      O.presheaf.stalkPushforward CommRingCat a z).hom
    ∀ (θstalk : ∀ q : Q.toLocallyRingedSpace.toTopCat,
        (Z.left.presheaf.stalk (f q)) →+* (QP.stalk q))
      (hθchar : ∀ (q : Q.toLocallyRingedSpace.toTopCat) (a : Y.left.presheaf.stalk (J.subschemeι.base (f q))),
        θstalk q ((J.subschemeι.stalkMap (f q)).hom a) =
          (ιQ.1.stalkMap q).hom (ρ (ιQ.1.base q)
            ((CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr (Inseparable.of_eq (hfΨ' q))).hom) a)))
      (h' : Q.toLocallyRingedSpace ⟶ Z.left.toLocallyRingedSpace) (hb : h'.base = fb)
      (h'2 : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U)) (q : Q.toLocallyRingedSpace.toTopCat)
          (hq : h'.base q ∈ J.subschemeι ⁻¹ᵁ U) (hz : ιQ.1.base q ∈ (Opens.map a).obj U),
        (h'.stalkMap q).hom (Z.left.presheaf.germ (J.subschemeι ⁻¹ᵁ U) (h'.base q) hq
            ((J.subschemeι.app U).hom s)) =
          (ιQ.1.stalkMap q).hom (O.presheaf.germ ((Opens.map a).obj U) (ιQ.1.base q) hz
            ((φ.hom.app (op U)).hom s))),
    ∀ (W : Z.left.Opens) (sZ : Γ(Z.left, W))
        (q : Q.toLocallyRingedSpace.toTopCat) (hq : q ∈ (Opens.map fb).obj W),
      (Q.toLocallyRingedSpace.presheaf.germ ((Opens.map h'.base).obj W) q
          (congrArg (· ∈ W) (congrArg (fun φ : Q.toLocallyRingedSpace.toTopCat ⟶ Z.left.toLocallyRingedSpace.toTopCat => φ q) hb).symm ▸ hq))
          (h'.c.app (op W) sZ) =
        θstalk q ((Z.left.presheaf.germ W (f q) hq) sZ) := by
  intro S₀ Y M ambient O Jan Q ιQ Z ιZ a φ e f fb QP hfΨ' hΨU' ρ θstalk hθchar h' hb h'2 W sZ q hq
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  have hbq : ∀ q : Q.toLocallyRingedSpace.toTopCat, h'.base q = f q :=
    fun q => congrArg (fun φ : Q.toLocallyRingedSpace.toTopCat ⟶
      Z.left.toLocallyRingedSpace.toTopCat => φ q) hb
  have hρall := closed_subscheme_quotient_descent_lrs_aux_rho N J hJ
  have hρgerm := hρall.1
  have hq' : q ∈ (Opens.map h'.base).obj W := congrArg (· ∈ W) (hbq q).symm ▸ hq
  set z0 : ComplexPoint Y := ιQ.1.base q with hz0def
  obtain ⟨U, hUmem, hUW⟩ := (closed_subscheme_quotient_descent_lrs_cover N J hJ) W (f q) ((congrArg (· ∈ W) (hbq q).symm ▸ hq))
  have hUmem' : h'.base q ∈ J.subschemeι ⁻¹ᵁ U.1 := congrArg (· ∈ J.subschemeι ⁻¹ᵁ U.1) (hbq q).symm ▸ hUmem
  have hz : (z0) ∈ (Opens.map a).obj U.1 := congrArg (· ∈ U.1) (hfΨ' q) ▸ hUmem
  obtain ⟨ŝ, hŝ⟩ := J.subschemeι_app_surjective U
    (Z.left.presheaf.map (homOfLE hUW).op sZ)
  calc (Q.toLocallyRingedSpace.presheaf.germ ((Opens.map h'.base).obj W) q hq')
        (h'.c.app (op W) sZ)
      = (h'.stalkMap q).hom ((Z.left.presheaf.germ W (h'.base q) hq') sZ) :=
        (LocallyRingedSpace.stalkMap_germ_apply h' W q hq' sZ).symm
    _ = (h'.stalkMap q).hom
          ((Z.left.presheaf.germ (J.subschemeι ⁻¹ᵁ U.1) (h'.base q) hUmem')
            ((J.subschemeι.app U.1).hom ŝ)) := by
        congr 1
        rw [← Z.left.presheaf.germ_res_apply (homOfLE hUW) (h'.base q) hUmem' sZ, ← hŝ]
    _ = (ιQ.1.stalkMap q).hom ((O.presheaf.germ ((Opens.map a).obj U.1)
          (z0) hz) ((φ.hom.app (op U.1)).hom ŝ)) :=
        h'2 U.1 ŝ q hUmem' hz
    _ = θstalk q ((Z.left.presheaf.germ W (f q) ((congrArg (· ∈ W) (hbq q).symm ▸ hq))) sZ) := by

        exact ((congrArg (ιQ.1.stalkMap q).hom (hρgerm z0 U.1 hz ŝ)).trans
          ((congrArg (ιQ.1.stalkMap q).hom (congrArg (ρ z0)
            (TopCat.Presheaf.stalkCongr_hom_germ Y.left.presheaf
              (Inseparable.of_eq (hfΨ' q)) U.1 hUmem hz ŝ).symm)).trans
            ((hθchar q _).symm.trans (congrArg (θstalk q)
              ((J.subschemeι.germ_stalkMap_apply U.1 (f q) hUmem ŝ).trans
                ((congrArg (Z.left.presheaf.germ (J.subschemeι ⁻¹ᵁ U.1) (f q) hUmem)
                  hŝ).trans
                  (Z.left.presheaf.germ_res_apply (homOfLE hUW) (f q) hUmem sZ)))))))

theorem closed_subscheme_quotient_descent_lrs_evaluate_const (c : ℂ) :
    (AlgebraicGeometry.Scheme.stalkClosedPointTo (𝟙 (Spec (CommRingCat.of ℂ)))).hom
        (((Spec (CommRingCat.of ℂ)).presheaf.germ ⊤
          ((𝟙 (Spec (CommRingCat.of ℂ))) (IsLocalRing.closedPoint ℂ)) trivial)
          ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) = c := by
  have h1' := congrArg (fun φ => φ.hom
      ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
    (AlgebraicGeometry.Scheme.germ_stalkClosedPointTo_Spec (𝟙 (CommRingCat.of ℂ)))
  rw [AlgebraicGeometry.Spec.map_id] at h1'
  simp only [CategoryTheory.ConcreteCategory.comp_apply, CategoryTheory.Category.comp_id,
    CategoryTheory.ConcreteCategory.id_apply] at h1'
  exact h1'.trans (CategoryTheory.Iso.inv_hom_id_apply
    (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)) c)

theorem closed_subscheme_quotient_descent_lrs_evaluate (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    ∀ (w : ComplexPoint Y) (c : ℂ),
      AlgebraicGeometry.Point.evaluate ⊤
        ((Y.hom.appTop).hom ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) w = c := by
  intro S₀ Y a w c
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  let fS : Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) := Over.homMk Y.hom (by simp)
  have hleft : (AlgebraicGeometry.Point.map fS w).left =
      𝟙 (Spec (CommRingCat.of ℂ)) := w.w
  have hpoint : Y.hom.base (a w) = IsLocalRing.closedPoint ℂ := by
    have h1 : (AlgebraicGeometry.Point.map fS w).underlying =
        IsLocalRing.closedPoint ℂ := by
      show ((AlgebraicGeometry.Point.map fS w).left)
          (IsLocalRing.closedPoint ℂ) = _
      rw [hleft]; rfl
    have h2 := AlgebraicGeometry.Point.underlying_map fS w
    rw [h2] at h1; exact h1
  have hcomp : (AlgebraicGeometry.Point.map fS w).stalkHom =
      Y.hom.stalkMap (a w) ≫ w.stalkHom :=
    AlgebraicGeometry.Scheme.stalkClosedPointTo_comp w.left Y.hom
  have happ : (AlgebraicGeometry.Point.map fS w).stalkHom.hom
      ((S₀.presheaf.germ ⊤ (Y.hom.base (a w)) trivial) (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) =
      w.stalkHom.hom ((Y.hom.stalkMap (a w)).hom
        ((S₀.presheaf.germ ⊤ (Y.hom.base (a w)) trivial) (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)))) := by
    rw [hcomp]; rfl
  rw [AlgebraicGeometry.Point.evaluate,
    dite_eq_left (TopologicalSpace.Opens.mem_top _)]
  show w.stalkHom.hom ((Y.left.presheaf.germ ⊤ (a w) trivial) ((Y.hom.appTop).hom ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) = c
  rw [show (Y.left.presheaf.germ ⊤ (a w) trivial) ((Y.hom.appTop).hom ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) =
      (Y.hom.stalkMap (a w)).hom
        ((S₀.presheaf.germ ⊤ (Y.hom.base (a w)) trivial)
          (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) from
    (Y.hom.germ_stalkMap_apply ⊤ (a w) trivial (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))).symm]
  rw [← happ]
  have e1 : (AlgebraicGeometry.Point.map fS w).stalkHom =
      AlgebraicGeometry.Scheme.stalkClosedPointTo
        (AlgebraicGeometry.Point.map fS w).left := rfl
  have hstep := congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℂ) =>
      (AlgebraicGeometry.Scheme.stalkClosedPointTo g).hom
      (((Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (g (IsLocalRing.closedPoint ℂ)) trivial)
        ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) hleft
  refine Eq.trans (congrArg (fun φ => φ.hom
      (((Spec (CommRingCat.of ℂ)).presheaf.germ ⊤
        ((AlgebraicGeometry.Point.map fS w).left (IsLocalRing.closedPoint ℂ)) trivial)
        ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) e1)
    (Eq.trans hstep (closed_subscheme_quotient_descent_lrs_evaluate_const c))

/-- Unique locally ringed space morphism from the Hironaka closed subspace to `J.subscheme`
lying over the canonical homeomorphism, with the stated stalk and constants properties. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent.lrs_morphism"]
theorem closed_subscheme_quotient_descent_lrs_morphism (N : ℕ)
    (J : (ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).IdealSheafData)
    (hJ : SheafOfModules.IsCoherent J.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y, S₀] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let M : AnalyticManifold ℂ (Fin N → ℂ) := ⟨ComplexPoint Y⟩
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) M
    let O := Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)
    let Jan : Manifold.IdealSheaf O :=
      HodgeAtoms.«ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N J hJ
    let Q : AnalyticSpace ℂ := AnalyticSpace.closedSubspace ambient Jan
    let ιQ : Q ⟶ ambient := AnalyticSpace.closedSubspaceι ambient Jan
    let Z : Over S₀ := Over.mk (J.subschemeι ≫ Y.hom)
    let ιZ : Z ⟶ Y := Over.homMk J.subschemeι rfl
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj O :=
      (pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom :
        Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat
          (TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj
            (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)))
    let cZ : ℂ →+* Γ(Z.left, ⊤) :=
      (Z.hom.appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    let e : Q.toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Z :=
      closedSubschemeQuotientDescentHomeomorph N J hJ
    ∃! h : Q.toLocallyRingedSpace ⟶ Z.left.toLocallyRingedSpace,
      (∀ q, h.base q = Point.underlying (e q)) ∧
      (∀ (U : Y.left.Opens) (s : Γ(Y.left, U)) (q : Q.toLocallyRingedSpace.toTopCat)
          (hq : h.base q ∈ J.subschemeι ⁻¹ᵁ U) (hz : ιQ.1.base q ∈ (Opens.map a).obj U),
        h.stalkMap q (Z.left.presheaf.germ (J.subschemeι ⁻¹ᵁ U) (h.base q) hq
            (J.subschemeι.app U s)) =
          ιQ.1.stalkMap q (O.presheaf.germ ((Opens.map a).obj U) (ιQ.1.base q) hz
            (φ.hom.app (op U) s))) ∧
      (LocallyRingedSpace.Γ.map h.op).hom.comp cZ = Q.algebraMap := by
  intro S₀ Y M ambient O Jan Q ιQ Z ιZ a φ cZ e
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  -- Abbreviations: the base map `f` of the descent, its TopCat morphism `fb`, the presheaf
  -- of `Q`, and the factorisation of the composite base through the closed subscheme.
  let f : Q.toLocallyRingedSpace.toTopCat → Z.left := fun q => Point.underlying (e q)
  have hfcont : Continuous f :=
    (ComplexPoint.continuous_underlying_to_zariski Z).comp e.continuous_toFun
  let fb : Q.toLocallyRingedSpace.toTopCat ⟶ Z.left.toTopCat := TopCat.ofHom ⟨f, hfcont⟩
  let QP := Q.toLocallyRingedSpace.toPresheafedSpace.presheaf
  have hfΨ : ∀ q : Q.toLocallyRingedSpace.toTopCat,
      J.subschemeι.base (f q) = Point.underlying (ιQ.1.base q) := by
    intro q
    have h1 : Point.underlying (Point.map ιZ (e q)) =
        J.subschemeι.base (Point.underlying (e q)) :=
      AlgebraicGeometry.Point.underlying_map ιZ (e q)
    have h2 : Point.map ιZ (e q) = ιQ.1.base q :=
      closedSubschemeQuotientDescentHomeomorph_comm N J hJ q
    show J.subschemeι.base (Point.underlying (e q)) = _
    rw [← h1, h2]
  -- The stalk map of ambient evaluation `φ`, and its germ formula.
  let ρ : ∀ z : ComplexPoint Y, (Y.left.presheaf.stalk (a z)) →+* (O.presheaf.stalk z) :=
    fun z => ((TopCat.Presheaf.stalkFunctor CommRingCat (a z)).map φ.hom ≫
      O.presheaf.stalkPushforward CommRingCat a z).hom
  have hρall := closed_subscheme_quotient_descent_lrs_aux_rho N J hJ
  have hρgerm := hρall.1
  have hρloc := hρall.2
  -- Germs at all points determine a section of a sheaf of commutative rings.
  have hQF : QP.IsSheafUniqueGluing := by
    rw [← TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    exact Q.toLocallyRingedSpace.𝒪.property
  have hOF : O.presheaf.IsSheafUniqueGluing := by
    rw [← TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    exact O.property
  -- Affine preimages cover every open of `J.subscheme`.
  -- The descended map on sections over an affine preimage of `J.subscheme`.
  have hθUexists := closed_subscheme_quotient_descent_lrs_thetaU N J hJ
  choose θU hθUchar using hθUexists
  have hθstalkexists := closed_subscheme_quotient_descent_lrs_thetaStalk N J hJ
  choose θstalk hθchar hθloc using hθstalkexists
  have hθUgerm := closed_subscheme_quotient_descent_lrs_thetaUgerm N J hJ θU hθUchar θstalk hθchar
  have hcappexists := closed_subscheme_quotient_descent_lrs_capp N J hJ θU hθUchar θstalk hθchar hθUgerm
  choose capp hcappgerm hcappres using hcappexists
  -- The sheaf map of the descent.
  let cappHom : ∀ W : Z.left.Opens, Γ(Z.left, W) →+*
      ToType (QP.obj (op ((Opens.map fb).obj W))) :=
    fun W =>
      { toFun := capp W,
        map_one' := by
          apply closed_subscheme_quotient_descent_lrs_germext hQF
          intro q hq
          show (QP.germ _ q hq) (capp W 1) = (QP.germ _ q hq) 1
          rw [hcappgerm]
          simp,
        map_mul' := fun s₁ s₂ => by
          apply closed_subscheme_quotient_descent_lrs_germext hQF
          intro q hq
          show (QP.germ _ q hq) (capp W (s₁ * s₂)) =
            (QP.germ _ q hq) (capp W s₁ * capp W s₂)
          rw [map_mul, hcappgerm, hcappgerm, hcappgerm]
          simp [map_mul],
        map_zero' := by
          apply closed_subscheme_quotient_descent_lrs_germext hQF
          intro q hq
          show (QP.germ _ q hq) (capp W 0) = (QP.germ _ q hq) 0
          rw [hcappgerm]
          simp,
        map_add' := fun s₁ s₂ => by
          apply closed_subscheme_quotient_descent_lrs_germext hQF
          intro q hq
          show (QP.germ _ q hq) (capp W (s₁ + s₂)) =
            (QP.germ _ q hq) (capp W s₁ + capp W s₂)
          rw [map_add, hcappgerm, hcappgerm, hcappgerm]
          simp [map_add] }
  let cappHomHom : ∀ W : Z.left.Opens, Γ(Z.left, W) ⟶ QP.obj (op ((Opens.map fb).obj W)) :=
    fun W => CommRingCat.ofHom (R := Γ(Z.left, W))
      (S := ToType (QP.obj (op ((Opens.map fb).obj W)))) (cappHom W)
  let cpres : Z.left.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat fb).obj QP :=
    { app := fun W => cappHomHom W.unop
      naturality := by
        intro W₁ W₂ h
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro s
        apply closed_subscheme_quotient_descent_lrs_germext hQF
        intro q hq
        calc (QP.germ _ q hq) (cappHom W₂.unop (Z.left.presheaf.map h s))
            = θstalk q ((Z.left.presheaf.germ W₂.unop (f q) hq)
                (Z.left.presheaf.map h s)) := by
              show (QP.germ _ q hq) (capp W₂.unop (Z.left.presheaf.map h s)) = _
              exact hcappgerm W₂.unop _ q hq
          _ = θstalk q ((Z.left.presheaf.germ W₁.unop (f q) (h.unop.le hq)) s) :=
              congrArg _ (Z.left.presheaf.germ_res_apply h.unop (f q) hq s)
          _ = (QP.germ _ q (show q ∈ (Opens.map fb).obj W₁.unop from h.unop.le hq))
                (cappHom W₁.unop s) := by
              show θstalk q ((Z.left.presheaf.germ W₁.unop (f q) (h.unop.le hq)) s) =
                (QP.germ _ q (show q ∈ (Opens.map fb).obj W₁.unop from h.unop.le hq))
                  (capp W₁.unop s)
              exact (hcappgerm W₁.unop s q (h.unop.le hq)).symm
          _ = (QP.germ _ q hq)
                (QP.map ((Opens.map fb).map h.unop).op (cappHom W₁.unop s)) :=
              (QP.germ_res_apply ((Opens.map fb).map h.unop) q hq _).symm }
  -- Assemble the morphism and verify its three characterizing properties.
  let hps : Q.toLocallyRingedSpace.toPresheafedSpace ⟶
      Z.left.toLocallyRingedSpace.toPresheafedSpace :=
    { base := fb, c := cpres }
  have hstalkEq : ∀ (q : Q.toLocallyRingedSpace.toTopCat)
      (g : Z.left.presheaf.stalk (f q)), (hps.stalkMap q).hom g = θstalk q g := by
    intro q g
    obtain ⟨W, hW, sZ, rfl⟩ := Z.left.presheaf.exists_germ_eq g
    calc (hps.stalkMap q).hom ((Z.left.presheaf.germ W (f q) hW).hom sZ)
        = (QP.germ _ q hW) (cappHom W sZ) := by
          show (hps.stalkMap q).hom ((Z.left.presheaf.germ W (f q) hW).hom sZ) = (Q.toLocallyRingedSpace.presheaf.germ ((Opens.map fb).obj W) q hW) (cappHom W sZ)
          exact PresheafedSpace.stalkMap_germ_apply hps W q hW sZ
      _ = θstalk q ((Z.left.presheaf.germ W (f q) hW).hom sZ) :=
          hcappgerm W sZ q hW
  let h : Q.toLocallyRingedSpace ⟶ Z.left.toLocallyRingedSpace :=
    ⟨hps, by
      intro q
      haveI : IsLocalHom (θstalk q) := hθloc q
      exact (RingHom.ext fun g => hstalkEq q g).symm ▸ inferInstance⟩
  have hstalkEq' : ∀ (q : Q.toLocallyRingedSpace.toTopCat) (g : Z.left.presheaf.stalk (f q)),
      (h.stalkMap q).hom g = θstalk q g := fun q g => hstalkEq q g
  refine ExistsUnique.intro h ⟨?_, ?_, ?_⟩ ?_
  · -- base condition
    intro q
    rfl
  · -- stalk condition
    intro U s q hq hz
    have e1 : (Z.left.presheaf.germ (J.subschemeι ⁻¹ᵁ U) (f q) hq)
        ((J.subschemeι.app U).hom s) =
        (J.subschemeι.stalkMap (f q)).hom
          ((Y.left.presheaf.germ U (J.subschemeι.base (f q)) ((hfΨ q).symm ▸ hz)).hom s) :=
      (J.subschemeι.germ_stalkMap_apply U (f q)
        ((hfΨ q).symm ▸ hz) s).symm
    refine (hstalkEq' q _).trans ?_
    refine (congrArg _ e1).trans ?_
    refine (hθchar q _).trans ?_
    refine (congrArg (ιQ.1.stalkMap q).hom (congrArg (ρ (ιQ.1.base q))
      (TopCat.Presheaf.stalkCongr_hom_germ Y.left.presheaf
        (Inseparable.of_eq (hfΨ q)) U ((hfΨ q).symm ▸ hz) hz s))).trans ?_
    exact congrArg _ (hρgerm (ιQ.1.base q) U hz s).symm
  · -- constants
    apply RingHom.ext
    intro c
    apply closed_subscheme_quotient_descent_lrs_germext hQF
    intro q hq
    let sY : Γ(Y.left, ⊤) := (Y.hom.appTop).hom (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
    have hZgerm : (Z.left.presheaf.germ ⊤ (f q) trivial) (cZ c) =
        (J.subschemeι.stalkMap (f q)).hom
          ((Y.left.presheaf.germ ⊤ (J.subschemeι.base (f q)) trivial) sY) := by
      have hcomp := (J.subschemeι ≫ Y.hom).germ_stalkMap_apply ⊤ (f q) trivial
        (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
      show (J.subscheme.presheaf.germ ((J.subschemeι ≫ Y.hom) ⁻¹ᵁ ⊤) (f q) trivial)
          (((J.subschemeι ≫ Y.hom).app ⊤).hom
            ((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)) = _
      rw [← hcomp]
      show ((J.subschemeι ≫ Y.hom).stalkMap (f q)).hom
          ((S₀.presheaf.germ ⊤ (Y.hom.base (J.subschemeι.base (f q))) trivial)
            (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))) = _
      rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      show (J.subschemeι.stalkMap (f q)).hom
          ((Y.hom.stalkMap (J.subschemeι.base (f q))).hom
            ((S₀.presheaf.germ ⊤ (Y.hom.base (J.subschemeι.base (f q))) trivial)
              (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c)))) = _
      congr 1
      exact Y.hom.germ_stalkMap_apply ⊤ (J.subschemeι.base (f q)) trivial
        (((AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
    have hev : ∀ w : ComplexPoint Y, AlgebraicGeometry.Point.evaluate ⊤ sY w = c :=
      fun w => closed_subscheme_quotient_descent_lrs_evaluate N J hJ w c
    have hφ : (O.presheaf.germ ((Opens.map a).obj ⊤) (ιQ.1.base q) trivial)
          (φ.hom.app (op ⊤) sY) =
        (O.presheaf.germ ⊤ (ιQ.1.base q) trivial) (ambient.algebraMap c) := by
      have hmap : ((Opens.map a).obj ⊤) = ⊤ := le_antisymm le_top fun x _ => trivial
      let t : ToType (O.presheaf.obj (op ⊤)) :=
        (O.presheaf.map (eqToHom (congrArg Opposite.op hmap))) (φ.hom.app (op ⊤) sY)
      have ht : (O.presheaf.germ ⊤ (ιQ.1.base q) trivial) t =
          (O.presheaf.germ ((Opens.map a).obj ⊤) (ιQ.1.base q) trivial)
            (φ.hom.app (op ⊤) sY) :=
        AnalyticSpace.GlueOver.germ_map_eqToHom O.presheaf (congrArg Opposite.op hmap) _ trivial _
      rw [← ht]
      congr 1
      refine ContMDiffMap.ext fun ⟨w, hw⟩ => ?_
      show ((holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom.hom.app
            (op ((Opens.map a).obj ⊤))
            ((pointwiseEvaluationSheafMorphism Y N).hom.app (op ⊤) sY)) ⟨w, trivial⟩ =
          (Manifold.constHom ℂ (Fin N → ℂ) (ComplexPoint Y) c) ⟨w, hw⟩
      have hval : ((holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom.hom.app
            (op ((Opens.map a).obj ⊤))
            ((pointwiseEvaluationSheafMorphism Y N).hom.app (op ⊤) sY)) ⟨w, trivial⟩ =
          AlgebraicGeometry.Point.evaluate ⊤ sY w := by
        refine (holomorphicStructureSheafHironakaIso_hom_app_apply (ComplexPoint Y)
          (op ((Opens.map a).obj ⊤))
          ((pointwiseEvaluationSheafMorphism Y N).hom.app (op ⊤) sY) ⟨w, trivial⟩).trans ?_
        exact pointwiseEvaluationSheafMorphism_apply Y N ⊤ sY w trivial
      rw [hval, hev w]
      rfl
    calc (QP.germ ⊤ q hq) (((LocallyRingedSpace.Γ.map h.op).hom.comp cZ) c)
        = θstalk q ((Z.left.presheaf.germ ⊤ (f q) trivial) (cZ c)) := by
          rw [LocallyRingedSpace.Γ_map_op]
          show (QP.germ ⊤ q hq) ((hps.c.app (op ⊤)).hom (cZ c)) = _
          exact (PresheafedSpace.stalkMap_germ_apply hps ⊤ q hq (cZ c)).symm.trans
            (hstalkEq' q _)
      _ = θstalk q ((J.subschemeι.stalkMap (f q)).hom
            ((Y.left.presheaf.germ ⊤ (J.subschemeι.base (f q)) trivial) sY)) :=
          congrArg _ hZgerm
      _ = (ιQ.1.stalkMap q).hom (ρ (ιQ.1.base q)
            ((CommRingCat.Hom.hom' (Y.left.presheaf.stalkCongr
              (Inseparable.of_eq (hfΨ q))).hom)
              ((Y.left.presheaf.germ ⊤ (J.subschemeι.base (f q)) trivial) sY))) :=
          hθchar q _
      _ = (ιQ.1.stalkMap q).hom (ρ (ιQ.1.base q)
            ((Y.left.presheaf.germ ⊤ (a (ιQ.1.base q)) trivial) sY)) := by
          exact congrArg _ (congrArg _ (TopCat.Presheaf.stalkCongr_hom_germ
            Y.left.presheaf (Inseparable.of_eq (hfΨ q)) ⊤ _ _ sY))
      _ = (ιQ.1.stalkMap q).hom
            ((O.presheaf.germ ((Opens.map a).obj ⊤) (ιQ.1.base q) trivial)
              (φ.hom.app (op ⊤) sY)) := by
          exact congrArg _ (hρgerm (ιQ.1.base q) ⊤ trivial sY).symm
      _ = (ιQ.1.stalkMap q).hom
            ((O.presheaf.germ ⊤ (ιQ.1.base q) trivial) (ambient.algebraMap c)) :=
          congrArg _ hφ
      _ = (QP.germ ⊤ q hq) (Q.algebraMap c) := by
          have hmapQ : ((Opens.map ιQ.1.base).obj ⊤) = ⊤ :=
            le_antisymm le_top fun x _ => trivial
          have h1 : (QP.germ ⊤ q hq) (Q.algebraMap c) =
              (QP.germ ⊤ q hq) (QP.map (eqToHom (congrArg Opposite.op hmapQ))
                ((ιQ.1.c.app (op ⊤)).hom (ambient.algebraMap c))) := rfl
          rw [h1, AnalyticSpace.GlueOver.germ_map_eqToHom QP (congrArg Opposite.op hmapQ) q hq]
          exact LocallyRingedSpace.stalkMap_germ_apply ιQ.1 ⊤ q trivial _
  · -- uniqueness
    intro h' hh'
    obtain ⟨h'1, h'2, -⟩ := hh'
    obtain ⟨⟨fb', c'⟩, hloc'⟩ := h'
    have hb : fb' = fb := TopCat.ext fun q => h'1 q
    have h'germ := closed_subscheme_quotient_descent_lrs_germ_hypothesis N J hJ θstalk hθchar ⟨⟨fb', c'⟩, hloc'⟩ hb h'2
    subst fb'
    refine LocallyRingedSpace.Hom.ext rfl ?_
    apply heq_of_eq
    apply CategoryTheory.NatTrans.ext
    funext W
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro sZ
    apply closed_subscheme_quotient_descent_lrs_germext hQF
    intro q hq
    exact (h'germ W.unop sZ q hq).trans (hcappgerm W.unop sZ q hq).symm

end HodgeAtoms

end

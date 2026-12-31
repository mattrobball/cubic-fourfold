module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_ambient_ker_eq_singularLocus
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.RegularLocalRing.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- For a formally smooth ring homomorphism composed with an isomorphism on the source, formal
smoothness is preserved. -/
private theorem formallySmooth_comp_iso_iff {S₁ S₂ T : CommRingCat.{0}}
    (e : S₁ ≅ S₂) (g : S₂ ⟶ T) :
    (e.hom ≫ g).hom.FormallySmooth ↔ g.hom.FormallySmooth := by
  constructor
  · intro h
    have h' := (RingHom.FormallySmooth.of_bijective e.symm.commRingCatIsoToRingEquiv.bijective).comp h
    have heq : (e.hom ≫ g).hom.comp e.symm.hom.hom = g.hom := by
      rw [← CommRingCat.hom_comp, Iso.symm_hom, Iso.inv_hom_id_assoc]
    rwa [heq] at h'
  · intro h
    rw [CommRingCat.hom_comp]
    exact (RingHom.FormallySmooth.of_bijective e.commRingCatIsoToRingEquiv.bijective).comp h

/-- Open restriction over an affine open `W` of the base preserves the identification between
`i.ker` and the relative singular locus. -/
private theorem ker_morphismRestrict_eq_singularLocus
    {Z X Y : Scheme.{0}} (f : X ⟶ Y) [PrestableFamily f] [LocallyOfFinitePresentation f]
    [TauCeti.AlgebraicGeometry.IsRegular X]
    (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    [TauCeti.AlgebraicGeometry.IsRegular Z]
    (hIncReg : i.IsRegularImmersion 2)
    (hsing : Set.range i = (f.smoothLocus : Set X)ᶜ)
    (W : Y.affineOpens) :
    let U_X : X.Opens := f ⁻¹ᵁ W.val
    let X_W : Scheme.{0} := U_X.toScheme
    let f_W : X_W ⟶ Spec (.of Γ(Y, W)) := (f ∣_ W.val) ≫ W.property.isoSpec.hom
    letI : X_W.Over (Spec (.of Γ(Y, W))) := OverClass.ofHom f_W
    let i_W : (i ⁻¹ᵁ U_X).toScheme ⟶ X_W := i ∣_ U_X
    haveI : AtWorstNodalOfRelativeDimensionOne (X_W ↘ Spec (.of Γ(Y, W))) :=
      (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
        W.property.isoSpec.hom).mpr
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f ∣_ W.val))
    haveI : SyntomicOfRelativeDimension 1 (X_W ↘ Spec (.of Γ(Y, W))) :=
      (‹AtWorstNodalOfRelativeDimensionOne (X_W ↘ Spec (.of Γ(Y, W)))›).syntomic
    i_W.ker = X_W.singularLocus Γ(Y, W) := by
  let U_X : X.Opens := f ⁻¹ᵁ W.val
  let X_W : Scheme.{0} := U_X.toScheme
  let f_W : X_W ⟶ Spec (.of Γ(Y, W)) := (f ∣_ W.val) ≫ W.property.isoSpec.hom
  let : X_W.Over (Spec (.of Γ(Y, W))) := OverClass.ofHom f_W
  let Z_W : Scheme.{0} := (i ⁻¹ᵁ U_X).toScheme
  let i_W : Z_W ⟶ X_W := i ∣_ U_X
  have : AlgebraicGeometry.IsClosedImmersion i_W :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion)
      (isPullback_morphismRestrict i U_X).flip inferInstance
  have : TauCeti.AlgebraicGeometry.IsRegular X_W :=
    TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion U_X.ι
  have : AlgebraicGeometry.IsReduced Z_W := by
    have : ∀ x : Z_W, _root_.IsReduced (Z_W.presheaf.stalk x) := fun x =>
      let : IsRegularLocalRing (Z.presheaf.stalk ((i ⁻¹ᵁ U_X).ι x)) :=
        TauCeti.AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk _
      let : IsDomain (Z.presheaf.stalk ((i ⁻¹ᵁ U_X).ι x)) :=
        TauCeti.IsRegularLocalRing.isDomain
      let e := ((i ⁻¹ᵁ U_X).stalkIso x).commRingCatIsoToRingEquiv
      ⟨fun a ⟨n, hn⟩ => e.injective (by
        rw [map_zero]
        exact IsReduced.eq_zero _ ⟨n, by rw [← map_pow, hn, map_zero]⟩)⟩
    exact AlgebraicGeometry.isReduced_of_isReduced_stalk Z_W
  have hnodalW : AtWorstNodalOfRelativeDimensionOne (X_W ↘ Spec (.of Γ(Y, W))) :=
    (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
      W.property.isoSpec.hom).mpr
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := f ∣_ W.val))
  have : SyntomicOfRelativeDimension 1 (X_W ↘ Spec (.of Γ(Y, W))) := hnodalW.syntomic
  have hiW_reg : i_W.IsRegularImmersion 2 := by
    rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion] at hIncReg ⊢
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ (isPullback_morphismRestrict i U_X)]
    exact hIncReg.comap U_X.ι
  have hsingW : Set.range i_W =
      letI : LocallyOfFinitePresentation (X_W ↘ Spec (.of Γ(Y, W))) :=
        hnodalW.syntomic.locallyOfFinitePresentation
      ((X_W ↘ Spec (.of Γ(Y, W))).smoothLocus : Set X_W)ᶜ := by
    have : LocallyOfFinitePresentation (f ∣_ W.val) := inferInstance
    have : LocallyOfFinitePresentation (X_W ↘ Spec (.of Γ(Y, W))) :=
      hnodalW.syntomic.locallyOfFinitePresentation
    ext x
    simp only [Set.mem_range, Set.mem_compl_iff, SetLike.mem_coe]
    have hsm : x ∈ (X_W ↘ Spec (.of Γ(Y, W))).smoothLocus ↔ U_X.ι x ∈ f.smoothLocus := by
      rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus]
      have hcomm : U_X.ι ≫ f = (f ∣_ W.val) ≫ W.val.ι := (morphismRestrict_ι f W.val).symm
      have hpre : x ∈ U_X.ι ⁻¹ᵁ f.smoothLocus ↔ U_X.ι x ∈ f.smoothLocus := Iff.rfl
      have h1 : ((U_X.ι ≫ f).stalkMap x).hom.FormallySmooth ↔
          (f.stalkMap (U_X.ι x)).hom.FormallySmooth := by
        rw [← Scheme.Hom.mem_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq, hpre,
          Scheme.Hom.mem_smoothLocus]
      rw [← h1, hcomm, Scheme.Hom.stalkMap_comp]
      change ((f_W.stalkMap x).hom).FormallySmooth ↔ _
      rw [show f_W = (f ∣_ W.val) ≫ W.property.isoSpec.hom from rfl, Scheme.Hom.stalkMap_comp]
      have : IsIso (W.val.ι.stalkMap ((f ∣_ W.val) x)) := inferInstance
      have : IsIso (W.property.isoSpec.hom.stalkMap ((f ∣_ W.val) x)) := inferInstance
      exact (formallySmooth_comp_iso_iff (asIso (W.property.isoSpec.hom.stalkMap _)) _).trans
        (formallySmooth_comp_iso_iff (asIso (W.val.ι.stalkMap _)) _).symm
    rw [hsm]
    have hsing_x : U_X.ι x ∈ Set.range i ↔ U_X.ι x ∉ f.smoothLocus := by
      have := Set.ext_iff.mp hsing (U_X.ι x)
      simpa using this
    rw [← hsing_x]
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(i ⁻¹ᵁ U_X).ι z, ?_⟩
      exact (congrArg (fun k : Z_W ⟶ X => k z) (morphismRestrict_ι i U_X)).symm
    · rintro ⟨z, hz⟩
      have hzU : z ∈ i ⁻¹ᵁ U_X := by
        change i z ∈ U_X
        rw [hz]
        exact x.2
      refine ⟨⟨z, hzU⟩, ?_⟩
      apply Subtype.ext
      have h1 := congrArg (fun k : Z_W ⟶ X => k ⟨z, hzU⟩) (morphismRestrict_ι i U_X)
      exact h1.trans hz
  exact ker_eq_singularLocus_of_isRegularImmersion_two hnodalW i_W hiW_reg hsingW

/-- For any `GWSmoothingAmbient`, on every affine open `W` of its base chart `ambient.chart.base`,
the restricted ambient nodal inclusion `i_W : Z_W ⟶ X_W` has kernel ideal sheaf equal to the
relative singular locus `X_W.singularLocus Γ(ambient.chart.base, W)`. -/
theorem gwSmoothingAmbient_chart_inclusion_ker_eq_singularLocus
    {C M : StackOver Ground} {π : StackOver.Hom C M}
    (ambient : GWSmoothingAmbient π)
    (W : ambient.chart.base.affineOpens) :
    let U_X : ambient.chart.curve.Opens := ambient.chart.family ⁻¹ᵁ W.val
    let X_W : Scheme.{0} := U_X.toScheme
    let f_W : X_W ⟶ Spec (.of Γ(ambient.chart.base, W)) :=
      (ambient.chart.family ∣_ W.val) ≫ W.property.isoSpec.hom
    letI : X_W.Over (Spec (.of Γ(ambient.chart.base, W))) := OverClass.ofHom f_W
    let i_W : (ambient.inclusion ⁻¹ᵁ U_X).toScheme ⟶ X_W :=
      ambient.inclusion ∣_ U_X
    haveI : PrestableFamily (ambient.chart.family ∣_ W.val) :=
      letI := ambient.chart.prestable
      inferInstance
    haveI : AtWorstNodalOfRelativeDimensionOne (X_W ↘ Spec (.of Γ(ambient.chart.base, W))) :=
      (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
        W.property.isoSpec.hom).mpr
        (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := ambient.chart.family ∣_ W.val))
    haveI : SyntomicOfRelativeDimension 1 (X_W ↘ Spec (.of Γ(ambient.chart.base, W))) :=
      (‹AtWorstNodalOfRelativeDimensionOne (X_W ↘ Spec (.of Γ(ambient.chart.base, W)))›).syntomic
    i_W.ker = X_W.singularLocus Γ(ambient.chart.base, W) := by
  have : PrestableFamily ambient.chart.family := ambient.chart.prestable
  have : LocallyOfFinitePresentation ambient.chart.family := ambient.fp
  have : AlgebraicGeometry.IsClosedImmersion ambient.inclusion := ambient.closed
  -- Step 1: `ambient.chart.toCurve` and `ambient.toNodes` are étale surjective, hence smooth atlases.
  have hchartCart : IsTwoCartesian ambient.chart.toCurve (schemeStackMap ambient.chart.family)
      ambient.family.left ambient.chart.toBase :=
    ⟨ambient.chart.cartesian.square, ambient.chart.cartesian.apex_eq,
      ambient.chart.cartesian.fst_heq, ambient.chart.cartesian.snd_heq⟩
  have htoCurveEtale : IsRepresentableWith (HoldsViaSome @Etale) ambient.chart.toCurve :=
    isRepresentableWith_fst_of_isTwoCartesian hchartCart ambient.etale
  have htoCurveSurj : IsRepresentableWith (HoldsViaSome @Surjective) ambient.chart.toCurve :=
    isRepresentableWith_fst_of_isTwoCartesian hchartCart ambient.covers
  have htoCurveSmooth : IsRepresentableWith (HoldsViaSome @Smooth) ambient.chart.toCurve :=
    ⟨htoCurveEtale.1, htoCurveEtale.2.1, fun T s => by
      obtain ⟨R, π', hπ'⟩ := htoCurveEtale.2.2 T s
      exact ⟨R, π', @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ'⟩⟩
  let aTotal : SmoothAtlas ambient.total.X.toSchPseudofunctor :=
    ⟨ambient.chart.curve, ambient.chart.toCurve, htoCurveSmooth, htoCurveSurj⟩
  have htoNodesEtale : IsRepresentableWith (HoldsViaSome @Etale) ambient.toNodes :=
    isRepresentableWith_fst_of_isTwoCartesian ambient.nodeSquare htoCurveEtale
  have htoNodesSurj : IsRepresentableWith (HoldsViaSome @Surjective) ambient.toNodes :=
    isRepresentableWith_fst_of_isTwoCartesian ambient.nodeSquare htoCurveSurj
  have htoNodesSmooth : IsRepresentableWith (HoldsViaSome @Smooth) ambient.toNodes :=
    ⟨htoNodesEtale.1, htoNodesEtale.2.1, fun T s => by
      obtain ⟨R, π', hπ'⟩ := htoNodesEtale.2.2 T s
      exact ⟨R, π', @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ'⟩⟩
  let aNodes : SmoothAtlas ambient.nodes.X.toSchPseudofunctor :=
    ⟨ambient.locus, ambient.toNodes, htoNodesSmooth, htoNodesSurj⟩
  -- Step 2: `ambient.chart.curve` and `ambient.locus` are regular schemes.
  have hGroundReg : TauCeti.AlgebraicGeometry.IsRegular Ground :=
    (TauCeti.AlgebraicGeometry.isRegular_Spec_iff (.of ℂ)).mpr inferInstance
  let strCurve : ambient.chart.curve ⟶ Ground :=
    ambient.total.str
      ((aTotal.map.app (.mk (op aTotal.U))).toFunctor.obj
        (show ULift.{1} (Discrete (aTotal.U ⟶ aTotal.U)) from ⟨⟨𝟙 aTotal.U⟩⟩))
  have hSmoothCurve : Smooth strCurve :=
    (isSmoothOver_iff_forall_atlas ambient.total ambient.totalDM.1.isAlgebraicStack).mp
      ambient.smoothTotal aTotal
  have hRegCurve : TauCeti.AlgebraicGeometry.IsRegular ambient.chart.curve :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth strCurve
  let strLocus : ambient.locus ⟶ Ground :=
    ambient.nodes.str
      ((aNodes.map.app (.mk (op aNodes.U))).toFunctor.obj
        (show ULift.{1} (Discrete (aNodes.U ⟶ aNodes.U)) from ⟨⟨𝟙 aNodes.U⟩⟩))
  have hSmoothLocus : Smooth strLocus :=
    (isSmoothOver_iff_forall_atlas ambient.nodes ambient.nodesDM.1.isAlgebraicStack).mp
      ambient.smoothNodes aNodes
  have hRegLocus : TauCeti.AlgebraicGeometry.IsRegular ambient.locus :=
    TauCeti.AlgebraicGeometry.IsRegular.of_smooth strLocus
  -- Step 3: `ambient.inclusion.IsRegularImmersion 2`.
  have hIncReg : ambient.inclusion.IsRegularImmersion 2 := by
    rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
      Scheme.IdealSheafData.isLocallyRegular_iff]
    have hregAtlas :=
      ((isStackRegularClosedImmersionOfCodimension_iff 2 ambient.inc.left).mp
        ambient.regular).2.2 aTotal ambient.locus ambient.inclusion ambient.toNodes
        ambient.nodeSquare
    intro y hy
    rw [← SetLike.mem_coe, Scheme.Hom.support_ker,
      ambient.inclusion.isClosedEmbedding.isClosed_range.closure_eq] at hy
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨V, rs, hzV, hlen, hreg_rs, hideal⟩ := hregAtlas.2 z
    exact ⟨V, hzV, rs, hlen, hreg_rs, hideal.symm⟩
  -- Step 4: Apply `ker_morphismRestrict_eq_singularLocus`.
  exact ker_morphismRestrict_eq_singularLocus ambient.chart.family ambient.inclusion
    hIncReg ambient.singular W

end HodgeAtoms.Stack

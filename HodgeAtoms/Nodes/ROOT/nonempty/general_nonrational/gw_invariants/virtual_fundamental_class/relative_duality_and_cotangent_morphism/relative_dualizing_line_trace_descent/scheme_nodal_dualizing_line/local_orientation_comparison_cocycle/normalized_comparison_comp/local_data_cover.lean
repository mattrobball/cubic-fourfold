module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_cocycle.normalized_comparison_comp.local_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.chart_comparison_gluing.affine_local_data_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Regular.Flat

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace HodgeAtoms

universe u

/-- The base square of an affine presentation of an étale lci chart. -/
private lemma presentation_base_comm {S C : Scheme.{u}} {f : C ⟶ S} {B : LCICurveChart f}
    {R L : Type u} [CommRing R] [CommRing L] [Algebra R L]
    {base : Spec (CommRingCat.of R) ⟶ S} (V : AffineLCIChartPresentation B (B := L) base) :
    Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ base = V.source ≫ B.e ≫ f := by
  rw [IsScalarTower.algebraMap_eq R V.extension.Ring L, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc, ← V.overBase, ← Category.assoc, ← V.cartesian.w, Category.assoc, B.comm]

/-- Scalar towers over an open affine of the base are detected after composing with the base. -/
private lemma isScalarTower_of_spec {S : Scheme.{u}} {R K M : Type u} [CommRing R] [CommRing K]
    [CommRing M] [Algebra R K] [Algebra R M] [Algebra K M]
    (base : Spec (CommRingCat.of R) ⟶ S) [IsOpenImmersion base]
    (h : Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ base =
      Spec.map (CommRingCat.ofHom (algebraMap R M)) ≫ base) :
    IsScalarTower R K M := by
  refine IsScalarTower.of_algebraMap_eq fun a => ?_
  have h1 : Spec.map (CommRingCat.ofHom ((algebraMap K M).comp (algebraMap R K))) =
      Spec.map (CommRingCat.ofHom (algebraMap R M)) := by
    apply (cancel_mono base).mp
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, h]
  have h2 := Spec.map_injective h1
  exact (congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom h2)) a).symm

/-- The sections over an affine open of a smooth scheme of relative dimension `d` form a smooth
algebra over the sections of an affine open of the base below it. -/
private lemma smooth_appLE {X Y : Scheme.{u}} (p : X ⟶ Y) (d : ℕ)
    [SmoothOfRelativeDimension d p] {U : Y.Opens} (hU : IsAffineOpen U) {V : X.Opens}
    (hV : IsAffineOpen V) (e : V ≤ p ⁻¹ᵁ U) :
    letI := (p.appLE U V e).hom.toAlgebra
    SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(X, V)))) ∧
      Algebra.Smooth Γ(Y, U) Γ(X, V) := by
  letI := (p.appLE U V e).hom.toAlgebra
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hsm : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom
      (algebraMap Γ(Y, U) Γ(X, V)))) := by
    have hsm_p : SmoothOfRelativeDimension d (hV.fromSpec ≫ p) := by
      have : IsOpenImmersion hV.fromSpec := hV.isOpenImmersion_fromSpec
      have h := (inferInstance : SmoothOfRelativeDimension (0 + d) (hV.fromSpec ≫ p))
      simpa using h
    have hsq : hV.fromSpec ≫ p =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(X, V))) ≫ hU.fromSpec :=
      (IsAffineOpen.SpecMap_appLE_fromSpec p hU hV e).symm
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(X, V)))) (𝟙 _)
        hU.fromSpec (hV.fromSpec ≫ p) := by
      refine IsOpenImmersion.isPullback _ (𝟙 _) hU.fromSpec (hV.fromSpec ≫ p)
        (by rw [Category.id_comp, hsq]) ?_
      rw [hsq, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange, Scheme.Hom.preimage_top]
      ext z
      simp [Scheme.Hom.opensRange]
    exact MorphismProperty.of_isPullback hpb.flip hsm_p
  refine ⟨hsm, ?_⟩
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) Γ(X, V)))) :=
    SmoothOfRelativeDimension.smooth d _
  exact RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp
    inferInstance)

/-- Around a point `x` of the chart space of an étale lci chart `B`, inside a given open `O`, and
over an affine open `W_S` of the base containing the image of `x`, there is an affine presentation
of `B` whose ambient algebra is standard smooth over the base, together with a regular sequence of
length `d - 1` generating the kernel of the presentation. -/
private lemma exists_chartPresentation {S C : Scheme.{u}} {f : C ⟶ S} (B : LCICurveChart f)
    {W_S : S.Opens} (hWS : IsAffineOpen W_S) (x : B.W) (O : B.W.Opens) (hxO : x ∈ O)
    (hxS : B.p.base (B.i.base x) ∈ W_S) :
    ∃ (W_V : B.W.Opens) (hWV : IsAffineOpen W_V) (_ : x ∈ W_V) (_ : W_V ≤ O)
      (_ : Algebra Γ(S, W_S) Γ(B.W, W_V))
      (V : AffineLCIChartPresentation B (B := Γ(B.W, W_V)) hWS.fromSpec)
      (rs : List V.extension.Ring),
      V.source = hWV.fromSpec ∧
      RingTheory.Sequence.IsRegular V.extension.Ring rs ∧
      RingHom.ker (algebraMap V.extension.Ring Γ(B.W, W_V)) = Ideal.ofList rs ∧
      rs.length = B.d - 1 ∧
      SmoothOfRelativeDimension B.d
        (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, W_S) V.extension.Ring))) ∧
      Algebra.IsStandardSmooth Γ(S, W_S) V.extension.Ring := by
  classical
  let _ : SmoothOfRelativeDimension B.d B.p := B.smooth
  let _ : IsClosedImmersion B.i := B.regular.1
  let R := Γ(S, W_S)
  let base : Spec (CommRingCat.of R) ⟶ S := hWS.fromSpec
  have : IsOpenImmersion base := hWS.isOpenImmersion_fromSpec
  -- Step 1: a basic open of a regularity chart of `B.i`, inside `O` and over `W_S`.
  obtain ⟨W_B0, hxB0, rs0, hrs0, hI0⟩ := B.regular.2 x
  let O_r : B.P.Opens :=
    ⟨(B.i.base '' (O : Set B.W)ᶜ)ᶜ,
      (B.i.isClosedEmbedding.isClosedMap _ O.isOpen.isClosed_compl).isOpen_compl⟩
  have hOr_pre : B.i ⁻¹ᵁ O_r = O := by
    ext w
    change B.i.base w ∉ B.i.base '' (O : Set B.W)ᶜ ↔ w ∈ O
    constructor
    · intro h
      by_contra hw
      exact h ⟨w, hw, rfl⟩
    · rintro hw ⟨w', hw', hEq⟩
      exact hw' (B.i.isClosedEmbedding.injective hEq ▸ hw)
  have hxOr : B.i.base x ∈ O_r := by
    have : x ∈ B.i ⁻¹ᵁ O_r := hOr_pre.symm ▸ hxO
    exact this
  let O_target : B.P.Opens := W_B0.1 ⊓ (B.p ⁻¹ᵁ W_S) ⊓ O_r
  have hxTarget : B.i.base x ∈ O_target := ⟨⟨hxB0, hxS⟩, hxOr⟩
  obtain ⟨gB, hgB_le, hx_gB⟩ := W_B0.2.exists_basicOpen_le ⟨B.i.base x, hxTarget⟩ hxB0
  let W_B1 : B.P.Opens := B.P.basicOpen gB
  have hWB1 : IsAffineOpen W_B1 := W_B0.2.basicOpen gB
  have hWB1_le_S : W_B1 ≤ B.p ⁻¹ᵁ W_S := fun _ hz => (hgB_le hz).1.2
  have hWB1_le_Or : W_B1 ≤ O_r := fun _ hz => (hgB_le hz).2
  let P1 := Γ(B.P, W_B1)
  let res1 : Γ(B.P, W_B0) →+* P1 := (B.P.presheaf.map (homOfLE (B.P.basicOpen_le gB)).op).hom
  let _ : Algebra Γ(B.P, W_B0) P1 := res1.toAlgebra
  have : IsLocalization.Away gB P1 := W_B0.2.isLocalization_basicOpen gB
  let rs1 : List P1 := rs0.map res1
  have hI1 : B.i.ker.ideal (B.P.affineBasicOpen gB) = Ideal.ofList rs1 := by
    rw [← B.i.ker.map_ideal_basicOpen W_B0 gB, ← hI0]
    simp only [Ideal.ofList, Ideal.map_span, rs1]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
    rfl
  have hwk1 : RingTheory.Sequence.IsWeaklyRegular P1 rs1 :=
    hrs0.toIsWeaklyRegular.of_isLocalization P1 (Submonoid.powers gB)
  -- Step 2: shrink to a basic open on which the ambient algebra is standard smooth.
  let _ : Algebra R P1 := (B.p.appLE W_S W_B1 hWB1_le_S).hom.toAlgebra
  have hsm1 : Algebra.Smooth R P1 := (smooth_appLE B.p B.d hWS hWB1 hWB1_le_S).2
  obtain ⟨sStd, hs_span, hs_std⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R P1
  have hcov := (hWB1.iSup_basicOpen_eq_self_iff (s := sStd)).mpr hs_span
  have hxB1 : B.i.base x ∈ W_B1 := hx_gB
  rw [← hcov] at hxB1
  obtain ⟨⟨t, ht⟩, hxt⟩ := TopologicalSpace.Opens.mem_iSup.mp hxB1
  let W_B : B.P.Opens := B.P.basicOpen t
  have hWB : IsAffineOpen W_B := hWB1.basicOpen t
  have hWB_le1 : W_B ≤ W_B1 := B.P.basicOpen_le t
  have hWB_le_S : W_B ≤ B.p ⁻¹ᵁ W_S := hWB_le1.trans hWB1_le_S
  have hWB_le_Or : W_B ≤ O_r := hWB_le1.trans hWB1_le_Or
  let P_B := Γ(B.P, W_B)
  let res2 : P1 →+* P_B := (B.P.presheaf.map (homOfLE hWB_le1).op).hom
  let _ : Algebra P1 P_B := res2.toAlgebra
  have : IsLocalization.Away t P_B := hWB1.isLocalization_basicOpen t
  let _ : Algebra R P_B := (B.p.appLE W_S W_B hWB_le_S).hom.toAlgebra
  have : IsScalarTower R P1 P_B := IsScalarTower.of_algebraMap_eq fun a => by
    change (B.p.appLE W_S W_B hWB_le_S).hom a =
      (B.P.presheaf.map (homOfLE hWB_le1).op).hom ((B.p.appLE W_S W_B1 hWB1_le_S).hom a)
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hstd : Algebra.IsStandardSmooth R P_B := by
    have : Algebra.IsStandardSmooth R (Localization.Away t) := hs_std t ht
    exact Algebra.IsStandardSmooth.of_algEquiv
      ((IsLocalization.algEquiv (Submonoid.powers t) (Localization.Away t) P_B).restrictScalars R)
  obtain ⟨hsm_PB_Spec, hsmPB⟩ := smooth_appLE B.p B.d hWS hWB hWB_le_S
  -- Step 3: the presentation.
  let W_V : B.W.Opens := B.i ⁻¹ᵁ W_B
  have hWV : IsAffineOpen W_V := hWB.preimage B.i
  have hxWV : x ∈ W_V := hxt
  have hWV_le : W_V ≤ O := by
    rw [← hOr_pre]
    exact fun w hw => hWB_le_Or hw
  let L := Γ(B.W, W_V)
  let pB_to_L : P_B →+* L := (B.i.app W_B).hom
  have hpB_to_L_surj : Function.Surjective pB_to_L := B.i.app_surjective W_B hWB
  let algRL : Algebra R L := (pB_to_L.comp (algebraMap R P_B)).toAlgebra
  let pB_alg : P_B →ₐ[R] L :=
    { toRingHom := pB_to_L
      commutes' := fun _ => rfl }
  have hBi_sq : hWV.fromSpec ≫ B.i = Spec.map (CommRingCat.ofHom pB_to_L) ≫ hWB.fromSpec := by
    have h1 := (IsAffineOpen.SpecMap_appLE_fromSpec B.i hWB hWV le_rfl).symm
    simpa [pB_to_L, Scheme.Hom.app_eq_appLE] using h1
  let V : AffineLCIChartPresentation B (B := L) base :=
    { extension := Algebra.Extension.ofSurjective pB_alg hpB_to_L_surj
      smooth := hsmPB
      ambient := hWB.fromSpec
      ambientOpen := hWB.isOpenImmersion_fromSpec
      source := hWV.fromSpec
      sourceOpen := hWV.isOpenImmersion_fromSpec
      overBase := (IsAffineOpen.SpecMap_appLE_fromSpec B.p hWS hWB hWB_le_S).symm
      cartesian := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom pB_to_L))
        hWV.fromSpec hWB.fromSpec B.i hBi_sq
        (by rw [hWB.opensRange_fromSpec, hWV.opensRange_fromSpec])).flip }
  -- Step 4: the regular sequence.
  let rs_B : List P_B := rs1.map res2
  have hker_PB : RingHom.ker pB_to_L = Ideal.ofList rs_B := by
    have hkerW : B.i.ker.ideal (B.P.affineBasicOpen (U := ⟨W_B1, hWB1⟩) t) =
        Ideal.ofList rs_B := by
      rw [← B.i.ker.map_ideal_basicOpen ⟨W_B1, hWB1⟩ t]
      change Ideal.map res2 (B.i.ker.ideal (B.P.affineBasicOpen gB)) = _
      rw [hI1]
      exact Ideal.map_ofList res2 rs1
    rw [← hkerW, Scheme.Hom.ker_apply]
    rfl
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Spec (CommRingCat.of L), hWV.fromSpec.base x₀ = x := by
    have : x ∈ Set.range hWV.fromSpec.base := by rw [hWV.range_fromSpec]; exact hxWV
    exact this
  have hreg_PB : RingTheory.Sequence.IsRegular P_B rs_B := by
    have hwk : RingTheory.Sequence.IsWeaklyRegular P_B rs_B :=
      hwk1.of_isLocalization P_B (Submonoid.powers t)
    refine ⟨hwk, ?_⟩
    intro htop
    have h1 : (1 : P_B) ∈ RingHom.ker pB_to_L := by
      rw [hker_PB]
      have : Ideal.ofList rs_B = ⊤ := by
        rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
        exact htop.symm
      rw [this]
      trivial
    rw [RingHom.mem_ker, map_one] at h1
    exact x₀.2.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ Ideal.zero_mem _))
  have hlen_PB : rs_B.length = B.d - 1 := by
    have hIdL : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ V.source = V.source ≫ 𝟙 B.W := by
      rw [Algebra.algebraMap_self]
      change Spec.map (𝟙 (CommRingCat.of L)) ≫ V.source = V.source ≫ 𝟙 B.W
      simp
    have : Algebra.Smooth R V.extension.Ring := V.smooth
    have : IsOpenImmersion V.ambient := V.ambientOpen
    have : IsOpenImmersion V.source := V.sourceOpen
    have : IsClosedImmersion B.i := B.regular.1
    have hRks := affineOrientationComparisonAffineRanks
      (R := R) (B := L) (T := L) base B.p B.d (B.d - 1) B.i
      (hasConstantRank_of_free_cover _ _ B.conormalRank) V.source V.extension V.ambient
      V.overBase V.cartesian
    have hrk1 : Module.rankAtStalk (R := L) V.extension.Cotangent x₀ = B.d - 1 := by
      have hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
      have h1 := hRks.rank₁ x₀
      have h2 := congrFun (Module.rankAtStalk_eq_of_equiv
        (HomologicalComplex.doubleXIso₀
          (ModuleCat.ofHom (V.extension.cotangentComplex.baseChange L))
          hRel).toLinearEquiv) x₀
      have h3 := congrFun (Module.rankAtStalk_eq_of_equiv
        (TensorProduct.lid L V.extension.Cotangent)) x₀
      exact (h3.symm.trans h2.symm).trans h1
    obtain ⟨eMod⟩ := extension_cotangent_equiv_finsupp_of_regular V.extension rs_B.length rs_B
      hreg_PB hker_PB rfl
    have hrk2 : Module.rankAtStalk (R := L) V.extension.Cotangent x₀ = rs_B.length := by
      have h1 := congrFun (Module.rankAtStalk_eq_of_equiv eMod) x₀
      rw [h1]
      have h2 := congrFun (Module.rankAtStalk_eq_of_equiv
        (Finsupp.linearEquivFunOnFinite L L (Fin rs_B.length))) x₀
      rw [h2]
      have : Nontrivial L := ⟨⟨0, 1, fun h =>
        x₀.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ Ideal.zero_mem _))⟩⟩
      simp
      rfl
    exact hrk2.symm.trans hrk1
  exact ⟨W_V, hWV, hxWV, hWV_le, algRL, V, rs_B, rfl, hreg_PB, hker_PB, hlen_PB,
    hsm_PB_Spec, hstd⟩

/-- For composable étale chart maps `s : D.W ⟶ B.W` and `r : B.W ⟶ A.W` over `C`, adapted
three-chart affine data exist around every point of `D.W`.

The construction follows the two-chart case `chartComparisonAffineLocalData_cover`: affine
presentations of `A`, `B`, `D` over one standard-smooth affine chart of the base, nested under
`r` and `s`; the test chart over `B` is the common smooth refinement of the presentations of `A`
and `B`, and the test chart over `D` is the common smooth refinement of the tensor product of the
(standard smooth) ambient algebras of `A` and `B` with the presentation of `D`. -/
@[blueprint "normalized_chart_comparison_comp.local_data_cover"]
theorem normalizedCompositeLocalData_cover
    {S C : Scheme.{u}} (f : C ⟶ S) (A B D : LCICurveChart f)
    (r : B.W ⟶ A.W) (s : D.W ⟶ B.W) [Etale r] [Etale s]
    (hr : r ≫ A.e = B.e) (hs : s ≫ B.e = D.e) :
    ∀ x : D.W, Nonempty (NormalizedCompositeLocalData A B D r s x) := by
  classical
  intro x
  let _ : SmoothOfRelativeDimension A.d A.p := A.smooth
  let _ : IsClosedImmersion A.i := A.regular.1
  let z : B.W := s.base x
  let y : A.W := r.base z
  -- Step 1: Standard-smooth affine chart `(W_S, W_A)` of `A.p` around `A.i y`.
  obtain ⟨W_S, hWS, W_A, hWA, hyA, eA, hstdA⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := A.d) (f := A.p) (A.i.base y)
  let R := Γ(S, W_S)
  let base : Spec (CommRingCat.of R) ⟶ S := hWS.fromSpec
  have : IsOpenImmersion base := hWS.isOpenImmersion_fromSpec
  let P_A := Γ(A.P, W_A)
  let _ : Algebra R P_A := (A.p.appLE W_S W_A eA).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension A.d R P_A :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap A.d).mp hstdA
  have hsmPA : Algebra.Smooth R P_A := by
    have : Algebra.IsStandardSmooth R P_A :=
      Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth A.d
    infer_instance
  let W_U : A.W.Opens := A.i ⁻¹ᵁ W_A
  have hWU : IsAffineOpen W_U := hWA.preimage A.i
  let K := Γ(A.W, W_U)
  let pA_to_K : P_A →+* K := (A.i.app W_A).hom
  have hpA_to_K_surj : Function.Surjective pA_to_K := A.i.app_surjective W_A hWA
  let _ : Algebra R K := (pA_to_K.comp (algebraMap R P_A)).toAlgebra
  let pA_alg : P_A →ₐ[R] K :=
    { toRingHom := pA_to_K
      commutes' := fun _ => rfl }
  have hAi_sq : hWU.fromSpec ≫ A.i = Spec.map (CommRingCat.ofHom pA_to_K) ≫ hWA.fromSpec := by
    have h1 := (IsAffineOpen.SpecMap_appLE_fromSpec A.i hWA hWU le_rfl).symm
    simpa [pA_to_K, Scheme.Hom.app_eq_appLE] using h1
  let UA : AffineLCIChartPresentation A (B := K) base :=
    { extension := Algebra.Extension.ofSurjective pA_alg hpA_to_K_surj
      smooth := hsmPA
      ambient := hWA.fromSpec
      ambientOpen := hWA.isOpenImmersion_fromSpec
      source := hWU.fromSpec
      sourceOpen := hWU.isOpenImmersion_fromSpec
      overBase := (IsAffineOpen.SpecMap_appLE_fromSpec A.p hWS hWA eA).symm
      cartesian := (IsOpenImmersion.isPullback (Spec.map (CommRingCat.ofHom pA_to_K))
        hWU.fromSpec hWA.fromSpec A.i hAi_sq
        (by rw [hWA.opensRange_fromSpec, hWU.opensRange_fromSpec])).flip }
  have hyWU : y ∈ W_U := hyA
  -- Step 2: presentation of `B` around `z` inside `r⁻¹ W_U`.
  have hzS : B.p.base (B.i.base z) ∈ W_S := by
    have h1 : (B.i ≫ B.p).base z = (r ≫ A.i ≫ A.p).base z := by
      rw [B.comm, A.comm, ← hr, Category.assoc]
    change (B.i ≫ B.p).base z ∈ W_S
    rw [h1]
    exact eA hyA
  obtain ⟨W_VB, hWVB, hzVB, hVB_le, algRM, UB, rsB, hUBsrc, hregB, hkerB, hlenB, hsmB, hstdB⟩ :=
    exists_chartPresentation B hWS z (r ⁻¹ᵁ W_U) hyWU hzS
  -- Step 3: presentation of `D` around `x` inside `s⁻¹ W_VB`.
  have hxS : D.p.base (D.i.base x) ∈ W_S := by
    have h1 : (D.i ≫ D.p).base x = (s ≫ B.i ≫ B.p).base x := by
      rw [D.comm, B.comm, ← hs, Category.assoc]
    change (D.i ≫ D.p).base x ∈ W_S
    rw [h1]
    exact hzS
  obtain ⟨W_VD, hWVD, hxVD, hVD_le, algRL, V, rsD, hVsrc, hregD, hkerD, hlenD, hsmD, -⟩ :=
    exists_chartPresentation D hWS x (s ⁻¹ᵁ W_VB) hzVB hxS
  let M := Γ(B.W, W_VB)
  let L := Γ(D.W, W_VD)
  -- Step 4: the étale ring maps `K → M → L` and the scalar towers.
  let _ : Algebra K M := (r.appLE W_U W_VB hVB_le).hom.toAlgebra
  let _ : Algebra M L := (s.appLE W_VB W_VD hVD_le).hom.toAlgebra
  let _ : Algebra K L := ((algebraMap M L).comp (algebraMap K M)).toAlgebra
  have : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hAB : Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ UA.source = UB.source ≫ r := by
    rw [hUBsrc]
    exact IsAffineOpen.SpecMap_appLE_fromSpec r hWU hWVB hVB_le
  have hBD : Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ UB.source = V.source ≫ s := by
    rw [hUBsrc, hVsrc]
    exact IsAffineOpen.SpecMap_appLE_fromSpec s hWVB hWVD hVD_le
  have : IsOpenImmersion UA.source := UA.sourceOpen
  have : IsOpenImmersion UB.source := UB.sourceOpen
  have : IsOpenImmersion V.source := V.sourceOpen
  have : Etale A.e := A.etale
  have : Etale B.e := B.etale
  have : Etale D.e := D.etale
  have : IsScalarTower R K M := isScalarTower_of_spec base (by
    rw [presentation_base_comm UA, ← Category.assoc, hAB, Category.assoc, ← Category.assoc r, hr,
      presentation_base_comm UB])
  have : IsScalarTower R M L := isScalarTower_of_spec base (by
    rw [presentation_base_comm UB, ← Category.assoc, hBD, Category.assoc, ← Category.assoc s, hs,
      presentation_base_comm V])
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap R L a = algebraMap M L (algebraMap K M (algebraMap R K a))
    rw [← IsScalarTower.algebraMap_apply R K M, ← IsScalarTower.algebraMap_apply R M L]
  have : Algebra.Etale K M := by
    have : Etale (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ UA.source) := by
      rw [hAB]
      infer_instance
    have h2 : Etale (Spec.map (CommRingCat.ofHom (algebraMap K M))) :=
      Etale.of_comp (Spec.map (CommRingCat.ofHom (algebraMap K M))) UA.source
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h2)
  have : Algebra.Etale M L := by
    have : Etale (Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ UB.source) := by
      rw [hBD]
      infer_instance
    have h2 : Etale (Spec.map (CommRingCat.ofHom (algebraMap M L))) :=
      Etale.of_comp (Spec.map (CommRingCat.ofHom (algebraMap M L))) UB.source
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp h2)
  -- Step 5: the test chart over `B`.
  have : Algebra.Smooth R UB.extension.Ring := UB.smooth
  have : SmoothOfRelativeDimension B.d
      (Spec.map (CommRingCat.ofHom (algebraMap R UB.extension.Ring))) := hsmB
  let uB : P_A →ₐ[R] M := (IsScalarTower.toAlgHom R K M).comp pA_alg
  have heB : Spec.map (CommRingCat.ofHom (algebraMap R M)) ≫ base = (UB.source ≫ B.e) ≫ f := by
    rw [Category.assoc, presentation_base_comm UB]
  obtain ⟨DB, TB, eWB, liftA₁, liftB₁, heWB, hTB, hliftA₁, hliftB₁⟩ :=
    exists_commonSmoothRefinement (S := S) (C := C) (f := f)
      (R := R) (P₁ := P_A) (P₂ := UB.extension.Ring) (L := M) A.d B.d A.positive B.positive
      base (UB.source ≫ B.e) heB uB (IsScalarTower.toAlgHom R UB.extension.Ring M)
      UB.extension.algebraMap_surjective rsB hregB hkerB hlenB
  let sB : DB.W ⟶ B.W := eWB.hom ≫ UB.source
  have : Etale sB := inferInstance
  have hsB : sB ≫ B.e = DB.e := by
    simpa [sB, Category.assoc] using heWB
  have hvB : TB.source ≫ sB = UB.source := by
    rw [← Category.assoc, hTB, Category.id_comp]
  let liftAB : UA.extension.Hom TB.extension :=
    { toRingHom := liftA₁.toRingHom
      toRingHom_algebraMap := liftA₁.commutes
      algebraMap_toRingHom := hliftA₁ }
  let liftBB : UB.extension.Hom TB.extension :=
    { toRingHom := liftB₁.toRingHom
      toRingHom_algebraMap := liftB₁.commutes
      algebraMap_toRingHom := hliftB₁ }
  -- Step 6: the test chart over `D`, refining the ambient algebras of `A`, `B` and `D`.
  obtain ⟨ιB, σB, _, _, ⟨PB⟩⟩ := hstdB.out
  have : Algebra.IsStandardSmoothOfRelativeDimension PB.dimension R UB.extension.Ring :=
    PB.isStandardSmoothOfRelativeDimension rfl
  let P₁ := UB.extension.Ring ⊗[R] P_A
  have : Algebra.IsStandardSmoothOfRelativeDimension (A.d + PB.dimension) R P₁ :=
    Algebra.IsStandardSmoothOfRelativeDimension.trans PB.dimension A.d R UB.extension.Ring P₁
  have : Algebra.Smooth R V.extension.Ring := V.smooth
  have : SmoothOfRelativeDimension D.d
      (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring))) := hsmD
  let fB : UB.extension.Ring →ₐ[R] L :=
    (IsScalarTower.toAlgHom R M L).comp (IsScalarTower.toAlgHom R UB.extension.Ring M)
  let fA : P_A →ₐ[R] L := (IsScalarTower.toAlgHom R K L).comp pA_alg
  let uD : P₁ →ₐ[R] L := Algebra.TensorProduct.productMap fB fA
  have heD : Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ base = (V.source ≫ D.e) ≫ f := by
    rw [Category.assoc, presentation_base_comm V]
  have hd₁ : 1 ≤ A.d + PB.dimension := by
    have := A.positive
    omega
  obtain ⟨E, T, eWE, lift₁, lift₂, heWE, hTE, hlift₁, hlift₂⟩ :=
    exists_commonSmoothRefinement (S := S) (C := C) (f := f)
      (R := R) (P₁ := P₁) (P₂ := V.extension.Ring) (L := L) (A.d + PB.dimension) D.d hd₁
      D.positive base (V.source ≫ D.e) heD uD (IsScalarTower.toAlgHom R V.extension.Ring L)
      V.extension.algebraMap_surjective rsD hregD hkerD hlenD
  let t : E.W ⟶ D.W := eWE.hom ≫ V.source
  have : Etale t := inferInstance
  have ht : t ≫ D.e = E.e := by
    simpa [t, Category.assoc] using heWE
  have hvT : T.source ≫ t = V.source := by
    rw [← Category.assoc, hTE, Category.id_comp]
  have hA : ∀ a : P_A, algebraMap T.extension.Ring L (lift₁ ((1 : UB.extension.Ring) ⊗ₜ[R] a)) =
      algebraMap K L (pA_to_K a) := by
    intro a
    rw [hlift₁]
    show fB 1 * fA a = _
    rw [map_one, one_mul]
    rfl
  have hB : ∀ b : UB.extension.Ring, algebraMap T.extension.Ring L (lift₁ (b ⊗ₜ[R] (1 : P_A))) =
      algebraMap M L (algebraMap UB.extension.Ring M b) := by
    intro b
    rw [hlift₁]
    show fB b * fA 1 = _
    rw [map_one, mul_one]
    rfl
  let liftAT : UA.extension.Hom T.extension :=
    { toRingHom := (lift₁.comp Algebra.TensorProduct.includeRight).toRingHom
      toRingHom_algebraMap := (lift₁.comp Algebra.TensorProduct.includeRight).commutes
      algebraMap_toRingHom := hA }
  let liftBT : UB.extension.Hom T.extension :=
    { toRingHom := (lift₁.comp (Algebra.TensorProduct.includeLeft (S := R))).toRingHom
      toRingHom_algebraMap :=
        (lift₁.comp (Algebra.TensorProduct.includeLeft (S := R))).commutes
      algebraMap_toRingHom := hB }
  let liftDT : V.extension.Hom T.extension :=
    { toRingHom := lift₂.toRingHom
      toRingHom_algebraMap := lift₂.commutes
      algebraMap_toRingHom := hlift₂ }
  have hpoint : x ∈ Set.range V.source.base := by
    rw [hVsrc, hWVD.range_fromSpec]
    exact hxVD
  exact ⟨{
    R := R
    K := K
    M := M
    L := L
    base := base
    UA := UA
    UB := UB
    V := V
    hAB := hAB
    hBD := hBD
    DB := DB
    TB := TB
    sB := sB
    hsB := hsB
    hvB := hvB
    liftAB := liftAB
    liftBB := liftBB
    E := E
    T := T
    t := t
    ht := ht
    hvT := hvT
    liftAT := liftAT
    liftBT := liftBT
    liftDT := liftDT
    point_mem := hpoint }⟩

end HodgeAtoms

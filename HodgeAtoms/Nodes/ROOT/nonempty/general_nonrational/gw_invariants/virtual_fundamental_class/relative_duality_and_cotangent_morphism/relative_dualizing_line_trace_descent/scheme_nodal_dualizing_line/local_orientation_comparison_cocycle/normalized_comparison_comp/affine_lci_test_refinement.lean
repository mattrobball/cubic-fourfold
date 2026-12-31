module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.affine_lci_chart_presentation
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimLocal
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.nodal_lci_chart_exists.conormal_free_over_regular_sequence_open
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothPermanence
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.ClosedComposition
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.ClosedBridge
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.NoetherianRegularKoszul
import StacksFrontier.AlgebraicGeometry.Intersection.ReductionToTheDiagonal.DiagonalRegularSequence
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimConormalRank
import StacksFrontier.AlgebraicGeometry.Thickenings.UnramifiedPairSplitConormalSequence
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.TwoImmersionsConormalMono
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.TwoImmersionsConormalExact
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalRank
import StacksFrontier.AlgebraicGeometry.FiberRank.ConstantRank

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

/-- The immersion of an lci curve chart is a regular immersion of codimension
`A.d - 1`: the local regular sequences coming from `A.regular` have length
`A.d - 1`, since the conormal sheaf is free of both ranks near each point. -/
private theorem LCICurveChart_isRegularImmersion_i {S C : Scheme.{u}} {f : C ⟶ S}
    (A : LCICurveChart f) [IsImmersion A.i] :
    A.i.IsRegularImmersion (A.d - 1) := by
  classical
  haveI : IsClosedImmersion A.i := A.regular.1
  rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
    Scheme.IdealSheafData.isLocallyRegular_iff]
  -- The conormal sheaf is finite locally free of constant rank `A.d - 1`
  -- (reusing the free-cover rank argument).
  have key : ∃ hflf : Scheme.Modules.isFiniteLocallyFree A.W A.i.conormal.obj,
      ∀ x : A.W, TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank
        ⟨A.i.conormal.obj, hflf⟩ x = A.d - 1 := by
    choose U hU e using A.conormalRank
    have hcov : TopologicalSpace.IsOpenCover U :=
      eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hU x⟩
    let q : SheafOfModules.LocalGeneratorsData.{u} (R := A.W.ringCatSheaf)
        A.i.conormal.obj :=
      { I := A.W
        X := U
        coversTop := (_root_.Opens.coversTop_iff _ _).mpr hcov
        generators x :=
          (SheafOfModules.free.generatingSections (ULift.{u} (Fin (A.d - 1)))).ofEpi
            (e x).some.hom }
    have hflf : Scheme.Modules.isFiniteLocallyFree A.W A.i.conormal.obj := by
      refine (SheafOfModules.isFiniteLocallyFree_iff_exists_isLocallyFreeData_isFiniteType
        A.i.conormal.obj).2 ⟨q, ?_, ?_⟩
      · constructor
        intro x
        exact (SheafOfModules.free.generatingSections (ULift.{u} (Fin (A.d - 1)))).isIso_ofEpi_π
          (e x).some.hom inferInstance
      · constructor
        intro x
        exact ⟨show Finite (ULift.{u} (Fin (A.d - 1))) from inferInstance⟩
    refine ⟨hflf, fun x => ?_⟩
    have : IsIso (q.generators x).π :=
      (SheafOfModules.free.generatingSections (ULift.{u} (Fin (A.d - 1)))).isIso_ofEpi_π
        (e x).some.hom inferInstance
    simpa [q] using TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_natCard
      ⟨A.i.conormal.obj, hflf⟩ (hU x) (q.generators x)
  obtain ⟨hflf, hrank⟩ := key
  intro y hy
  have hy' : y ∈ ((Scheme.Hom.ker A.i).support : Set A.P) := hy
  rw [Scheme.Hom.support_ker,
    (IsClosedImmersion.isClosedEmbedding A.i).isClosed_range.closure_eq] at hy'
  obtain ⟨z, rfl⟩ := hy'
  obtain ⟨U₀, hzU₀, rs₀, hrs₀, hker₀⟩ := A.regular.2 z
  -- The conormal sheaf is also free of rank `rs₀.length` near `z`, so the
  -- lengths agree.
  obtain ⟨e₁⟩ := conormal_free_over_regular_sequence_open A.i U₀ rs₀
    hrs₀.toIsWeaklyRegular hker₀
  have hzWz : z ∈ A.i ⁻¹ᵁ U₀.val := hzU₀
  haveI : IsIso ((SheafOfModules.free.generatingSections
      (ULift.{u} (Fin rs₀.length))).ofEpi e₁.hom).π :=
    (SheafOfModules.free.generatingSections (ULift.{u} (Fin rs₀.length))).isIso_ofEpi_π
      e₁.hom inferInstance
  have hrank₁ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank
      ⟨A.i.conormal.obj, hflf⟩ z = rs₀.length := by
    have h := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_apply_eq_natCard
      ⟨A.i.conormal.obj, hflf⟩ hzWz
      ((SheafOfModules.free.generatingSections
        (ULift.{u} (Fin rs₀.length))).ofEpi e₁.hom)
    simpa using h
  have hlen : rs₀.length = A.d - 1 := hrank₁.symm.trans (hrank z)
  exact ⟨U₀, hzU₀, rs₀, hlen, hrs₀, hker₀.symm⟩

/-- Flat base change of a regular closed immersion of codimension `c`, in TauCeti's
sense: in a cartesian square over a flat morphism, the base change of a regular
immersion of codimension `c` is again one. -/
private theorem regularClosedCodim_flatBaseChange
    {Z X Z' X' : Scheme.{u}} {i : Z ⟶ X} [IsClosedImmersion i]
    {i' : Z' ⟶ X'} [IsClosedImmersion i'] {k : Z' ⟶ Z} {g : X' ⟶ X} [Flat g]
    (hpb : IsPullback i' k g i) {c : ℕ} (hi : i.IsRegularImmersion c) :
    i'.IsRegularImmersion c := by
  classical
  have equiv : ∀ {W Y : Scheme.{u}} (j : W ⟶ Y) [IsClosedImmersion j] {d : ℕ},
      j.IsRegularImmersion d ↔
        Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularClosedImmersionOfCodim j d := by
    intro W Y j _ d
    rw [Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularClosedImmersionOfCodim_iff_kerGeneratedBy]
    constructor
    · intro hjreg
      rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
        Scheme.IdealSheafData.isLocallyRegular_iff] at hjreg
      intro x hx
      have hxsupp : x ∈ ((Scheme.Hom.ker j).support : Set Y) := by
        rw [Scheme.Hom.support_ker]
        exact hx
      obtain ⟨U, hxU, rs, hlen, hreg, hideal⟩ := hjreg x hxsupp
      refine ⟨U, hxU, rs.length, rs.get, ?_, ?_⟩
      · rw [← Scheme.Hom.ker_apply, hideal]
        conv_lhs => rw [← List.ofFn_get rs]
        rw [Stacks.Ideal.ofList_ofFn]
      · refine ⟨hlen, ?_⟩
        rw [List.ofFn_get]
        exact hreg.toIsWeaklyRegular
    · intro hker
      rw [Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion,
        Scheme.IdealSheafData.isLocallyRegular_iff]
      intro x hxsupp
      have hx : x ∈ closure (Set.range j.base) := by
        have h : x ∈ ((Scheme.Hom.ker j).support : Set Y) := hxsupp
        rw [Scheme.Hom.support_ker] at h
        exact h
      obtain ⟨U, hxU, r, f, hkereq, hrc, hweak⟩ := hker x hx
      have hleprime : (Scheme.Hom.ker j).ideal U ≤
          (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal :=
        (Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf _ U hxU).mp hxsupp
      have hprimene : (U.property.primeIdealOf ⟨x, hxU⟩).asIdeal ≠ ⊤ :=
        Ideal.IsPrime.ne_top inferInstance
      refine ⟨U, hxU, List.ofFn f, ?_, ?_, ?_⟩
      · rw [List.length_ofFn]
        exact hrc
      · refine ⟨hweak, ?_⟩
        intro htopEq
        have hsmul : Ideal.ofList (List.ofFn f) • (⊤ : Submodule Γ(Y, U.val) Γ(Y, U.val)) =
            Ideal.ofList (List.ofFn f) := by
          rw [Ideal.smul_eq_mul, Ideal.mul_top]
        have hidtop : (Scheme.Hom.ker j).ideal U = ⊤ := by
          rw [Scheme.Hom.ker_apply, hkereq, ← Stacks.Ideal.ofList_ofFn, ← hsmul]
          exact htopEq.symm
        rw [hidtop] at hleprime
        exact hprimene (top_le_iff.mp hleprime)
      · rw [Scheme.Hom.ker_apply, hkereq, Stacks.Ideal.ofList_ofFn]
  exact (equiv i' (d := c)).mpr
    (Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularClosedImmersionOfCodim.of_isPullback
      hpb.flip ((equiv i (d := c)).mp hi))

/-- If a closed immersion followed by a smooth morphism is a regular closed immersion,
then the closed immersion itself is one. -/
private theorem regularClosed_of_comp_of_smooth {Z X Y : Scheme.{u}} {i : Z ⟶ X}
    [IsClosedImmersion i] {p : X ⟶ Y} [Smooth p]
    (h : HodgeAtoms.IsRegularClosedImmersion (i ≫ p)) :
    HodgeAtoms.IsRegularClosedImmersion i := by
  classical
  haveI : IsClosedImmersion (i ≫ p) := h.1
  have equiv : ∀ {W Y' : Scheme.{u}} (j : W ⟶ Y') [IsClosedImmersion j],
      HodgeAtoms.IsRegularClosedImmersion j ↔
        Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularImmersion j := by
    intro W Y' j _
    constructor
    · intro hj
      apply Stacks.AlgebraicGeometry.isRegularImmersion_of_isRegularIdealSheaf j
      rw [Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularIdealSheaf_iff_exists_affine_generators]
      intro x hx
      rw [Stacks.AlgebraicGeometry.definingIdealQuotient_support_eq_range j] at hx
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨U, hzU, rs, hrs, hideal⟩ := hj.2 z
      refine ⟨U, hzU, rs.length, rs.get, ?_, ?_⟩
      · rw [Stacks.AlgebraicGeometry.RegularIdealSheaf.isGeneratedByOn_definingIdealOfHom_iff,
          ← hideal]
        conv_lhs => rw [← List.ofFn_get rs]
        rw [Stacks.Ideal.ofList_ofFn]
      · rw [List.ofFn_get]
        exact hrs.toIsWeaklyRegular
    · intro hj
      have hreg := Stacks.Intersection.Diagonal.isRegularIdealSheaf_of_isRegularImmersion j hj
      refine ⟨inferInstance, fun z => ?_⟩
      have hx : j z ∈ Stacks.AlgebraicGeometry.RegularIdealSheaf.idealQuotientSupport
          Y'.toRingedSpace
          (Stacks.AlgebraicGeometry.RegularIdealSheaf.definingIdealOfHom j) := by
        rw [Stacks.AlgebraicGeometry.definingIdealQuotient_support_eq_range j]
        exact ⟨z, rfl⟩
      obtain ⟨U, hzU, r, f, hgen, hweak⟩ :=
        (Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularIdealSheaf_iff_exists_affine_generators
          Y' _).mp hreg (j z) hx
      have hkereq : (Scheme.Hom.ker j).ideal U = Ideal.span (Set.range f) :=
        (Stacks.AlgebraicGeometry.RegularIdealSheaf.isGeneratedByOn_definingIdealOfHom_iff
          j U f).mp hgen
      have hxsupp : j z ∈ ((Scheme.Hom.ker j).support : Set Y') := by
        rw [Scheme.Hom.support_ker]
        exact subset_closure ⟨z, rfl⟩
      have hleprime : (Scheme.Hom.ker j).ideal U ≤
          (U.property.primeIdealOf ⟨j z, hzU⟩).asIdeal :=
        (Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf _ U hzU).mp hxsupp
      have hprimene : (U.property.primeIdealOf ⟨j z, hzU⟩).asIdeal ≠ ⊤ :=
        Ideal.IsPrime.ne_top inferInstance
      refine ⟨U, hzU, List.ofFn f, ?_, ?_⟩
      · refine ⟨hweak, ?_⟩
        intro htopEq
        have hsmul : Ideal.ofList (List.ofFn f) •
            (⊤ : Submodule Γ(Y', U.val) Γ(Y', U.val)) =
            Ideal.ofList (List.ofFn f) := by
          rw [Ideal.smul_eq_mul, Ideal.mul_top]
        have hidtop : (Scheme.Hom.ker j).ideal U = ⊤ := by
          rw [hkereq, ← Stacks.Ideal.ofList_ofFn, ← hsmul]
          exact htopEq.symm
        rw [hidtop] at hleprime
        exact hprimene (top_le_iff.mp hleprime)
      · rw [Stacks.Ideal.ofList_ofFn]
        exact hkereq.symm
  exact (equiv i).mpr
    (Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularImmersion_of_comp_of_smooth i p
      ((equiv (i ≫ p)).mp h))

/-- Product with a smooth factor preserves regularity: if `θ : D0 ⊗[R] B →ₐ[R] L`
is surjective and restricts on the right factor to the quotient map of an affine
presentation `V` of `E`, then `Spec θ` is a regular closed immersion. Indeed it
factors with the smooth projection to `Spec B` over the base change of `E.i`. -/
private theorem affineLCI_product_regular {S C : Scheme.{u}} {f : C ⟶ S}
    (E : LCICurveChart f)
    {R L D0 : Type u} [CommRing R] [CommRing L] [CommRing D0]
    [Algebra R L] [Algebra R D0] [Algebra.Smooth R D0]
    {base : Spec (CommRingCat.of R) ⟶ S}
    (V : AffineLCIChartPresentation E (B := L) base)
    (θ : (D0 ⊗[R] V.extension.Ring) →ₐ[R] L)
    (hθsurj : Function.Surjective θ)
    (hθright : ∀ b : V.extension.Ring,
      θ ((1 : D0) ⊗ₜ[R] b) = algebraMap V.extension.Ring L b) :
    HodgeAtoms.IsRegularClosedImmersion
      (Spec.map (CommRingCat.ofHom θ.toRingHom)) := by
  classical
  haveI : IsClosedImmersion E.i := E.regular.1
  haveI : IsImmersion E.i := inferInstance
  have hEi : E.i.IsRegularImmersion (E.d - 1) :=
    LCICurveChart_isRegularImmersion_i E
  haveI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L))) :=
    IsClosedImmersion.spec_of_surjective _ V.extension.algebraMap_surjective
  haveI : IsOpenImmersion V.ambient := V.ambientOpen
  have hq : (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L))).IsRegularImmersion
      (E.d - 1) :=
    regularClosedCodim_flatBaseChange V.cartesian.flip hEi
  have hqHodge : HodgeAtoms.IsRegularClosedImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L))) := by
    refine ⟨inferInstance, fun z => ?_⟩
    have hloc := Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion.mp hq
    rw [Scheme.IdealSheafData.isLocallyRegular_iff] at hloc
    have hxsupp : (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L))) z ∈
        ((Scheme.Hom.ker
          (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L)))).support :
          Set (Spec (CommRingCat.of V.extension.Ring))) := by
      rw [Scheme.Hom.support_ker]
      exact subset_closure ⟨z, rfl⟩
    obtain ⟨U, hzU, rs, _hlen, hrs, hideal⟩ := hloc _ hxsupp
    exact ⟨U, hzU, rs, hrs, hideal.symm⟩
  have hsmSpecD0 : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R D0))) := by
    have hring : RingHom.Smooth (algebraMap R D0) :=
      RingHom.smooth_algebraMap.mpr inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom (algebraMap R D0))).mpr hring
  haveI := hsmSpecD0
  have hpSmooth : Smooth (Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight (R := R) (A := D0)
        (B := V.extension.Ring)) :
        V.extension.Ring →+* (D0 ⊗[R] V.extension.Ring)))) := by
    rw [← pullbackSpecIso_inv_snd]
    infer_instance
  haveI := hpSmooth
  have hcomp : Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R) (A := D0)
            (B := V.extension.Ring))) =
      Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L)) := by
    have hringeq : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R) (A := D0)
            (B := V.extension.Ring)) ≫
          CommRingCat.ofHom θ.toRingHom =
        CommRingCat.ofHom (algebraMap V.extension.Ring L) := by
      ext b
      simp [Algebra.TensorProduct.includeRight_apply, hθright b]
    rw [← Spec.map_comp, hringeq]
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom θ.toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ hθsurj
  have hcompHodge : HodgeAtoms.IsRegularClosedImmersion
      (Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          ((Algebra.TensorProduct.includeRight (R := R) (A := D0)
            (B := V.extension.Ring)) :
            V.extension.Ring →+* (D0 ⊗[R] V.extension.Ring)))) := by
    rw [hcomp]
    exact hqHodge
  exact regularClosed_of_comp_of_smooth hcompHodge

/-- Two affine tests with compatible maps to the curve admit a simultaneous refinement
over the source ring of the second test. -/
@[blueprint "affine_lci_test_refinement"]
theorem affineLCITestRefinement
    {S C : Scheme.{u}} {f : C ⟶ S} {D E : LCICurveChart f}
    {R M L : Type u} [CommRing R] [CommRing M] [CommRing L]
    [Algebra R M] [Algebra R L] [Algebra M L] [IsScalarTower R M L] [Algebra.Etale M L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (T : AffineLCIChartPresentation D (B := M) base)
    (V : AffineLCIChartPresentation E (B := L) base)
    (h : Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source ≫ D.e =
      V.source ≫ E.e) :
    ∃ (F : LCICurveChart f) (W : AffineLCIChartPresentation F (B := L) base)
      (a : F.W ⟶ D.W) (b : F.W ⟶ E.W),
      a ≫ D.e = F.e ∧ b ≫ E.e = F.e ∧
      Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source = W.source ≫ a ∧
      V.source = W.source ≫ b ∧
      Nonempty (T.extension.Hom W.extension) ∧ Nonempty (V.extension.Hom W.extension) := by
  classical
  haveI : Algebra.Smooth R T.extension.Ring := T.smooth
  haveI : Algebra.Smooth R V.extension.Ring := V.smooth
  -- The two coefficient maps to `L`.
  let φA : T.extension.Ring →ₐ[R] L :=
    (IsScalarTower.toAlgHom R M L).comp (IsScalarTower.toAlgHom R T.extension.Ring M)
  let ψB : V.extension.Ring →ₐ[R] L := IsScalarTower.toAlgHom R V.extension.Ring L
  have hφA : ∀ a, φA a = algebraMap M L (algebraMap T.extension.Ring M a) := fun a => rfl
  have hψB : ∀ b, ψB b = algebraMap V.extension.Ring L b := fun b => rfl
  -- The tensor-product coefficient map.
  let θ : (T.extension.Ring ⊗[R] V.extension.Ring) →ₐ[R] L :=
    Algebra.TensorProduct.lift φA ψB (fun a b => mul_comm _ _)
  have hθtmul : ∀ a b, θ (a ⊗ₜ[R] b) = φA a * ψB b := by
    intro a b
    exact Algebra.TensorProduct.lift_tmul φA ψB _ a b
  have hθsurj : Function.Surjective θ := by
    intro l
    obtain ⟨b, hb⟩ := V.extension.algebraMap_surjective l
    refine ⟨1 ⊗ₜ[R] b, ?_⟩
    rw [hθtmul]
    simp [hψB, hb]
  have hArel : SmoothOfRelativeDimension D.d
      (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring))) := by
    haveI : IsOpenImmersion T.ambient := T.ambientOpen
    haveI : SmoothOfRelativeDimension D.d D.p := D.smooth
    have hsm_ep : SmoothOfRelativeDimension D.d (T.ambient ≫ D.p) := by
      simpa using (inferInstance : SmoothOfRelativeDimension (0 + D.d) (T.ambient ≫ D.p))
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring))) (𝟙 _)
        base (T.ambient ≫ D.p) := by
      refine IsOpenImmersion.isPullback _ (𝟙 _) base (T.ambient ≫ D.p)
        (by rw [Category.id_comp, T.overBase]) ?_
      rw [T.overBase, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange,
        Scheme.Hom.preimage_top]
      ext q
      simp [Scheme.Hom.opensRange]
    exact MorphismProperty.of_isPullback hpb.flip hsm_ep
  have hBrel : SmoothOfRelativeDimension E.d
      (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring))) := by
    haveI : IsOpenImmersion V.ambient := V.ambientOpen
    haveI : SmoothOfRelativeDimension E.d E.p := E.smooth
    have hsm_ep : SmoothOfRelativeDimension E.d (V.ambient ≫ E.p) := by
      simpa using (inferInstance : SmoothOfRelativeDimension (0 + E.d) (V.ambient ≫ E.p))
    have hpb : IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring))) (𝟙 _)
        base (V.ambient ≫ E.p) := by
      refine IsOpenImmersion.isPullback _ (𝟙 _) base (V.ambient ≫ E.p)
        (by rw [Category.id_comp, V.overBase]) ?_
      rw [V.overBase, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_opensRange,
        Scheme.Hom.preimage_top]
      ext q
      simp [Scheme.Hom.opensRange]
    exact MorphismProperty.of_isPullback hpb.flip hsm_ep
  have hAB : SmoothOfRelativeDimension (D.d + E.d)
      (Spec.map (CommRingCat.ofHom
        (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring)))) := by
    haveI := hArel
    haveI := hBrel
    have heq : ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
          (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)) =
      Spec.map (CommRingCat.ofHom
        (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring))) := by
      rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
      congr 2
      ext r
      simp [Algebra.TensorProduct.includeRight_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul']
    rw [← heq]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + D.d + E.d)
      (((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
          (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring))))
  have hop : ∀ X : Scheme.{u}, IsOpenImmersion (𝟙 X) := fun X => by infer_instance
  -- Regularity of `i = Spec θ`, reused in the `regular` field below.
  have hiθ : HodgeAtoms.IsRegularClosedImmersion
      (Spec.map (CommRingCat.ofHom θ.toRingHom)) := by
    refine affineLCI_product_regular E V θ hθsurj (fun b => ?_)
    rw [hθtmul]
    simp [hψB]
  haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom θ.toRingHom)) := hiθ.1
  haveI : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L))) :=
    IsClosedImmersion.spec_of_surjective _ V.extension.algebraMap_surjective
  -- The smooth projection `p` to `Spec V.extension.Ring` and `i ≫ p = j`.
  have hpdim : SmoothOfRelativeDimension D.d
      ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
          (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))) := by
    haveI := hArel
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + D.d)
      ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
          (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))))
  haveI := hpdim
  haveI : Smooth
      ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
          (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))) :=
    SmoothOfRelativeDimension.smooth D.d _
  have hcomp : Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
        ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
            (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))) =
      Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L)) := by
    have hring : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := R) (A := T.extension.Ring)
            (B := V.extension.Ring)) ≫
          CommRingCat.ofHom θ.toRingHom =
        CommRingCat.ofHom (algebraMap V.extension.Ring L) := by
      ext b
      simp [Algebra.TensorProduct.includeRight_apply, hθtmul, hψB]
    rw [pullbackSpecIso_inv_snd, ← Spec.map_comp, hring]
  -- `j` is regular of codimension `E.d - 1` by flat base change, hence of
  -- Stacks codimension `E.d - 1`.
  have hjreg : (Spec.map (CommRingCat.ofHom
        (algebraMap V.extension.Ring L))).IsRegularImmersion (E.d - 1) := by
    haveI : IsClosedImmersion E.i := E.regular.1
    haveI : IsImmersion E.i := inferInstance
    haveI : IsOpenImmersion V.ambient := V.ambientOpen
    exact regularClosedCodim_flatBaseChange V.cartesian.flip
      (LCICurveChart_isRegularImmersion_i E)
  have hjStacks : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularClosedImmersionOfCodim
      (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L))) (E.d - 1) := by
    rw [Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularClosedImmersionOfCodim_iff_kerGeneratedBy]
    intro x hx
    have hloc := Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion.mp hjreg
    rw [Scheme.IdealSheafData.isLocallyRegular_iff] at hloc
    have hxsupp : x ∈ ((Scheme.Hom.ker
        (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L)))).support :
        Set (Spec (CommRingCat.of V.extension.Ring))) := by
      rw [Scheme.Hom.support_ker]
      exact hx
    obtain ⟨U, hxU, rs, hlen, hreg, hideal⟩ := hloc x hxsupp
    refine ⟨U, hxU, rs.length, rs.get, ?_, ?_⟩
    · rw [← Scheme.Hom.ker_apply, hideal]
      conv_lhs => rw [← List.ofFn_get rs]
      rw [Stacks.Ideal.ofList_ofFn]
    · refine ⟨hlen, ?_⟩
      rw [List.ofFn_get]
      exact hreg.toIsWeaklyRegular
  have hrankj : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (Stacks.Chow.conormalModule
        (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L)))) (E.d - 1) :=
    Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularClosedImmersionOfCodim.isFiniteLocallyFreeOfRank_conormalModule
      _ hjStacks
  -- The two-immersion conormal sequence for `i ≫ p = j` is short exact:
  -- the first arrow is mono since `p` is smooth, the second is epi.
  have hSES : (ShortComplex.mk _ _
      (Stacks.ConormalSequenceTwoImmersions.conormalTransitivityMapModules_comp_eq_zero
        (Spec.map (CommRingCat.ofHom θ.toRingHom))
        (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L)))
        ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
            (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))) hcomp)).ShortExact := by
    haveI : Mono (Stacks.ConormalSequenceTwoImmersions.conormalTransitivityMapModules
        (Spec.map (CommRingCat.ofHom θ.toRingHom))
        (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L)))
        ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
            (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))) hcomp) :=
      Stacks.ConormalSequenceTwoImmersions.mono_conormalTransitivityMap _ _ _ hcomp
    have hepi := Stacks.ConormalSequenceTwoImmersions.epi_conormalDifferential
      (Spec.map (CommRingCat.ofHom θ.toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap V.extension.Ring L)))
      ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
          (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))) hcomp
    haveI : Epi (Stacks.ConormalSequenceTwoImmersions.conormalDifferentialModules
        (Spec.map (CommRingCat.ofHom θ.toRingHom))
        ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
          pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
            (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring))))) :=
      epi_comp' (inferInstance : Epi
        (Stacks.ConormalSequenceUnramifiedPair.conormalSheafComparisonIso
          (Spec.map (CommRingCat.ofHom θ.toRingHom))).inv) hepi
    exact ⟨Stacks.ConormalSequenceTwoImmersions.conormalShortComplexModules_exact
      _ _ _ hcomp⟩
  have hrankΩ : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom θ.toRingHom))).obj
        (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials
          ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
            pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
              (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring)))))) D.d := by
    haveI := Stacks.AlgebraicGeometry.isFiniteLocallyFreeOfRank_relativeDifferentials D.d
      ((pullbackSpecIso R T.extension.Ring V.extension.Ring).inv ≫
        pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap R T.extension.Ring)))
          (Spec.map (CommRingCat.ofHom (algebraMap R V.extension.Ring))))
    exact Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback _ _ D.d
  have hranki : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (Stacks.Conormal.conormalSheaf (Spec.map (CommRingCat.ofHom θ.toRingHom)))
      ((E.d - 1) + D.d) :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact _ hSES
      (E.d - 1) D.d hrankj hrankΩ
  refine ⟨{
    W := Spec (CommRingCat.of L)
    e := V.source ≫ E.e
    etale := by
      haveI := V.sourceOpen
      haveI := E.etale
      infer_instance
    P := Spec (CommRingCat.of (T.extension.Ring ⊗[R] V.extension.Ring))
    p := Spec.map (CommRingCat.ofHom
      (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring))) ≫ base
    d := D.d + E.d
    positive := by have hD := D.positive; omega
    smooth := by
      haveI := hAB
      simpa using (inferInstance : SmoothOfRelativeDimension (D.d + E.d + 0)
        (Spec.map (CommRingCat.ofHom
          (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring))) ≫ base))
    i := Spec.map (CommRingCat.ofHom θ.toRingHom)
    regular := hiθ
    comm := by
      have hθR : CommRingCat.ofHom (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring)) ≫
          CommRingCat.ofHom θ.toRingHom = CommRingCat.ofHom (algebraMap R L) := by
        ext r
        simp [θ.commutes]
      have hBR : CommRingCat.ofHom (algebraMap R V.extension.Ring) ≫
          CommRingCat.ofHom (algebraMap V.extension.Ring L) =
          CommRingCat.ofHom (algebraMap R L) := by
        ext r
        simp [IsScalarTower.algebraMap_apply R V.extension.Ring L r]
      calc Spec.map (CommRingCat.ofHom θ.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom
              (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring))) ≫ base)
          = Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ base := by
            rw [← Category.assoc, ← Spec.map_comp, hθR]
        _ = (V.source ≫ E.e) ≫ f := by
            rw [Category.assoc, ← E.comm, ← Category.assoc, V.cartesian.w,
              Category.assoc, V.overBase, ← Category.assoc, ← Spec.map_comp, hBR]
    conormalRank := by
      intro z
      obtain ⟨U, hzU, rs, hrs, hker⟩ := hiθ.2 z
      haveI := hranki
      have hfib_rank : Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank
          (Stacks.Conormal.conormalSheaf (Spec.map (CommRingCat.ofHom θ.toRingHom))) z =
          (E.d - 1) + D.d :=
        Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank_eq_of_isFiniteLocallyFreeOfRank _ _ z
      have hker' : RingHom.ker
            ((Spec.map (CommRingCat.ofHom θ.toRingHom)).app U.val).hom =
          Ideal.span (Set.range rs.get) := by
        rw [← Scheme.Hom.ker_apply, ← hker, ← Stacks.Ideal.ofList_ofFn, List.ofFn_get]
      have hfib_rs : Stacks.AlgebraicGeometry.Scheme.Modules.fiberRank
          (Stacks.Conormal.conormalSheaf (Spec.map (CommRingCat.ofHom θ.toRingHom))) z =
          rs.length :=
        Stacks.Conormal.fiberRank_conormalSheaf_eq_of_isQuasiRegular
          (Spec.map (CommRingCat.ofHom θ.toRingHom)) U.property
          (by rw [Stacks.Conormal.coborderRange_eq_top]; exact le_top) rs.get
          (by
            rw [List.ofFn_get]
            exact Stacks.AlgebraicGeometry.isQuasiRegular_of_isWeaklyRegular _
              hrs.toIsWeaklyRegular)
          hker' hzU
      have hlen : rs.length = D.d + E.d - 1 := by
        have hE := E.positive
        have h := hfib_rank.symm.trans hfib_rs
        omega
      refine ⟨(Spec.map (CommRingCat.ofHom θ.toRingHom)) ⁻¹ᵁ U.val, hzU, ?_⟩
      obtain ⟨e⟩ := conormal_free_over_regular_sequence_open
        (Spec.map (CommRingCat.ofHom θ.toRingHom)) U rs hrs.toIsWeaklyRegular hker
      rw [← hlen]
      exact ⟨e⟩
  }, {
    extension := Algebra.Extension.ofSurjective θ hθsurj
    smooth := by
      haveI := hAB
      haveI : Smooth (Spec.map (CommRingCat.ofHom
          (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring)))) :=
        SmoothOfRelativeDimension.smooth (D.d + E.d) _
      have hsm2 : RingHom.Smooth
          (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring)) :=
        (HasRingHomProperty.Spec_iff (P := @Smooth)
          (φ := CommRingCat.ofHom
            (algebraMap R (T.extension.Ring ⊗[R] V.extension.Ring)))).mp inferInstance
      exact RingHom.smooth_algebraMap.mp hsm2
    ambient := 𝟙 (Spec (CommRingCat.of (T.extension.Ring ⊗[R] V.extension.Ring)))
    ambientOpen := hop _
    source := 𝟙 _
    sourceOpen := hop _
    overBase := Category.id_comp _
    cartesian := by
      haveI : Algebra (T.extension.Ring ⊗[R] V.extension.Ring) L := θ.toAlgebra
      exact IsPullback.id_horiz _
  }, Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source, V.source,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `a ≫ D.e = F.e`
    show (Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source) ≫ D.e =
      V.source ≫ E.e
    rw [Category.assoc]
    exact h
  · -- `b ≫ E.e = F.e`
    rfl
  · -- `Spec.map (algebraMap M L) ≫ T.source = W.source ≫ a`
    rw [Category.id_comp]
  · -- `V.source = W.source ≫ b`
    rw [Category.id_comp]
  · -- Extension hom from `T`.
    refine ⟨Algebra.Extension.Hom.ofAlgHom Algebra.TensorProduct.includeLeft ?_⟩
    ext a
    show θ (a ⊗ₜ[R] (1 : V.extension.Ring)) =
      algebraMap M L (algebraMap T.extension.Ring M a)
    rw [hθtmul]
    simp [hφA]
  · -- Extension hom from `V`.
    refine ⟨Algebra.Extension.Hom.ofAlgHom Algebra.TensorProduct.includeRight ?_⟩
    ext b
    show θ ((1 : T.extension.Ring) ⊗ₜ[R] b) = algebraMap V.extension.Ring L b
    rw [hθtmul]
    simp [hψB]

end HodgeAtoms

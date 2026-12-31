module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
import TauCeti.AlgebraicGeometry.Scheme.Regular
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.UFD
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization
import Other.AlgebraicGeometry.Smooth.RegularLocal
import Other.RingTheory.RegularLocalQuotientKernel
import Other.AlgebraicGeometry.ComplexPoint.DenseNonvanishing
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
import Mathlib.RingTheory.Nakayama
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.AlgebraicGeometry.Scheme.Normal

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace

attribute [local instance] AlgebraicGeometry.overSpecAlgebra

namespace HodgeAtoms

/-- For a simple prime section `t` vanishing to order one along `E₀`, the pullback to `U` of
the trivialization coordinate of `t` on any open trivialization containing `b = j(q(z))` has
stalk germ at `q(z)` outside the square of the maximal ideal of `O_{U, q(z)}`. -/
@[blueprint "prime_section_germ_not_mem_maximalIdeal_sq"]
theorem prime_section_germ_not_mem_maximalIdeal_sq
    (k : ℕ) (X : Over (Spec ↧ℂ))
    [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension (k + 1) X.hom]
    [IsProjective X.hom] [ConnectedSpace X.left]
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (t : Γ(M.obj, ⊤)) (ht : t ≠ 0)
    (E₀ : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left)
    (hself : TauCeti.AlgebraicGeometry.WeilDivisor.coeff
      (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E₀ = 1)
    (hother : ∀ E' : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left, E' ≠ E₀ →
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) M.obj t ht) E' = 0)
    (V : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral V.left] (i : V ⟶ X) [IsClosedImmersion i.left]
    (hsupport : Set.range i.left = closure ({(E₀ : X.left)} : Set X.left))
    (U Z : Over (Spec ↧ℂ)) (j : U ⟶ X) [IsOpenImmersion j.left]
    (q : Z ⟶ U) [IsClosedImmersion q.left]
    [SmoothOfRelativeDimension (k + 1) U.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint Z)
    (hpreimage : ∀ x : ComplexPoint U,
      Point.map j x ∈ Set.range (Point.map i) ↔ x ∈ Set.range (Point.map q))
    (W : X.left.Opens)
    (iso : SheafOfModules.free (R := X.left.ringCatSheaf.over W) PUnit ≅ M.obj.over W)
    (hbW : (Point.map j (Point.map q z)).underlying ∈ W) :
    let cW := Scheme.Modules.trivializationCoordinate M.obj iso (𝟙 W)
      (M.obj.presheaf.map (homOfLE le_top).op t)
    U.left.presheaf.germ (j.left ⁻¹ᵁ W) (Point.map q z).underlying
        ((Point.mem_overOpen_map_iff j (Point.map q z) W).mp hbW)
        (j.left.app W cW) ∉
      (IsLocalRing.maximalIdeal (U.left.presheaf.stalk (Point.map q z).underlying)) ^ 2 := by
  classical
  intro cW
  let : AlgebraicGeometry.IsNoetherian X.left := AlgebraicGeometry.isNoetherian_of_isProjective X
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := X.hom)
  let : ∀ y : X.left, IsRegularLocalRing (X.left.presheaf.stalk y) :=
    fun y => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom y
  let qz : ComplexPoint U := Point.map q z
  let b : ComplexPoint X := Point.map j qz
  let hqzW : qz ∈ Point.overOpen (j.left ⁻¹ᵁ W) := (Point.mem_overOpen_map_iff j qz W).mp hbW
  let cU : Γ(U.left, j.left ⁻¹ᵁ W) := j.left.app W cW
  let R := U.left.presheaf.stalk qz.underlying
  let : IsRegularLocalRing R :=
    SmoothOfRelativeDimension.isRegularLocalRing_stalk_complex (d := k + 1) (f := U.hom) qz.underlying
  let : IsDomain R := TauCeti.IsRegularLocalRing.isDomain
  let : UniqueFactorizationMonoid R := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
  let : IsNoetherianRing R := inferInstance
  let cU_germ : R := U.left.presheaf.germ (j.left ⁻¹ᵁ W) qz.underlying hqzW cU
  have hvanish_of_mem_i : ∀ y : ComplexPoint X,
      y ∈ Point.overOpen W → y ∈ Set.range (Point.map i) → Point.evaluate W cW y = 0 := by
    intro y hyW hyi
    have hy_cl : y.underlying ∈ closure ({(E₀ : X.left)} : Set X.left) := by
      rw [← hsupport]
      rw [ComplexPoint.range_map_of_closedImmersion i] at hyi
      exact hyi
    have hspec : (E₀ : X.left) ⤳ y.underlying := specializes_iff_mem_closure.mpr hy_cl
    have hE₀W : (E₀ : X.left) ∈ W := hspec.mem_open W.isOpen hyW
    have : Nonempty W := ⟨⟨y.underlying, hyW⟩⟩
    have hord1 : X.left.ord (X.left.germToFunctionField W cW) E₀ = 1 := by
      have hcf := (OfflineLineSectionDivisor.lineBundleSectionDivisor_coeff (k := k)
        M.obj t ht W iso W iso E₀ hE₀W hE₀W).1
      rw [← hcf, hself]
    have hgerm_not_unit : ¬ IsUnit (X.left.presheaf.germ W y.underlying hyW cW) := by
      intro hu
      have hgerm_ne : X.left.presheaf.germ W y.underlying hyW cW ≠ 0 := hu.ne_zero
      have hord0 : X.left.ord (X.left.germToFunctionField W cW) E₀ = 0 := by
        rw [← X.left.algebraMap_germ_eq_germToFunctionField hyW cW,
          TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff
            E₀.property hspec hgerm_ne]
        intro hmem
        rw [Ideal.mem_comap] at hmem
        have hspec_u : IsUnit ((X.left.presheaf.stalkSpecializes hspec).hom
            (X.left.presheaf.germ W y.underlying hyW cW)) :=
          hu.map (X.left.presheaf.stalkSpecializes hspec).hom
        exact (IsLocalRing.mem_maximalIdeal _).mp hmem hspec_u
      omega
    by_contra hne
    have hmemBasic : y ∈ Point.overOpen (X.left.basicOpen cW) :=
      (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := X) (U := W) cW y hyW).mpr hne
    exact hgerm_not_unit ((X.left.mem_basicOpen' cW ⟨y.underlying, hyW⟩).mp hmemBasic)
  -- Helper: Krull dimension of the stalk at a complex point of a smooth `d`-dimensional scheme is `d`.
  have hstalk_dim : ∀ (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
      (y : ComplexPoint Y), ringKrullDim (Y.left.presheaf.stalk y.underlying) = (d : ℕ) := by
    intro Y d _ y
    obtain ⟨VY, hVYaff, hyVY, hsmooth⟩ :=
      SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension (d := d)
        Y.hom y.underlying
    let PY : Ideal Γ(Y.left, VY) := (hVYaff.primeIdealOf ⟨y.underlying, hyVY⟩).asIdeal
    have hPY_ker : PY = RingHom.ker (Point.evaluationHom VY ⟨y, hyVY⟩).hom := by
      ext r
      rw [RingHom.mem_ker, Point.evaluationHom_apply]
      constructor
      · intro hr
        by_contra hne
        have hmem : y.underlying ∈ Y.left.basicOpen r :=
          (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := Y) (U := VY) r y hyVY).mpr hne
        exact (hVYaff.mem_basicOpen_iff_notMem_primeIdealOf ⟨y.underlying, hyVY⟩ r).mp hmem hr
      · intro hr0
        by_contra hnot
        have hmem : y.underlying ∈ Y.left.basicOpen r :=
          (hVYaff.mem_basicOpen_iff_notMem_primeIdealOf ⟨y.underlying, hyVY⟩ r).mpr hnot
        exact (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := Y) (U := VY) r y hyVY).mp hmem hr0
    have : PY.IsMaximal := by
      have hsurj : Function.Surjective (Point.evaluationHom VY ⟨y, hyVY⟩).hom := by
        intro w
        let fY : Y ⟶ Over.mk (𝟙 (Spec ↧ℂ)) := Over.homMk Y.hom (Category.comp_id _)
        have hle : VY ≤ Y.hom ⁻¹ᵁ (⊤ : (Spec ↧ℂ).Opens) := fun _ _ => trivial
        refine ⟨(Y.hom.appLE ⊤ VY hle) ((Scheme.ΓSpecIso ↧ℂ).inv w), ?_⟩
        rw [Point.evaluationHom_apply]
        have hmap := Point.evaluate_map fY ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv w) y
        have hres := Point.evaluate_res (X := Y) (U := Y.hom ⁻¹ᵁ ⊤) (V := VY) hle
          (Y.hom.app ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv w)) y hyVY
        have hpt : Point.map fY y = 𝟙 (Over.mk (𝟙 (Spec ↧ℂ))) := Over.OverMorphism.ext (Over.w y)
        change Point.evaluate VY _ y = w
        have hcomp : Y.hom.appLE ⊤ VY hle ((Scheme.ΓSpecIso ↧ℂ).inv w) =
            Y.left.presheaf.map (homOfLE hle).op (Y.hom.app ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv w)) := rfl
        rw [hcomp, ← hres]
        change Point.evaluate (fY.left ⁻¹ᵁ ⊤) (fY.left.app ⊤ ((Scheme.ΓSpecIso ↧ℂ).inv w)) y = w
        rw [← hmap, hpt]
        rw [ComplexPoint.evaluate_top_eq_appTop]
        simp
      rw [hPY_ker]
      exact RingHom.ker_isMaximal_of_surjective _ hsurj
    have hht : PY.height = d :=
      (algebraMap_isStandardSmoothOfRelativeDimension (d := d) Y hsmooth).height_eq_of_isMaximal PY
    rw [ringKrullDim_stalk_eq_coheight]
    let yV : VY.toScheme := ⟨y.underlying, hyVY⟩
    have hcoh : Order.coheight y.underlying = Order.coheight yV :=
      coheight_eq_of_isOpenImmersion VY.ι (x := yV)
    have hcoh_eq : Order.coheight y.underlying = d :=
      hcoh.trans ((hVYaff.primeIdealOf_height_eq_coheight yV).symm.trans hht)
    rw [hcoh_eq]
    simp
  -- 1. In `O_{X, b}`, the prime `PE₀` of `E₀` is height 1, hence principal `Ideal.span {πX}`.
  have hb_mem_i : b ∈ Set.range (Point.map i) := (hpreimage qz).mpr ⟨z, rfl⟩
  have hb_cl : b.underlying ∈ closure ({(E₀ : X.left)} : Set X.left) := by
    rw [← hsupport]
    rw [ComplexPoint.range_map_of_closedImmersion i] at hb_mem_i
    exact hb_mem_i
  have hE₀_spec_b : (E₀ : X.left) ⤳ b.underlying := specializes_iff_mem_closure.mpr hb_cl
  let RX := X.left.presheaf.stalk b.underlying
  let : IsRegularLocalRing RX := inferInstance
  let : IsDomain RX := TauCeti.IsRegularLocalRing.isDomain
  let : UniqueFactorizationMonoid RX := TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
  let : IsIntegrallyClosed RX := inferInstance
  let PE₀ : Ideal RX := (IsLocalRing.maximalIdeal (X.left.presheaf.stalk (E₀ : X.left))).comap
    (X.left.presheaf.stalkSpecializes hE₀_spec_b).hom
  have : PE₀.IsPrime := Ideal.IsPrime.comap _
  have hPE₀_ht : PE₀.height = 1 := by
    let qE : Spec RX := ⟨PE₀, inferInstance⟩
    let cE : Spec (X.left.presheaf.stalk (E₀ : X.left)) := IsLocalRing.closedPoint _
    have hfrom : X.left.fromSpecStalk b.underlying qE = (E₀ : X.left) := by
      have hq : Spec.map (X.left.presheaf.stalkSpecializes hE₀_spec_b) cE = qE := rfl
      rw [← hq, ← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        Scheme.fromSpecStalk_closedPoint]
    have hdim := X.left.height_eq_ringKrullDim_fromSpecStalk b.underlying qE
    rw [hfrom, ringKrullDim_stalk_eq_coheight, E₀.property] at hdim
    exact_mod_cast hdim
  have : PE₀.IsPrincipal := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hPE₀_ht
  let πX : RX := Submodule.IsPrincipal.generator PE₀
  have hPE₀_span : PE₀ = Ideal.span {πX} := (Submodule.IsPrincipal.span_singleton_generator PE₀).symm
  have hπX_ne : πX ≠ 0 := by
    intro h0
    have hbot : PE₀ = ⊥ := by rw [hPE₀_span, h0, Ideal.span_singleton_eq_bot]
    exact (Ideal.ne_bot_of_height_eq_one hPE₀_ht) hbot
  -- 2. Compare `cX := germ(cW)` and `πX` in `RX` using Algebraic Hartogs.
  let cX : RX := X.left.presheaf.germ W b.underlying hbW cW
  have hord_cX : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left,
      (y : X.left) ⤳ b.underlying →
      X.left.ord (algebraMap RX X.left.functionField cX) y = if y = E₀ then 1 else 0 := by
    intro y hy
    have hyW : (y : X.left) ∈ W := hy.mem_open W.isOpen hbW
    have : Nonempty W := ⟨⟨b.underlying, hbW⟩⟩
    have hcf := (OfflineLineSectionDivisor.lineBundleSectionDivisor_coeff (k := k)
      M.obj t ht W iso W iso y hyW hyW).1
    rw [X.left.algebraMap_germ_eq_germToFunctionField hbW cW, ← hcf]
    split_ifs with h
    · subst h; exact hself
    · exact hother y h
  have hord_πX : ∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left,
      (y : X.left) ⤳ b.underlying →
      X.left.ord (algebraMap RX X.left.functionField πX) y = if y = E₀ then 1 else 0 := by
    intro y hy
    split_ifs with h
    · subst h
      exact TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_one y.property hE₀_spec_b hPE₀_span
    · rw [TauCeti.AlgebraicGeometry.Scheme.ord_algebraMap_stalk_eq_zero_iff y.property hy hπX_ne]
      intro hmem
      have hle : PE₀ ≤ (IsLocalRing.maximalIdeal (X.left.presheaf.stalk (y : X.left))).comap
          (X.left.presheaf.stalkSpecializes hy).hom := by
        rw [hPE₀_span, Ideal.span_singleton_le_iff_mem]
        exact hmem
      have hspec_X : (E₀ : X.left) ⤳ (y : X.left) :=
        TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
          hE₀_spec_b hy hle
      exact h (TauCeti.AlgebraicGeometry.CodimensionOnePoint.eq_of_specializes hspec_X).symm
  have hcX_ne : cX ≠ 0 := by
    intro h0
    have hord1 := hord_cX E₀ hE₀_spec_b
    rw [h0, map_zero, AlgebraicGeometry.Scheme.ord_zero] at hord1
    simp at hord1
  have hπX_K_ne : algebraMap RX X.left.functionField πX ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective RX X.left.functionField)).mpr hπX_ne
  have hcX_K_ne : algebraMap RX X.left.functionField cX ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective RX X.left.functionField)).mpr hcX_ne
  have hdiv1 : ∃ u : RX, algebraMap RX X.left.functionField u =
      algebraMap RX X.left.functionField cX / algebraMap RX X.left.functionField πX := by
    apply TauCeti.AlgebraicGeometry.Scheme.exists_algebraMap_stalk_eq_of_forall_ord_nonneg
    intro y hy
    rw [div_eq_mul_inv, AlgebraicGeometry.Scheme.ord_mul hcX_K_ne (inv_ne_zero hπX_K_ne),
      AlgebraicGeometry.Scheme.ord_inv, hord_cX y hy, hord_πX y hy]
    split_ifs <;> omega
  have hdiv2 : ∃ v : RX, algebraMap RX X.left.functionField v =
      algebraMap RX X.left.functionField πX / algebraMap RX X.left.functionField cX := by
    apply TauCeti.AlgebraicGeometry.Scheme.exists_algebraMap_stalk_eq_of_forall_ord_nonneg
    intro y hy
    rw [div_eq_mul_inv, AlgebraicGeometry.Scheme.ord_mul hπX_K_ne (inv_ne_zero hcX_K_ne),
      AlgebraicGeometry.Scheme.ord_inv, hord_cX y hy, hord_πX y hy]
    split_ifs <;> omega
  obtain ⟨uX, huX⟩ := hdiv1
  obtain ⟨vX, hvX⟩ := hdiv2
  have hcX_eq_uπ : cX = uX * πX := by
    apply IsFractionRing.injective RX X.left.functionField
    rw [map_mul, huX, div_mul_cancel₀ _ hπX_K_ne]
  have huX_unit : IsUnit uX := by
    refine IsUnit.of_mul_eq_one vX ?_
    apply IsFractionRing.injective RX X.left.functionField
    rw [map_mul, map_one, huX, hvX]
    field_simp [hcX_K_ne, hπX_K_ne]
  have hspan_cX : Ideal.span {cX} = PE₀ := by
    rw [hPE₀_span, hcX_eq_uπ, Ideal.span_singleton_mul_left_unit huX_unit]
  -- 3. Transport `Ideal.span {cX} = PE₀` along `j.left.stalkMap qz.underlying : RX ≃+* R`.
  have hj_eq_b : j.left qz.underlying = b.underlying := (Point.underlying_map j qz).symm
  let jStalkIso : RX ≃+* R :=
    ((X.left.presheaf.stalkCongr (Inseparable.of_eq hj_eq_b.symm)) ≪≫
      asIso (j.left.stalkMap qz.underlying)).commRingCatIsoToRingEquiv
  have hjStalk_cX : jStalkIso cX = cU_germ := by
    change (j.left.stalkMap qz.underlying).hom
      ((X.left.presheaf.stalkCongr (Inseparable.of_eq hj_eq_b.symm)).hom
        (X.left.presheaf.germ W b.underlying hbW cW)) =
      U.left.presheaf.germ (j.left ⁻¹ᵁ W) qz.underlying hqzW (j.left.app W cW)
    have hcongr : (X.left.presheaf.stalkCongr (Inseparable.of_eq hj_eq_b.symm)).hom
        (X.left.presheaf.germ W b.underlying hbW cW) =
        X.left.presheaf.germ W (j.left qz.underlying) (hj_eq_b.symm ▸ hbW) cW :=
      X.left.presheaf.germ_stalkSpecializes_apply hbW (Inseparable.of_eq hj_eq_b.symm).specializes' cW
    rw [hcongr]
    exact Scheme.Hom.germ_stalkMap_apply j.left W qz.underlying hqzW cW
  let PU : Ideal R := PE₀.map jStalkIso.toRingHom
  have : PU.IsPrime := Ideal.map_isPrime_of_equiv jStalkIso
  have hPU_ht : PU.height = 1 := by
    have hcomap : PU = PE₀.comap jStalkIso.symm.toRingHom := by
      ext r
      dsimp only [PU]
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective jStalkIso.toRingHom jStalkIso.surjective]
      exact ⟨fun ⟨x, hx, hxr⟩ => by rw [← hxr]; simpa using hx,
        fun hr => ⟨jStalkIso.symm r, hr, jStalkIso.apply_symm_apply r⟩⟩
    rw [hcomap]
    exact (RingEquiv.height_comap jStalkIso.symm PE₀).trans hPE₀_ht
  have hspan_cU : Ideal.span {cU_germ} = PU := by
    rw [← hjStalk_cX]
    show Ideal.span {jStalkIso.toRingHom cX} = Ideal.map jStalkIso.toRingHom PE₀
    rw [← hspan_cX, Ideal.map_span, Set.image_singleton]
  -- 4. Show `cU_germ ∈ IZ := ker (q.left.stalkMap z.underlying).hom`.
  let SZ := Z.left.presheaf.stalk z.underlying
  let : IsRegularLocalRing SZ :=
    SmoothOfRelativeDimension.isRegularLocalRing_stalk_complex (d := k) (f := Z.hom) z.underlying
  let : IsDomain SZ := TauCeti.IsRegularLocalRing.isDomain
  have hqz_eq : qz.underlying = q.left z.underlying := Point.underlying_map q z
  let φq' : R →+* SZ :=
    (q.left.stalkMap z.underlying).hom.comp
      (U.left.presheaf.stalkCongr (Inseparable.of_eq hqz_eq)).hom.hom
  have hφq'_surj : Function.Surjective φq' :=
    (SurjectiveOnStalks.stalkMap_surjective q.left z.underlying).comp
      (U.left.presheaf.stalkCongr (Inseparable.of_eq hqz_eq)).commRingCatIsoToRingEquiv.surjective
  let IZ : Ideal R := RingHom.ker φq'
  have hquot_equiv : R ⧸ IZ ≃+* SZ := RingHom.quotientKerEquivOfSurjective hφq'_surj
  have : IZ.IsPrime := by
    have : IsDomain (R ⧸ IZ) := hquot_equiv.injective.isDomain hquot_equiv.toRingHom
    exact (Ideal.Quotient.isDomain_iff_prime IZ).mp inferInstance
  have hcU_mem_IZ : cU_germ ∈ IZ := by
    rw [RingHom.mem_ker]
    let VZ : Z.left.Opens := q.left ⁻¹ᵁ (j.left ⁻¹ᵁ W)
    have hzVZ : z.underlying ∈ VZ := hqzW
    let cZ : Γ(Z.left, VZ) := q.left.app (j.left ⁻¹ᵁ W) cU
    have hφ_cU : φq' cU_germ = Z.left.presheaf.germ VZ z.underlying hzVZ cZ := by
      dsimp only [φq', cU_germ, cZ]
      rw [RingHom.comp_apply]
      have hcongr : (U.left.presheaf.stalkCongr (Inseparable.of_eq hqz_eq)).hom.hom
          (U.left.presheaf.germ (j.left ⁻¹ᵁ W) qz.underlying hqzW cU) =
          U.left.presheaf.germ (j.left ⁻¹ᵁ W) (q.left z.underlying) hzVZ cU :=
        U.left.presheaf.germ_stalkSpecializes_apply hqzW (Inseparable.of_eq hqz_eq).specializes' cU
      rw [hcongr]
      exact Scheme.Hom.germ_stalkMap_apply q.left (j.left ⁻¹ᵁ W) z.underlying hzVZ cU
    rw [hφ_cU]
    obtain ⟨_, ⟨WZ, hWZaff_mem, rfl⟩, hzWZ, hWZle⟩ :=
      Z.left.isBasis_affineOpens.exists_subset_of_mem_open hzVZ VZ.isOpen
    have hWZaff : IsAffineOpen WZ := hWZaff_mem
    have hWZle' : WZ ≤ VZ := hWZle
    let TZ := Γ(Z.left, WZ)
    have : IsNoetherianRing TZ := by
      have : Smooth Z.hom := SmoothOfRelativeDimension.smooth (n := k) (f := Z.hom)
      have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
      exact AlgebraicGeometry.IsLocallyNoetherian.component_noetherian ⟨WZ, hWZaff⟩
    let pz : Ideal TZ := (hWZaff.primeIdealOf ⟨z.underlying, hzWZ⟩).asIdeal
    let : Algebra TZ SZ := TopCat.Presheaf.algebra_section_stalk Z.left.presheaf ⟨z.underlying, hzWZ⟩
    have : IsLocalization.AtPrime SZ pz := hWZaff.isLocalization_stalk ⟨z.underlying, hzWZ⟩
    let K_ker : Ideal TZ := RingHom.ker (algebraMap TZ SZ)
    obtain ⟨S_fin, hS_fin⟩ := IsNoetherian.noetherian K_ker
    have hkill : ∀ r ∈ S_fin, ∃ s : TZ, s ∉ pz ∧ s * r = 0 := by
      intro r hr
      have hrK : r ∈ K_ker := by rw [← hS_fin]; exact Ideal.subset_span hr
      rw [RingHom.mem_ker] at hrK
      obtain ⟨⟨s, hs⟩, hsr⟩ := (IsLocalization.map_eq_zero_iff pz.primeCompl SZ r).mp hrK
      exact ⟨s, hs, hsr⟩
    choose s_fn hs_not hs_mul using hkill
    let f_kill : TZ := ∏ r ∈ S_fin.attach, s_fn r.1 r.2
    have hf_not : f_kill ∉ pz := pz.primeCompl.prod_mem fun r _ => hs_not r.1 r.2
    have hf_kills : ∀ r ∈ K_ker, f_kill * r = 0 := by
      intro r hr
      rw [← hS_fin] at hr
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy => by rw [mul_add, hx, hy, add_zero])
        (fun a x _ hx => by rw [smul_eq_mul, mul_left_comm, hx, mul_zero]) hr
      intro x hx
      have hdvd : s_fn x hx ∣ f_kill :=
        Finset.dvd_prod_of_mem (fun r : {y // y ∈ S_fin} => s_fn r.1 r.2)
          (Finset.mem_attach S_fin ⟨x, hx⟩)
      obtain ⟨q_d, hqd⟩ := hdvd
      rw [hqd, mul_comm (s_fn x hx) q_d, mul_assoc, hs_mul x hx, mul_zero]
    let WZ_dom : Z.left.Opens := Z.left.basicOpen f_kill
    have hWZ_dom_le : WZ_dom ≤ WZ := Z.left.basicOpen_le f_kill
    have hWZ_dom_VZ : WZ_dom ≤ VZ := hWZ_dom_le.trans hWZle'
    have hz_dom : z.underlying ∈ WZ_dom :=
      (hWZaff.mem_basicOpen_iff_notMem_primeIdealOf ⟨z.underlying, hzWZ⟩ f_kill).mpr hf_not
    have hWZ_dom_aff : IsAffineOpen WZ_dom := hWZaff.basicOpen f_kill
    have : IsDomain Γ(Z.left, WZ_dom) := by
      have : IsLocalization.Away f_kill Γ(Z.left, WZ_dom) := hWZaff.isLocalization_basicOpen f_kill
      have hf_unit : IsUnit (algebraMap TZ SZ f_kill) :=
        IsLocalization.map_units SZ (⟨f_kill, hf_not⟩ : pz.primeCompl)
      let φloc : Γ(Z.left, WZ_dom) →+* SZ :=
        IsLocalization.lift (S := Γ(Z.left, WZ_dom)) (M := Submonoid.powers f_kill)
          (g := algebraMap TZ SZ) (fun ⟨x, hx⟩ => by
            obtain ⟨n, rfl⟩ := hx
            rw [map_pow]
            exact hf_unit.pow n)
      have hinj : Function.Injective φloc := by
        rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨⟨a, ⟨s_pow, hs_pow⟩⟩, hxs⟩ := IsLocalization.surj (Submonoid.powers f_kill) x
        obtain ⟨n, rfl⟩ := hs_pow
        have ha0 : algebraMap TZ SZ a = 0 := by
          have hmul : φloc x * algebraMap TZ SZ (f_kill ^ n) = 0 := by
            rw [hx, zero_mul]
          have hspec : φloc (x * algebraMap TZ Γ(Z.left, WZ_dom) (f_kill ^ n)) =
              algebraMap TZ SZ a := by
            rw [hxs]
            exact IsLocalization.lift_eq _ a
          rw [map_mul, IsLocalization.lift_eq] at hspec
          rw [← hspec]
          exact hmul
        have hfa : f_kill * a = 0 := hf_kills a ha0
        have h1 : algebraMap TZ Γ(Z.left, WZ_dom) f_kill * x = 0 := by
          have hu_pow : IsUnit (algebraMap TZ Γ(Z.left, WZ_dom) (f_kill ^ n)) := by
            rw [map_pow]
            exact (IsLocalization.Away.algebraMap_isUnit f_kill).pow n
          apply hu_pow.mul_right_cancel
          rw [zero_mul, mul_assoc, hxs, ← map_mul, hfa, map_zero]
        have hu : IsUnit (algebraMap TZ Γ(Z.left, WZ_dom) f_kill) :=
          IsLocalization.Away.algebraMap_isUnit f_kill
        exact hu.mul_left_cancel (by rw [h1, mul_zero])
      exact hinj.isDomain φloc
    let Z_dom := ComplexPoint.openScheme Z WZ_dom
    have : Nonempty Z_dom.left := ⟨⟨z.underlying, hz_dom⟩⟩
    have : IsAffine Z_dom.left := hWZ_dom_aff
    have : IsDomain Γ(Z_dom.left, ⊤) :=
      WZ_dom.topIso.commRingCatIsoToRingEquiv.injective.isDomain _
    have : AlgebraicGeometry.IsIntegral Z_dom.left := isIntegral_of_isAffine_of_isDomain Z_dom.left
    have : Smooth Z_dom.hom := by
      have : Smooth Z.hom := SmoothOfRelativeDimension.smooth (n := k) (f := Z.hom)
      exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    let cZ_res : Γ(Z.left, WZ_dom) := Z.left.presheaf.map (homOfLE hWZ_dom_VZ).op cZ
    let cZ_dom : Γ(Z_dom.left, ⊤) := WZ_dom.topIso.inv cZ_res
    have hcZ_dom_zero : cZ_dom = 0 := by
      by_contra hne
      have hdense := ComplexPoint.dense_evaluate_ne_zero Z_dom cZ_dom hne
      obtain ⟨w, hw⟩ := hdense.inter_open_nonempty Set.univ isOpen_univ
        ⟨ComplexPoint.asOpenPoint Z WZ_dom z hz_dom, trivial⟩
      apply hw.2
      let wZ : ComplexPoint Z := Point.map (ComplexPoint.openInclusion Z WZ_dom) w
      have hwZ_dom : wZ ∈ Point.overOpen WZ_dom := by
        change (Point.map (ComplexPoint.openInclusion Z WZ_dom) w).underlying ∈ WZ_dom
        rw [Point.underlying_map]
        exact w.underlying.2
      have hw_eval : Point.evaluate ⊤ cZ_dom w =
          Point.evaluate W cW (Point.map j (Point.map q wZ)) := by
        rw [Point.evaluate_map j W cW (Point.map q wZ),
          Point.evaluate_map q (j.left ⁻¹ᵁ W) cU wZ,
          Point.evaluate_res hWZ_dom_VZ cZ wZ hwZ_dom]
        change Point.evaluate ⊤ cZ_dom w = Point.evaluate WZ_dom cZ_res wZ
        rw [Point.evaluate_map (ComplexPoint.openInclusion Z WZ_dom) WZ_dom cZ_res w]
        change Point.evaluate ⊤ cZ_dom w =
          Point.evaluate (WZ_dom.ι ⁻¹ᵁ WZ_dom) (WZ_dom.ι.app WZ_dom cZ_res) w
        rw [Point.evaluate_res (X := Z_dom) (U := WZ_dom.ι ⁻¹ᵁ WZ_dom) (V := ⊤)
          WZ_dom.ι_preimage_self.ge (WZ_dom.ι.app WZ_dom cZ_res) w trivial]
        congr 1
        have hmap_eq : WZ_dom.ι.appLE WZ_dom ⊤ WZ_dom.ι_preimage_self.ge = WZ_dom.topIso.inv := by
          rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
          exact congrArg Z.left.presheaf.map (Subsingleton.elim _ _)
        exact (ConcreteCategory.congr_hom hmap_eq cZ_res).symm
      rw [hw_eval]
      exact hvanish_of_mem_i _ ((Point.mem_overOpen_map_iff j (Point.map q wZ) W).mpr
        ((Point.mem_overOpen_map_iff q wZ (j.left ⁻¹ᵁ W)).mpr (hWZ_dom_VZ hwZ_dom)))
        ((hpreimage (Point.map q wZ)).mpr ⟨wZ, rfl⟩)
    have hcZ_res0 : cZ_res = 0 :=
      (WZ_dom.topIso.commRingCatIsoToRingEquiv.symm).injective
        (hcZ_dom_zero.trans (map_zero _).symm)
    rw [← Z.left.presheaf.germ_res_apply (homOfLE hWZ_dom_VZ) z.underlying hz_dom cZ]
    change Z.left.presheaf.germ WZ_dom z.underlying hz_dom cZ_res = 0
    rw [hcZ_res0, map_zero]
  -- 5. Both `R ⧸ PU` and `R ⧸ IZ` have Krull dimension `k`, so `PU = IZ`.
  have hPU_le_IZ : PU ≤ IZ := by
    rw [← hspan_cU, Ideal.span_singleton_le_iff_mem]
    exact hcU_mem_IZ
  have hdimR : ringKrullDim R = (k + 1 : ℕ) := hstalk_dim U (k + 1) qz
  have hdimSZ : ringKrullDim SZ = (k : ℕ) := hstalk_dim Z k z
  have hdim_quot_IZ : ringKrullDim (R ⧸ IZ) = (k : ℕ) := by
    rw [← hdimSZ]
    exact ringKrullDim_eq_of_ringEquiv hquot_equiv
  have hdim_quot_PU : ringKrullDim (R ⧸ PU) = (k : ℕ) := by
    have hadd := Ideal.ringKrullDim_quotient_add_one_eq_of_isPrime_height_eq_one PU hPU_ht
    rw [hdimR] at hadd
    cases hd : ringKrullDim (R ⧸ PU) with
    | bot =>
      rw [hd] at hadd
      change (⊥ : WithBot ℕ∞) = _ at hadd
      exact absurd hadd WithBot.bot_ne_coe
    | coe n =>
      rw [hd] at hadd
      have hcoe : n + 1 = (k + 1 : ℕ) := WithBot.coe_injective (by simpa using hadd)
      cases n with
      | top =>
        have htop : (⊤ : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := by simpa using hcoe
        exact absurd htop (ENat.top_ne_natCast (k + 1))
      | coe m =>
        have hm : m = k := by exact_mod_cast Nat.add_right_cancel (by exact_mod_cast hcoe)
        subst hm; rfl
  have hPU_eq_IZ : PU = IZ := by
    by_contra hne
    have hlt : PU < IZ := lt_of_le_of_ne hPU_le_IZ hne
    obtain ⟨r, hrIZ, hrPU⟩ := exists_mem_notMem_of_lt hlt
    have : IsLocalRing (R ⧸ PU) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    let xQ : R ⧸ PU := Ideal.Quotient.mk PU r
    have hxQ_ne : xQ ≠ 0 := fun h0 => hrPU ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hxQ_nzd : xQ ∈ nonZeroDivisors (R ⧸ PU) := mem_nonZeroDivisors_of_ne_zero hxQ_ne
    have hxQ_max : xQ ∈ IsLocalRing.maximalIdeal (R ⧸ PU) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hr_max : r ∈ IsLocalRing.maximalIdeal R :=
        IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hrIZ
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑(hu.unit⁻¹) : R ⧸ PU)
      have h1 : r * y - 1 ∈ PU := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy]
        exact sub_eq_zero.mpr (Units.mul_inv hu.unit)
      have h1max : r * y - 1 ∈ IsLocalRing.maximalIdeal R :=
        IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) h1
      have hneg1 : (-1 : R) ∈ IsLocalRing.maximalIdeal R := by
        simpa using Ideal.sub_mem _ h1max (Ideal.mul_mem_right y _ hr_max)
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hneg1 isUnit_one.neg)
    have hdim_sub : ringKrullDim ((R ⧸ PU) ⧸ Ideal.span {xQ}) + 1 = ringKrullDim (R ⧸ PU) :=
      ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
        hxQ_nzd hxQ_max
    have hsurj : Function.Surjective
        (Ideal.Quotient.lift (Ideal.span {xQ})
          (Ideal.Quotient.lift PU (Ideal.Quotient.mk IZ) fun a ha =>
            (Ideal.Quotient.eq_zero_iff_mem).mpr (hPU_le_IZ ha))
          (by
            intro a ha
            rw [Ideal.mem_span_singleton] at ha
            obtain ⟨c, rfl⟩ := ha
            rw [map_mul]
            have hx0 : Ideal.Quotient.lift PU (Ideal.Quotient.mk IZ)
                (fun a ha => (Ideal.Quotient.eq_zero_iff_mem).mpr (hPU_le_IZ ha)) xQ = 0 := by
              change Ideal.Quotient.mk IZ r = 0
              exact (Ideal.Quotient.eq_zero_iff_mem).mpr hrIZ
            rw [hx0, zero_mul])) := by
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk PU a), rfl⟩
    have hle_dim : ringKrullDim (R ⧸ IZ) ≤ ringKrullDim ((R ⧸ PU) ⧸ Ideal.span {xQ}) :=
      ringKrullDim_le_of_surjective _ hsurj
    rw [hdim_quot_IZ] at hle_dim
    rw [hdim_quot_PU] at hdim_sub
    have hadd_le : ((k : ℕ) : WithBot ℕ∞) + 1 ≤ ((k : ℕ) : WithBot ℕ∞) :=
      calc ((k : ℕ) : WithBot ℕ∞) + 1 ≤ ringKrullDim ((R ⧸ PU) ⧸ Ideal.span {xQ}) + 1 :=
            add_le_add hle_dim le_rfl
        _ = ((k : ℕ) : WithBot ℕ∞) := hdim_sub
    have hnat : k + 1 ≤ k := by
      have hcoe : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := WithBot.coe_le_coe.mp (by simpa using hadd_le)
      exact_mod_cast hcoe
    omega
  -- 6. Finally, `IZ ≰ (maximalIdeal R)^2` by Nakayama's lemma.
  intro hmem_sq
  have hIZ_le_sq : IZ ≤ (IsLocalRing.maximalIdeal R) ^ 2 := by
    rw [← hPU_eq_IZ, ← hspan_cU, Ideal.span_singleton_le_iff_mem]
    exact hmem_sq
  have : IsRegularLocalRing (R ⧸ IZ) := IsRegularLocalRing.of_ringEquiv hquot_equiv.symm
  have hspan_quot : (IsLocalRing.maximalIdeal (R ⧸ IZ)).spanFinrank = k := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ IZ)
    rw [hdim_quot_IZ] at h1
    exact Nat.cast_injective (WithBot.coe_injective h1)
  have hspan_R : (IsLocalRing.maximalIdeal R).spanFinrank = k + 1 := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hdimR] at h1
    exact Nat.cast_injective (WithBot.coe_injective h1)
  obtain ⟨sQ, hsQ_card, hsQ_span⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank
      (IsNoetherian.noetherian (IsLocalRing.maximalIdeal (R ⧸ IZ)))
  rw [hspan_quot] at hsQ_card
  have hlift : ∀ y ∈ (sQ : Set (R ⧸ IZ)), ∃ x ∈ IsLocalRing.maximalIdeal R, Ideal.Quotient.mk IZ x = y := by
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨x, ?_, rfl⟩
    have hy_max : Ideal.Quotient.mk IZ x ∈ IsLocalRing.maximalIdeal (R ⧸ IZ) := by
      rw [← hsQ_span]; exact Ideal.subset_span hy
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy_max ⊢
    intro hu
    exact hy_max (hu.map (Ideal.Quotient.mk IZ))
  choose lift_fn hlift_mem hlift_eq using hlift
  let sR : Set R := Set.image (fun y : (sQ : Set (R ⧸ IZ)) => lift_fn y.1 y.2) Set.univ
  have hsR_le : Ideal.span sR ≤ IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le]
    rintro _ ⟨y, -, rfl⟩
    exact hlift_mem y.1 y.2
  have hmax_le_sup : IsLocalRing.maximalIdeal R ≤ Ideal.span sR ⊔ IZ := by
    intro x hx
    have hxQ : Ideal.Quotient.mk IZ x ∈ IsLocalRing.maximalIdeal (R ⧸ IZ) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : R ⧸ IZ)
      have h1 : x * y - 1 ∈ IZ := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hy, ← hu_eq,
          Units.mul_inv]
        exact sub_self 1
      have h1max : x * y - 1 ∈ IsLocalRing.maximalIdeal R :=
        IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) h1
      have hxy : x * y ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right y _ hx
      have hneg1 : (-1 : R) ∈ IsLocalRing.maximalIdeal R := by
        simpa using Ideal.sub_mem _ h1max hxy
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hneg1 isUnit_one.neg)
    rw [← hsQ_span] at hxQ
    change Ideal.Quotient.mk IZ x ∈ Ideal.span (sQ : Set (R ⧸ IZ)) at hxQ
    have hmap : Ideal.span (sQ : Set (R ⧸ IZ)) = (Ideal.span sR).map (Ideal.Quotient.mk IZ) := by
      rw [Ideal.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, sR, Set.mem_univ, true_and, Subtype.exists]
      constructor
      · intro hy; exact ⟨lift_fn y hy, ⟨y, hy, rfl⟩, hlift_eq y hy⟩
      · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rwa [hlift_eq y' hy']
    rw [hmap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hxQ
    obtain ⟨r, hr, hrx⟩ := hxQ
    have hdiff : x - r ∈ IZ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hrx, sub_self]
    have hsum : x = r + (x - r) := by abel
    rw [hsum]
    exact Submodule.add_mem_sup hr hdiff
  have hmax_le_smul : IsLocalRing.maximalIdeal R ≤
      Ideal.span sR ⊔ (IsLocalRing.maximalIdeal R) • (IsLocalRing.maximalIdeal R) := by
    refine hmax_le_sup.trans (sup_le_sup_left ?_ _)
    rw [smul_eq_mul, ← sq]
    exact hIZ_le_sq
  have hmax_eq_span : IsLocalRing.maximalIdeal R ≤ Ideal.span sR :=
    Submodule.le_of_le_smul_of_le_jacobson
      ((IsLocalRing.maximalIdeal R).fg_of_isNoetherianRing)
      (le_of_eq (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm)
      hmax_le_smul
  have hmax_eq : IsLocalRing.maximalIdeal R = Ideal.span sR :=
    le_antisymm hmax_eq_span hsR_le
  have hle_k : (IsLocalRing.maximalIdeal R).spanFinrank ≤ k := by
    rw [hmax_eq]
    have hsR_fin : sR.Finite := Set.finite_univ.image _
    calc (Ideal.span sR).spanFinrank ≤ sR.ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite hsR_fin
      _ ≤ (Set.univ : Set (sQ : Set (R ⧸ IZ))).ncard := Set.ncard_image_le Set.finite_univ
      _ = sQ.card := by simp
      _ = k := hsQ_card
  omega

end HodgeAtoms

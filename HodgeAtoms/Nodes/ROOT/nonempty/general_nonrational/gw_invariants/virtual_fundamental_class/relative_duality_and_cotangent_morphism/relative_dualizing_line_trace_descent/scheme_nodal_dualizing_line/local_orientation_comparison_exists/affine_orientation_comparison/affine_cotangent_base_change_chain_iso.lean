module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_det_iso_base_change
public import Mathlib.Algebra.Homology.Double
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

public section

open CategoryTheory Limits TensorProduct
open scoped ChangeOfRings

universe u

namespace HodgeAtoms

/-- Linear maps out of `D ⊗[B] X` agree once they agree on `1 ⊗ x (1 ⊗ m)`, where
`x` identifies `B ⊗[A] M` with `X`. -/
private theorem baseChange_hom_ext_of_iso {A B D : Type u} [CommRing A] [CommRing B]
    [CommRing D] [Algebra A B] [Algebra B D] {M : Type u} [AddCommGroup M] [Module A M]
    {X : ModuleCat.{u} B} (x : ModuleCat.of B (B ⊗[A] M) ≅ X) {Z : Type u} [AddCommGroup Z]
    [Module D Z] (φ ψ : D ⊗[B] X →ₗ[D] Z)
    (h : ∀ m : M, φ ((1 : D) ⊗ₜ[B] x.hom ((1 : B) ⊗ₜ[A] m)) =
      ψ ((1 : D) ⊗ₜ[B] x.hom ((1 : B) ⊗ₜ[A] m))) : φ = ψ := by
  have hy : ∀ z : B ⊗[A] M, φ ((1 : D) ⊗ₜ[B] x.hom z) = ψ ((1 : D) ⊗ₜ[B] x.hom z) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
    | tmul b m =>
      have hb : (b ⊗ₜ[A] m : B ⊗[A] M) = b • ((1 : B) ⊗ₜ[A] m) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      have hx : x.hom (b ⊗ₜ[A] m) = b • x.hom ((1 : B) ⊗ₜ[A] m) := by
        rw [hb]
        exact map_smul x.hom.hom b _
      have h1 : ((1 : D) ⊗ₜ[B] (b • x.hom ((1 : B) ⊗ₜ[A] m)) : D ⊗[B] X) =
          (algebraMap B D b) • ((1 : D) ⊗ₜ[B] x.hom ((1 : B) ⊗ₜ[A] m)) := by
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
        rw [smul_eq_mul, mul_one]
      rw [hx, h1, map_smul, map_smul, h m]
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul a y =>
    have ha : (a ⊗ₜ[B] y : D ⊗[B] X) = a • ((1 : D) ⊗ₜ[B] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hy' : y = x.hom (x.inv y) := by simp
    rw [ha, map_smul, map_smul, hy', hy]

/-- The explicit module isomorphism produced by the factor identities sends
`1 ⊗ x (1 ⊗ n)` to `x' (1 ⊗ u (1 ⊗ n))`. -/
theorem affineFactorIso_apply {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [Algebra A B] [Algebra B D] [Algebra A C] [Algebra C D]
    {M : ModuleCat.{u} A} {M' : ModuleCat.{u} C} (u : ModuleCat.of C (C ⊗[A] M) ≅ M')
    {X : ModuleCat.{u} B} (x : ModuleCat.of B (B ⊗[A] M) ≅ X)
    {X' : ModuleCat.{u} D} (x' : ModuleCat.of D (D ⊗[C] M') ≅ X')
    (τ : ModuleCat.of D (D ⊗[C] (C ⊗[A] M)) ≅ ModuleCat.of D (D ⊗[B] (B ⊗[A] M)))
    (hτ : ∀ m : M, τ.hom ((1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] m)) = (1 : D) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m))
    (n : M) :
    ((x.toLinearEquiv.baseChange B D _ _).toModuleIso.symm ≪≫ τ.symm ≪≫
        (u.toLinearEquiv.baseChange C D _ _).toModuleIso ≪≫ x').hom
      ((1 : D) ⊗ₜ[B] x.hom ((1 : B) ⊗ₜ[A] n)) =
    x'.hom ((1 : D) ⊗ₜ[C] u.hom ((1 : C) ⊗ₜ[A] n)) := by
  have h1 : (x.toLinearEquiv.baseChange B D _ _).symm ((1 : D) ⊗ₜ[B] x.hom ((1 : B) ⊗ₜ[A] n)) =
      (1 : D) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] n) := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.baseChange_tmul]
    rfl
  have h2 : τ.inv ((1 : D) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] n)) = (1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] n) := by
    rw [← hτ n]
    exact Iso.hom_inv_id_apply τ _
  simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_inv, LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom,
    LinearEquiv.coe_toLinearMap]
  erw [h1, h2, LinearEquiv.baseChange_tmul]
  rfl

/-- A cochain complex concentrated in degrees `-1` and `0`, with isomorphisms of its two
terms to the source and target of `f` compatible with the differential, is isomorphic
to `double f`, with the prescribed components. -/
theorem exists_iso_double_of_components {C : Type*} [Category C] [HasZeroMorphisms C]
    [HasZeroObject C] {K : CochainComplex C ℤ} {X₀ X₁ : C} (f : X₀ ⟶ X₁)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (hK : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → IsZero (K.X j))
    (e₀ : K.X (-1) ≅ X₀) (e₁ : K.X 0 ≅ X₁)
    (comm : K.d (-1) 0 ≫ e₁.hom = e₀.hom ≫ f) :
    ∃ W : K ≅ HomologicalComplex.double f hRel,
      W.hom.f (-1) = e₀.hom ≫ (HomologicalComplex.doubleXIso₀ f hRel).inv ∧
      W.hom.f 0 = e₁.hom ≫ (HomologicalComplex.doubleXIso₁ f hRel (by decide)).inv := by
  have hcomm : e₀.inv ≫ K.d (-1) 0 = f ≫ e₁.inv := by
    rw [← cancel_mono e₁.hom]
    simp only [Category.assoc, comm, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hzero : ∀ k : ℤ, (ComplexShape.up ℤ).Rel 0 k → e₁.inv ≫ K.d 0 k = 0 := by
    intro k hk
    have hk1 : k = 1 := by simp at hk; omega
    subst hk1
    exact (hK 1 (by decide) (by decide)).eq_of_tgt _ _
  let φ := HomologicalComplex.mkHomFromDouble (K := K) hRel (by decide) e₀.inv e₁.inv
    hcomm hzero
  have hφ₀ : φ.f (-1) = (HomologicalComplex.doubleXIso₀ f hRel).hom ≫ e₀.inv :=
    HomologicalComplex.mkHomFromDouble_f₀ _ _ _ _ _ _
  have hφ₁ : φ.f 0 = (HomologicalComplex.doubleXIso₁ f hRel (by decide)).hom ≫ e₁.inv :=
    HomologicalComplex.mkHomFromDouble_f₁ _ _ _ _ _ _
  have hiso : ∀ n : ℤ, IsIso (φ.f n) := by
    intro n
    by_cases h₀ : n = -1
    · subst h₀
      rw [hφ₀]
      infer_instance
    by_cases h₁ : n = 0
    · subst h₁
      rw [hφ₁]
      infer_instance
    have hX := HomologicalComplex.isZero_double_X f hRel n h₀ h₁
    have hY := hK n h₀ h₁
    exact ⟨hX.from_ (K.X n), hX.eq_of_src _ _, hY.eq_of_src _ _⟩
  haveI := HomologicalComplex.Hom.isIso_of_components φ
  let W := (asIso φ).symm
  have hWW : ∀ i : ℤ, W.hom.f i ≫ φ.f i = 𝟙 _ := by
    intro i
    have h := congrArg (fun g : K ⟶ K => g.f i) W.hom_inv_id
    rw [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h
    exact h
  refine ⟨W, ?_, ?_⟩
  · calc W.hom.f (-1) = (W.hom.f (-1) ≫ φ.f (-1)) ≫ e₀.hom ≫
          (HomologicalComplex.doubleXIso₀ f hRel).inv := by
          rw [hφ₀]; simp
      _ = _ := by rw [hWW, Category.id_comp]
  · calc W.hom.f 0 = (W.hom.f 0 ≫ φ.f 0) ≫ e₁.hom ≫
          (HomologicalComplex.doubleXIso₁ f hRel (by decide)).inv := by
          rw [hφ₁]; simp
      _ = _ := by rw [hWW, Category.id_comp]

/-- Chain isomorphism for the two-step cotangent base change. Let `P → P'` be a map of
extensions over `K → K'`, with base-change module isomorphisms `u₀, u₁` given by the
cotangent maps, and let `L, L'` be rings over `K, K'` with `L → L'`. The scalar
extension to `L'` of the two-term complex `L ⊗ (cotangent → cotangent space)` of `P` is
isomorphic to the two-term complex `L' ⊗ (cotangent → cotangent space)` of `P'`, with
components the explicit factor isomorphisms. -/
theorem exists_cotangent_chainIso_twoStep
    {R R' K K' L L' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [CommRing L] [CommRing L']
    [Algebra R K] [Algebra R' K'] [Algebra K K'] [Algebra R R'] [Algebra R K']
    [IsScalarTower R R' K'] [Algebra K L] [Algebra L L'] [Algebra K' L']
    (P : Algebra.Extension.{u} R K) (P' : Algebra.Extension.{u} R' K') (g : P.Hom P')
    (u₀ : ModuleCat.of K' (K' ⊗[K] P.CotangentSpace) ≅ ModuleCat.of K' P'.CotangentSpace)
    (hu₀ : u₀.hom =
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map g).liftBaseChange K'))
    (u₁ : ModuleCat.of K' (K' ⊗[K] P.Cotangent) ≅ ModuleCat.of K' P'.Cotangent)
    (hu₁ : u₁.hom = ModuleCat.ofHom ((Algebra.Extension.Cotangent.map g).liftBaseChange K'))
    (τ₀ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] P.CotangentSpace)) ≅
      ModuleCat.of L' (L' ⊗[L] (L ⊗[K] P.CotangentSpace)))
    (hτ₀ : ∀ m : P.CotangentSpace, τ₀.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m))
    (τ₁ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] P.Cotangent)) ≅
      ModuleCat.of L' (L' ⊗[L] (L ⊗[K] P.Cotangent)))
    (hτ₁ : ∀ m : P.Cotangent, τ₁.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m)) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (P.cotangentComplex.baseChange L)
    let dP' := ModuleCat.ofHom (P'.cotangentComplex.baseChange L')
    ∃ W : (cochainComplexExtendScalars L L').obj (HomologicalComplex.double dP hRel) ≅
        HomologicalComplex.double dP' hRel,
      HomologicalComplex.Hom.isoApp W 0 =
        ModuleCat.extendScalarsAlgebraMapIso (S := L') ((HomologicalComplex.double dP hRel).X 0) ≪≫
          (((HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ τ₀.symm ≪≫
            (u₀.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫
            (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).symm) ∧
      HomologicalComplex.Hom.isoApp W (-1) =
        ModuleCat.extendScalarsAlgebraMapIso (S := L')
            ((HomologicalComplex.double dP hRel).X (-1)) ≪≫
          (((HomologicalComplex.doubleXIso₀ dP hRel).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ τ₁.symm ≪≫
            (u₁.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫
            (HomologicalComplex.doubleXIso₀ dP' hRel).symm) := by
  intro hRel dP dP'
  set CP := HomologicalComplex.double dP hRel
  set w₀ := ((HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm.toLinearEquiv.baseChange
      L L' _ _).toModuleIso.symm ≪≫ τ₀.symm ≪≫
    (u₀.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫
    (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).symm
  set w₁ := ((HomologicalComplex.doubleXIso₀ dP hRel).symm.toLinearEquiv.baseChange
      L L' _ _).toModuleIso.symm ≪≫ τ₁.symm ≪≫
    (u₁.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫
    (HomologicalComplex.doubleXIso₀ dP' hRel).symm
  let c₀ := ModuleCat.extendScalarsAlgebraMapIso (S := L') (CP.X 0)
  let c₁ := ModuleCat.extendScalarsAlgebraMapIso (S := L') (CP.X (-1))
  have hsupp : ∀ j : ℤ, j ≠ -1 → j ≠ 0 →
      IsZero (((cochainComplexExtendScalars L L').obj CP).X j) := by
    intro j h₁ h₀
    exact (ModuleCat.extendScalars (algebraMap L L')).map_isZero
      (HomologicalComplex.isZero_double_X dP hRel j h₁ h₀)
  -- the differential square, checked on generators
  have hsq : ModuleCat.ofHom ((CP.d (-1) 0).hom.baseChange L') ≫ w₀.hom ≫
      (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).hom =
      w₁.hom ≫ (HomologicalComplex.doubleXIso₀ dP' hRel).hom ≫ dP' := by
    apply ModuleCat.hom_ext
    refine baseChange_hom_ext_of_iso (HomologicalComplex.doubleXIso₀ dP hRel).symm _ _ ?_
    intro m
    have hd : CP.d (-1) 0 = (HomologicalComplex.doubleXIso₀ dP hRel).hom ≫ dP ≫
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv :=
      HomologicalComplex.double_d dP hRel (by decide)
    have hL : (CP.d (-1) 0).hom ((HomologicalComplex.doubleXIso₀ dP hRel).inv ((1 : L) ⊗ₜ[K] m)) =
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv
          ((1 : L) ⊗ₜ[K] P.cotangentComplex m) := by
      rw [hd]
      simp [dP]
    have hw₀ := affineFactorIso_apply (M := ModuleCat.of K P.CotangentSpace) u₀ (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
      (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).symm τ₀ hτ₀ (P.cotangentComplex m)
    have hw₁ := affineFactorIso_apply (M := ModuleCat.of K P.Cotangent) u₁ (HomologicalComplex.doubleXIso₀ dP hRel).symm
      (HomologicalComplex.doubleXIso₀ dP' hRel).symm τ₁ hτ₁ m
    simp only [Iso.symm_hom] at hw₀ hw₁
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.baseChange_tmul, Iso.symm_hom]
    rw [hL]
    erw [hw₀, hw₁]
    rw [hu₀, hu₁]
    simp [dP', LinearMap.liftBaseChange_tmul, Algebra.Extension.CotangentSpace.map_cotangentComplex]
  obtain ⟨W, hW₁, hW₀⟩ := exists_iso_double_of_components (K := (cochainComplexExtendScalars L L').obj CP)
    dP' hRel hsupp (c₁ ≪≫ w₁ ≪≫ HomologicalComplex.doubleXIso₀ dP' hRel)
    (c₀ ≪≫ w₀ ≪≫ HomologicalComplex.doubleXIso₁ dP' hRel (by decide)) (by
      have hnat := ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := L') (CP.d (-1) 0)
      change (ModuleCat.extendScalars (algebraMap L L')).map (CP.d (-1) 0) ≫ c₀.hom ≫ w₀.hom ≫
          (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).hom =
        (c₁.hom ≫ w₁.hom ≫ (HomologicalComplex.doubleXIso₀ dP' hRel).hom) ≫ dP'
      rw [reassoc_of% hnat, hsq]
      rfl)
  refine ⟨W, ?_, ?_⟩
  · apply Iso.ext
    rw [HomologicalComplex.Hom.isoApp_hom, hW₀]
    simp [c₀]
    rfl
  · apply Iso.ext
    rw [HomologicalComplex.Hom.isoApp_hom, hW₁]
    simp [c₁]
    rfl

/-- Linear maps out of `D ⊗[B] Y` agree once they agree on `1 ⊗ y n`, where `y`
identifies `M` with `Y`. -/
private theorem baseChange_hom_ext_of_iso_single {B D : Type u} [CommRing B] [CommRing D]
    [Algebra B D] {M Y : ModuleCat.{u} B} (y : M ≅ Y) {Z : Type u} [AddCommGroup Z]
    [Module D Z] (φ ψ : D ⊗[B] Y →ₗ[D] Z)
    (h : ∀ n : M, φ ((1 : D) ⊗ₜ[B] y.hom n) = ψ ((1 : D) ⊗ₜ[B] y.hom n)) : φ = ψ := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | tmul a z =>
    have ha : (a ⊗ₜ[B] z : D ⊗[B] Y) = a • ((1 : D) ⊗ₜ[B] z) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hz : z = y.hom (y.inv z) := by simp
    rw [ha, map_smul, map_smul, hz, h]

/-- The explicit one-step factor isomorphism sends `1 ⊗ y n` to `y' (u (1 ⊗ n))`. -/
theorem affineFactorIso_single_apply {B D : Type u} [CommRing B] [CommRing D] [Algebra B D]
    {M Y : ModuleCat.{u} B} (y : M ≅ Y) {M' Y' : ModuleCat.{u} D}
    (u : ModuleCat.of D (D ⊗[B] M) ≅ M') (y' : M' ≅ Y') (n : M) :
    ((y.toLinearEquiv.baseChange B D _ _).toModuleIso.symm ≪≫ u ≪≫ y').hom
      ((1 : D) ⊗ₜ[B] y.hom n) = y'.hom (u.hom ((1 : D) ⊗ₜ[B] n)) := by
  have h1 : (y.toLinearEquiv.baseChange B D _ _).symm ((1 : D) ⊗ₜ[B] y.hom n) =
      (1 : D) ⊗ₜ[B] n := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.baseChange_tmul]
    rfl
  simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
    LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
  erw [h1]

/-- Chain isomorphism for the one-step cotangent base change of the two-term
complex `cotangent → cotangent space` of an extension `Q` over `L` to that of `Q'` over
`L'`, with components the explicit factor isomorphisms. -/
theorem exists_cotangent_chainIso_single
    {R R' L L' : Type u} [CommRing R] [CommRing R'] [CommRing L] [CommRing L']
    [Algebra R L] [Algebra R' L'] [Algebra L L'] [Algebra R R'] [Algebra R L']
    [IsScalarTower R R' L']
    (Q : Algebra.Extension.{u} R L) (Q' : Algebra.Extension.{u} R' L') (g : Q.Hom Q')
    (v₀ : ModuleCat.of L' (L' ⊗[L] Q.CotangentSpace) ≅ ModuleCat.of L' Q'.CotangentSpace)
    (hv₀ : v₀.hom =
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map g).liftBaseChange L'))
    (v₁ : ModuleCat.of L' (L' ⊗[L] Q.Cotangent) ≅ ModuleCat.of L' Q'.Cotangent)
    (hv₁ : v₁.hom = ModuleCat.ofHom ((Algebra.Extension.Cotangent.map g).liftBaseChange L')) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dQ := ModuleCat.ofHom Q.cotangentComplex
    let dQ' := ModuleCat.ofHom Q'.cotangentComplex
    ∃ V : (cochainComplexExtendScalars L L').obj (HomologicalComplex.double dQ hRel) ≅
        HomologicalComplex.double dQ' hRel,
      HomologicalComplex.Hom.isoApp V 0 =
        ModuleCat.extendScalarsAlgebraMapIso (S := L') ((HomologicalComplex.double dQ hRel).X 0) ≪≫
          (((HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ v₀ ≪≫
            (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).symm) ∧
      HomologicalComplex.Hom.isoApp V (-1) =
        ModuleCat.extendScalarsAlgebraMapIso (S := L')
            ((HomologicalComplex.double dQ hRel).X (-1)) ≪≫
          (((HomologicalComplex.doubleXIso₀ dQ hRel).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ v₁ ≪≫
            (HomologicalComplex.doubleXIso₀ dQ' hRel).symm) := by
  intro hRel dQ dQ'
  set CQ := HomologicalComplex.double dQ hRel
  set w₀ := ((HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm.toLinearEquiv.baseChange
      L L' _ _).toModuleIso.symm ≪≫ v₀ ≪≫
    (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).symm
  set w₁ := ((HomologicalComplex.doubleXIso₀ dQ hRel).symm.toLinearEquiv.baseChange
      L L' _ _).toModuleIso.symm ≪≫ v₁ ≪≫
    (HomologicalComplex.doubleXIso₀ dQ' hRel).symm
  let c₀ := ModuleCat.extendScalarsAlgebraMapIso (S := L') (CQ.X 0)
  let c₁ := ModuleCat.extendScalarsAlgebraMapIso (S := L') (CQ.X (-1))
  have hsupp : ∀ j : ℤ, j ≠ -1 → j ≠ 0 →
      IsZero (((cochainComplexExtendScalars L L').obj CQ).X j) := by
    intro j h₁ h₀
    exact (ModuleCat.extendScalars (algebraMap L L')).map_isZero
      (HomologicalComplex.isZero_double_X dQ hRel j h₁ h₀)
  have hsq : ModuleCat.ofHom ((CQ.d (-1) 0).hom.baseChange L') ≫ w₀.hom ≫
      (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).hom =
      w₁.hom ≫ (HomologicalComplex.doubleXIso₀ dQ' hRel).hom ≫ dQ' := by
    apply ModuleCat.hom_ext
    refine baseChange_hom_ext_of_iso_single (HomologicalComplex.doubleXIso₀ dQ hRel).symm _ _ ?_
    intro m
    have hd : CQ.d (-1) 0 = (HomologicalComplex.doubleXIso₀ dQ hRel).hom ≫ dQ ≫
        (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).inv :=
      HomologicalComplex.double_d dQ hRel (by decide)
    have hL : (CQ.d (-1) 0).hom ((HomologicalComplex.doubleXIso₀ dQ hRel).inv m) =
        (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).inv (Q.cotangentComplex m) := by
      rw [hd]
      simp [dQ]
    have hw₀ := affineFactorIso_single_apply (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm
      v₀ (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).symm (Q.cotangentComplex m)
    have hw₁ := affineFactorIso_single_apply (HomologicalComplex.doubleXIso₀ dQ hRel).symm
      v₁ (HomologicalComplex.doubleXIso₀ dQ' hRel).symm m
    simp only [Iso.symm_hom] at hw₀ hw₁
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.baseChange_tmul, Iso.symm_hom]
    rw [hL]
    erw [hw₀, hw₁]
    rw [hv₀, hv₁]
    simp [dQ', LinearMap.liftBaseChange_tmul, Algebra.Extension.CotangentSpace.map_cotangentComplex]
  obtain ⟨V, hV₁, hV₀⟩ := exists_iso_double_of_components
    (K := (cochainComplexExtendScalars L L').obj CQ)
    dQ' hRel hsupp (c₁ ≪≫ w₁ ≪≫ HomologicalComplex.doubleXIso₀ dQ' hRel)
    (c₀ ≪≫ w₀ ≪≫ HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)) (by
      have hnat := ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := L') (CQ.d (-1) 0)
      change (ModuleCat.extendScalars (algebraMap L L')).map (CQ.d (-1) 0) ≫ c₀.hom ≫ w₀.hom ≫
          (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).hom =
        (c₁.hom ≫ w₁.hom ≫ (HomologicalComplex.doubleXIso₀ dQ' hRel).hom) ≫ dQ'
      rw [reassoc_of% hnat, hsq]
      rfl)
  refine ⟨V, ?_, ?_⟩
  · apply Iso.ext
    rw [HomologicalComplex.Hom.isoApp_hom, hV₀]
    simp [c₀]
    rfl
  · apply Iso.ext
    rw [HomologicalComplex.Hom.isoApp_hom, hV₁]
    simp [c₁]
    rfl

/-- Abstract cancellation for the comparison property: a square involving the
scalar-extension identifications `c, c'` and the factor isomorphisms `w, w'`. -/
private theorem comparison_cancel_aux {C : Type*} [Category C]
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ M N : C}
    (c : X₁ ≅ Y₁) (c' : X₂ ≅ Y₂) (w : Y₁ ≅ Z₁) (w' : Y₂ ≅ Z₂) (x : M ≅ Z₁) (y : N ≅ Z₂)
    (F : X₁ ⟶ X₂) (G : Y₁ ⟶ Y₂) (T : M ⟶ N)
    (hnat : F ≫ c'.hom = c.hom ≫ G)
    (key : G ≫ w'.hom ≫ y.inv = w.hom ≫ x.inv ≫ T) :
    x.hom ≫ ((c ≪≫ w).inv ≫ F ≫ (c' ≪≫ w').hom) ≫ y.inv = T := by
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [reassoc_of% hnat, Iso.inv_hom_id_assoc, key]
  simp

/-- The base-changed comparison map, conjugated by the cotangent chain isomorphisms, is
again a comparison map: its components are the base changes of the cotangent maps of
the primed lift, provided the cotangent maps of the unprimed lift, the transport maps
and the primed lift commute. -/
theorem cotangent_chainIso_comparison
    {R R' K K' L L' : Type u} [CommRing R] [CommRing R'] [CommRing K] [CommRing K']
    [CommRing L] [CommRing L']
    [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [Algebra R' K'] [Algebra R' L'] [Algebra K' L'] [IsScalarTower R' K' L']
    [Algebra R R'] [Algebra K K'] [Algebra L L'] [Algebra R K'] [Algebra R L']
    [IsScalarTower R R' K'] [IsScalarTower R R' L']
    (P : Algebra.Extension.{u} R K) (P' : Algebra.Extension.{u} R' K')
    (Q : Algebra.Extension.{u} R L) (Q' : Algebra.Extension.{u} R' L')
    (g : P.Hom P') (h : Q.Hom Q') (φ : P.Hom Q) (φ' : P'.Hom Q')
    (u₀ : ModuleCat.of K' (K' ⊗[K] P.CotangentSpace) ≅ ModuleCat.of K' P'.CotangentSpace)
    (hu₀ : u₀.hom =
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map g).liftBaseChange K'))
    (u₁ : ModuleCat.of K' (K' ⊗[K] P.Cotangent) ≅ ModuleCat.of K' P'.Cotangent)
    (hu₁ : u₁.hom = ModuleCat.ofHom ((Algebra.Extension.Cotangent.map g).liftBaseChange K'))
    (τ₀ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] P.CotangentSpace)) ≅
      ModuleCat.of L' (L' ⊗[L] (L ⊗[K] P.CotangentSpace)))
    (hτ₀ : ∀ m : P.CotangentSpace, τ₀.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m))
    (τ₁ : ModuleCat.of L' (L' ⊗[K'] (K' ⊗[K] P.Cotangent)) ≅
      ModuleCat.of L' (L' ⊗[L] (L ⊗[K] P.Cotangent)))
    (hτ₁ : ∀ m : P.Cotangent, τ₁.hom ((1 : L') ⊗ₜ[K'] ((1 : K') ⊗ₜ[K] m)) =
      (1 : L') ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m))
    (v₀ : ModuleCat.of L' (L' ⊗[L] Q.CotangentSpace) ≅ ModuleCat.of L' Q'.CotangentSpace)
    (hv₀ : v₀.hom =
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map h).liftBaseChange L'))
    (v₁ : ModuleCat.of L' (L' ⊗[L] Q.Cotangent) ≅ ModuleCat.of L' Q'.Cotangent)
    (hv₁ : v₁.hom = ModuleCat.ofHom ((Algebra.Extension.Cotangent.map h).liftBaseChange L'))
    (hc₀ : ∀ m : P.CotangentSpace, Algebra.Extension.CotangentSpace.map h
        (Algebra.Extension.CotangentSpace.map φ m) =
      Algebra.Extension.CotangentSpace.map φ' (Algebra.Extension.CotangentSpace.map g m))
    (hc₁ : ∀ m : P.Cotangent, Algebra.Extension.Cotangent.map h
        (Algebra.Extension.Cotangent.map φ m) =
      Algebra.Extension.Cotangent.map φ' (Algebra.Extension.Cotangent.map g m)) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (P.cotangentComplex.baseChange L)
    let dP' := ModuleCat.ofHom (P'.cotangentComplex.baseChange L')
    let dQ := ModuleCat.ofHom Q.cotangentComplex
    let dQ' := ModuleCat.ofHom Q'.cotangentComplex
    ∀ (W : (cochainComplexExtendScalars L L').obj (HomologicalComplex.double dP hRel) ≅
        HomologicalComplex.double dP' hRel)
      (V : (cochainComplexExtendScalars L L').obj (HomologicalComplex.double dQ hRel) ≅
        HomologicalComplex.double dQ' hRel),
      HomologicalComplex.Hom.isoApp W 0 =
        ModuleCat.extendScalarsAlgebraMapIso (S := L') ((HomologicalComplex.double dP hRel).X 0) ≪≫
          (((HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ τ₀.symm ≪≫
            (u₀.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫
            (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).symm) →
      HomologicalComplex.Hom.isoApp W (-1) =
        ModuleCat.extendScalarsAlgebraMapIso (S := L')
            ((HomologicalComplex.double dP hRel).X (-1)) ≪≫
          (((HomologicalComplex.doubleXIso₀ dP hRel).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ τ₁.symm ≪≫
            (u₁.toLinearEquiv.baseChange K' L' _ _).toModuleIso ≪≫
            (HomologicalComplex.doubleXIso₀ dP' hRel).symm) →
      HomologicalComplex.Hom.isoApp V 0 =
        ModuleCat.extendScalarsAlgebraMapIso (S := L') ((HomologicalComplex.double dQ hRel).X 0) ≪≫
          (((HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ v₀ ≪≫
            (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).symm) →
      HomologicalComplex.Hom.isoApp V (-1) =
        ModuleCat.extendScalarsAlgebraMapIso (S := L')
            ((HomologicalComplex.double dQ hRel).X (-1)) ≪≫
          (((HomologicalComplex.doubleXIso₀ dQ hRel).symm.toLinearEquiv.baseChange
              L L' _ _).toModuleIso.symm ≪≫ v₁ ≪≫
            (HomologicalComplex.doubleXIso₀ dQ' hRel).symm) →
      ∀ (f₀ : HomologicalComplex.double dP hRel ⟶ HomologicalComplex.double dQ hRel),
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f₀.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f₀.f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₀ dP' hRel).inv ≫
          (W.inv ≫ (cochainComplexExtendScalars L L').map f₀ ≫ V.hom).f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dQ' hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ').liftBaseChange L') ∧
      (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).inv ≫
          (W.inv ≫ (cochainComplexExtendScalars L L').map f₀ ≫ V.hom).f 0 ≫
          (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ').liftBaseChange L') := by
  intro hRel dP dP' dQ dQ' W V hW₀ hW₁ hV₀ hV₁ f₀ hf₁ hf₀
  have hWinv : ∀ i : ℤ, W.inv.f i = (HomologicalComplex.Hom.isoApp W i).inv := fun _ => rfl
  have hVhom : ∀ i : ℤ, V.hom.f i = (HomologicalComplex.Hom.isoApp V i).hom := fun _ => rfl
  have hf₁' : f₀.f (-1) = (HomologicalComplex.doubleXIso₀ dP hRel).hom ≫
      ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L) ≫
      (HomologicalComplex.doubleXIso₀ dQ hRel).inv := by
    rw [← hf₁]; simp
  have hf₀' : f₀.f 0 = (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫
      ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L) ≫
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).inv := by
    rw [← hf₀]; simp
  constructor
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hWinv, hVhom, hW₁, hV₁]
    refine comparison_cancel_aux _ _ _ _ (HomologicalComplex.doubleXIso₀ dP' hRel).symm
      (HomologicalComplex.doubleXIso₀ dQ' hRel).symm _ _ _
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := L') (f₀.f (-1))) ?_
    apply ModuleCat.hom_ext
    refine baseChange_hom_ext_of_iso (HomologicalComplex.doubleXIso₀ dP hRel).symm _ _ ?_
    intro m
    have hw := affineFactorIso_apply (M := ModuleCat.of K P.Cotangent) u₁
      (HomologicalComplex.doubleXIso₀ dP hRel).symm
      (HomologicalComplex.doubleXIso₀ dP' hRel).symm τ₁ hτ₁ m
    have hv := affineFactorIso_single_apply (HomologicalComplex.doubleXIso₀ dQ hRel).symm
      v₁ (HomologicalComplex.doubleXIso₀ dQ' hRel).symm (Algebra.Extension.Cotangent.map φ m)
    simp only [Iso.symm_hom, Iso.symm_inv] at hw hv ⊢
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.baseChange_tmul]
    rw [hf₁']
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Iso.inv_hom_id_apply, LinearMap.liftBaseChange_tmul, one_smul]
    erw [hv, hw]
    rw [hu₁, hv₁]
    simp [LinearMap.liftBaseChange_tmul, hc₁]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hWinv, hVhom, hW₀, hV₀]
    refine comparison_cancel_aux _ _ _ _ (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).symm
      (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).symm _ _ _
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := L') (f₀.f 0)) ?_
    apply ModuleCat.hom_ext
    refine baseChange_hom_ext_of_iso (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
      _ _ ?_
    intro m
    have hw := affineFactorIso_apply (M := ModuleCat.of K P.CotangentSpace) u₀
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
      (HomologicalComplex.doubleXIso₁ dP' hRel (by decide)).symm τ₀ hτ₀ m
    have hv := affineFactorIso_single_apply
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).symm
      v₀ (HomologicalComplex.doubleXIso₁ dQ' hRel (by decide)).symm
      (Algebra.Extension.CotangentSpace.map φ m)
    simp only [Iso.symm_hom, Iso.symm_inv] at hw hv ⊢
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.baseChange_tmul]
    rw [hf₀']
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Iso.inv_hom_id_apply, LinearMap.liftBaseChange_tmul, one_smul]
    erw [hv, hw]
    rw [hu₀, hv₀]
    simp [LinearMap.liftBaseChange_tmul, hc₀]

/-- Naturality of the two-step factor isomorphism when the comparison on the
target modules is an arbitrary linear map after base change. -/
theorem affineFactorIso_square {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] [Algebra A B] [Algebra B D] [Algebra A C] [Algebra C D]
    {M : ModuleCat.{u} A} {M' : ModuleCat.{u} C} (u : ModuleCat.of C (C ⊗[A] M) ≅ M')
    {X : ModuleCat.{u} B} (x : ModuleCat.of B (B ⊗[A] M) ≅ X)
    {X' : ModuleCat.{u} D} (x' : ModuleCat.of D (D ⊗[C] M') ≅ X')
    (τ : ModuleCat.of D (D ⊗[C] (C ⊗[A] M)) ≅ ModuleCat.of D (D ⊗[B] (B ⊗[A] M)))
    (hτ : ∀ m : M, τ.hom ((1 : D) ⊗ₜ[C] ((1 : C) ⊗ₜ[A] m)) = (1 : D) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m))
    {N Y : ModuleCat.{u} B} {N' Y' : ModuleCat.{u} D} (y : Y ≅ N) (y' : Y' ≅ N')
    (v : ModuleCat.of D (D ⊗[B] N) ⟶ N') (f : X ⟶ Y) (f' : X' ⟶ Y')
    (a : ModuleCat.of B (B ⊗[A] M) ⟶ N) (a' : ModuleCat.of D (D ⊗[C] M') ⟶ N')
    (hf : x.hom ≫ f ≫ y.hom = a) (hf' : x'.hom ≫ f' ≫ y'.hom = a')
    (hc : ∀ m : M, v ((1 : D) ⊗ₜ[B] a ((1 : B) ⊗ₜ[A] m)) =
      a' ((1 : D) ⊗ₜ[C] u.hom ((1 : C) ⊗ₜ[A] m))) :
    (ModuleCat.extendScalars (algebraMap B D)).map f ≫
      (ModuleCat.extendScalars (algebraMap B D)).map y.hom ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := D) N).hom ≫ v ≫ y'.inv =
    (ModuleCat.extendScalarsAlgebraMapIso (S := D) X ≪≫
      ((x.toLinearEquiv.baseChange B D _ _).toModuleIso.symm ≪≫ τ.symm ≪≫
        (u.toLinearEquiv.baseChange C D _ _).toModuleIso ≪≫ x')).hom ≫ f' := by
  rw [← Functor.map_comp_assoc, ModuleCat.extendScalarsAlgebraMapIso_hom_naturality_assoc,
    Iso.trans_hom, Category.assoc, cancel_epi, ← cancel_mono y'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ModuleCat.hom_ext
  refine baseChange_hom_ext_of_iso x _ _ ?_
  intro m
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.baseChange_tmul]
  erw [affineFactorIso_apply u x x' τ hτ m]
  rw [← hf, ← hf'] at hc
  exact hc m

end HodgeAtoms

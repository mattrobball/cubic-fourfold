module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_det_iso_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_projective_ranks
public import Mathlib.Algebra.Homology.Homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_det_iso_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_iso_of_iso
import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

public section

open CategoryTheory Module TensorProduct
open scoped ChangeOfRings

universe u

namespace HodgeAtoms

/-- Extension of scalars of a two-term complex of finite projective modules of
constant ranks is again such a complex, with the same ranks. -/
theorem hasTwoTermProjectiveRanks_extendScalars
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁) :
    HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁ := by
  have key : ∀ (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M],
      Module.Finite B ((ModuleCat.extendScalars (algebraMap R B)).obj M) ∧
      Module.Projective B ((ModuleCat.extendScalars (algebraMap R B)).obj M) ∧
      ∀ p, Module.rankAtStalk (R := B) ((ModuleCat.extendScalars (algebraMap R B)).obj M) p =
        Module.rankAtStalk (R := R) M (PrimeSpectrum.comap (algebraMap R B) p) := by
    intro M _ _
    let e := (ModuleCat.extendScalarsAlgebraMapIso (S := B) M).toLinearEquiv
    refine ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm, fun p => ?_⟩
    rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_baseChange]
  have := hK.finite₀
  have := hK.projective₀
  have := hK.finite₁
  have := hK.projective₁
  obtain ⟨f₀, p₀, r₀⟩ := key (K.X 0)
  obtain ⟨f₁, p₁, r₁⟩ := key (K.X (-1))
  refine ⟨?_, f₀, p₀, f₁, p₁, ?_, ?_⟩
  · intro j h1 h0
    have := hK.support j h1 h0
    let e := (ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X j)).toLinearEquiv
    haveI : Subsingleton (B ⊗[R] (K.X j)) := by
      refine ⟨fun x y => ?_⟩
      have hz : ∀ z : B ⊗[R] (K.X j), z = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [hz x, hz y]
    exact e.toEquiv.subsingleton
  · intro p
    exact (r₀ p).trans (hK.rank₀ _)
  · intro p
    exact (r₁ p).trans (hK.rank₁ _)

/-- Extension of scalars along a flat ring map preserves quasi-isomorphisms of
integer cochain complexes. -/
theorem quasiIso_cochainComplexExtendScalars_map
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Module.Flat R B]
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso ((cochainComplexExtendScalars R B).map f) := by
  haveI : Limits.PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap R B)) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  infer_instance

/-- The surjective determinant isomorphism of the identity is the identity. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_det_iso_base_change_roof.0.HodgeAtoms.affineSurjectiveTwoTermDetIso_id"]
theorem affineSurjectiveTwoTermDetIso_id {A : Type u} [CommRing A]
    {X : CochainComplex (ModuleCat.{u} A) ℤ} {d : ℕ}
    (hX : HasTwoTermProjectiveRanks X d (d - 1))
    (h₀ : Function.Surjective ((𝟙 X : X ⟶ X).f 0).hom)
    (h₁ : Function.Surjective ((𝟙 X : X ⟶ X).f (-1)).hom) :
    affineSurjectiveTwoTermDetIso hX hX (𝟙 X) h₀ h₁ = LinearEquiv.refl A _ := by
  have h : affineSurjectiveTwoTermDetIso hX hX (𝟙 X) h₀ h₁ =
      TensorProduct.congr ((HomologicalComplex.Hom.isoApp (Iso.refl X) 0).toLinearEquiv.exteriorPower d)
        (((HomologicalComplex.Hom.isoApp (Iso.refl X) (-1)).toLinearEquiv.exteriorPower
          (d - 1)).symm.dualMap) :=
    affineSurjectiveTwoTermDetIso_of_iso hX hX (Iso.refl X) h₀ h₁
  have hrefl (i : ℤ) : (HomologicalComplex.Hom.isoApp (Iso.refl X) i).toLinearEquiv =
      LinearEquiv.refl A (X.X i) := by
    ext x
    simp [Iso.toLinearEquiv_apply]
  rw [h, hrefl 0, hrefl (-1), LinearEquiv.exteriorPower_refl, LinearEquiv.exteriorPower_refl,
    LinearEquiv.refl_symm, LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl]

/-- Determinant comparison of a base-changed roof, conjugated by chain isomorphisms.
Let `K ← T → L` be a termwise-surjective roof of quasi-isomorphisms over `R`
completing `f : K → L` up to homotopy, and let `W`, `V` identify the scalar
extensions of `K`, `L` to `B` with complexes `K'`, `L'`. Then the determinant
comparison of the roof `K' ← B ⊗ T → L'` (scalar extension followed by `W`, `V`)
is the inverse determinant of `W`, the inverse base-change identification of
determinant spaces, the base change of the original determinant comparison, the
base-change identification, and the determinant of `V`. -/
theorem affineTwoTermDetIso_baseChange_conj
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R] [Nontrivial B]
    {K L T : CochainComplex (ModuleCat.{u} R) ℤ} {k l t₀ t₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k (k - 1))
    (hL : HasTwoTermProjectiveRanks L l (l - 1))
    (hT : HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K) (c : T ⟶ L) (f : K ⟶ L) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c)
    [QuasiIso ((cochainComplexExtendScalars R B).map b)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c)]
    [QuasiIso ((cochainComplexExtendScalars R B).map f)]
    {K' L' : CochainComplex (ModuleCat.{u} B) ℤ}
    (hK' : HasTwoTermProjectiveRanks K' k (k - 1))
    (hL' : HasTwoTermProjectiveRanks L' l (l - 1))
    (W : (cochainComplexExtendScalars R B).obj K ≅ K')
    (V : (cochainComplexExtendScalars R B).obj L ≅ L')
    [QuasiIso ((cochainComplexExtendScalars R B).map b ≫ W.hom)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c ≫ V.hom)]
    (hb'₀ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f 0).hom)
    (hb'₁ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f (-1)).hom)
    (hc'₀ : Function.Surjective (((cochainComplexExtendScalars R B).map c ≫ V.hom).f 0).hom)
    (hc'₁ : Function.Surjective
      (((cochainComplexExtendScalars R B).map c ≫ V.hom).f (-1)).hom) :
    affineTwoTermDetIso hK' hL' (hasTwoTermProjectiveRanks_extendScalars hT)
        ((cochainComplexExtendScalars R B).map b ≫ W.hom)
        ((cochainComplexExtendScalars R B).map c ≫ V.hom) hb'₀ hb'₁ hc'₀ hc'₁ =
      (TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k)
          (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower
            (k - 1)).symm.dualMap)).symm ≪≫ₗ
        (affineTwoTermDetSpaceBaseChange hK (hasTwoTermProjectiveRanks_extendScalars hK)).symm ≪≫ₗ
        (affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁).baseChange R B ≪≫ₗ
        affineTwoTermDetSpaceBaseChange hL (hasTwoTermProjectiveRanks_extendScalars hL) ≪≫ₗ
        TensorProduct.congr ((HomologicalComplex.Hom.isoApp V 0).toLinearEquiv.exteriorPower l)
          (((HomologicalComplex.Hom.isoApp V (-1)).toLinearEquiv.exteriorPower
            (l - 1)).symm.dualMap) := by
  classical
  obtain ⟨Dt, -, hRoof, -, -, hComp⟩ := affineTwoTermDetIso_coherence B
  have hKB := hasTwoTermProjectiveRanks_extendScalars (B := B) hK
  have hLB := hasTwoTermProjectiveRanks_extendScalars (B := B) hL
  have hTB := hasTwoTermProjectiveRanks_extendScalars (B := B) hT
  have hsurjId : ∀ {X : CochainComplex (ModuleCat.{u} B) ℤ} (i : ℤ),
      Function.Surjective (((𝟙 X : X ⟶ X).f i).hom) := by
    intro X i y
    exact ⟨y, by simp⟩
  have hsurjIso : ∀ {X Y : CochainComplex (ModuleCat.{u} B) ℤ} (m : X ≅ Y) (i : ℤ),
      Function.Surjective (m.hom.f i).hom := by
    intro X Y m i y
    refine ⟨(m.inv.f i).hom y, ?_⟩
    have h := LinearMap.congr_fun (congrArg (fun φ : Y ⟶ Y => (φ.f i).hom) m.inv_hom_id) y
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h
    exact h
  have H'' : Homotopy (((cochainComplexExtendScalars R B).map b ≫ W.hom) ≫
      (W.inv ≫ (cochainComplexExtendScalars R B).map f ≫ V.hom))
      ((cochainComplexExtendScalars R B).map c ≫ V.hom) := by
    have e : ((cochainComplexExtendScalars R B).map b ≫ W.hom) ≫
        (W.inv ≫ (cochainComplexExtendScalars R B).map f ≫ V.hom) =
        (cochainComplexExtendScalars R B).map (b ≫ f) ≫ V.hom := by
      simp [Functor.map_comp]
    rw [e]
    exact Homotopy.compRight ((ModuleCat.extendScalars (algebraMap R B)).mapHomotopy H) V.hom
  have s1 := hRoof hK' hL' hTB (W.inv ≫ (cochainComplexExtendScalars R B).map f ≫ V.hom)
    inferInstance ((cochainComplexExtendScalars R B).map b ≫ W.hom)
    ((cochainComplexExtendScalars R B).map c ≫ V.hom) hb'₀ hb'₁ hc'₀ hc'₁ H''
  have s2 := hComp hK' hKB hL' W.inv ((cochainComplexExtendScalars R B).map f ≫ V.hom)
  have s3 := hComp hKB hLB hL' ((cochainComplexExtendScalars R B).map f) V.hom
  have sW : Dt hK' hKB W.inv inferInstance =
      (TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k)
          (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower
            (k - 1)).symm.dualMap)).symm := by
    have h := hRoof hK' hKB hKB W.inv inferInstance W.hom (𝟙 _)
      (hsurjIso W 0) (hsurjIso W (-1)) (hsurjId 0) (hsurjId (-1))
      (by rw [W.hom_inv_id])
    rw [h, affineTwoTermDetIso_eq, affineSurjectiveTwoTermDetIso_of_iso hKB hK' W,
      affineSurjectiveTwoTermDetIso_id hKB, LinearEquiv.trans_refl]
  have sV : Dt hLB hL' V.hom inferInstance =
      TensorProduct.congr ((HomologicalComplex.Hom.isoApp V 0).toLinearEquiv.exteriorPower l)
          (((HomologicalComplex.Hom.isoApp V (-1)).toLinearEquiv.exteriorPower
            (l - 1)).symm.dualMap) := by
    have h := hRoof hLB hL' hLB V.hom inferInstance (𝟙 _) V.hom
      (hsurjId 0) (hsurjId (-1)) (hsurjIso V 0) (hsurjIso V (-1))
      (by rw [Category.id_comp])
    rw [h, affineTwoTermDetIso_eq, affineSurjectiveTwoTermDetIso_of_iso hLB hL' V,
      affineSurjectiveTwoTermDetIso_id hLB, LinearEquiv.refl_symm, LinearEquiv.refl_trans]
  have sF : Dt hKB hLB ((cochainComplexExtendScalars R B).map f) inferInstance =
      (affineTwoTermDetSpaceBaseChange hK hKB).symm ≪≫ₗ
        (affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁).baseChange R B ≪≫ₗ
        affineTwoTermDetSpaceBaseChange hL hLB := by
    rw [hRoof hKB hLB hTB ((cochainComplexExtendScalars R B).map f) inferInstance
      ((cochainComplexExtendScalars R B).map b) ((cochainComplexExtendScalars R B).map c)
      (cochainComplex_extendScalars_map_surjective b 0 hb₀)
      (cochainComplex_extendScalars_map_surjective b (-1) hb₁)
      (cochainComplex_extendScalars_map_surjective c 0 hc₀)
      (cochainComplex_extendScalars_map_surjective c (-1) hc₁)
      (by rw [← Functor.map_comp]
          exact (ModuleCat.extendScalars (algebraMap R B)).mapHomotopy H)]
    rw [affineTwoTermDetIso_eq, affineTwoTermDetIso_eq, LinearEquiv.baseChange_trans,
      LinearEquiv.baseChange_symm,
      ← affineSurjectiveTwoTermDetIso_baseChange hT hK b hb₀ hb₁ hTB hKB,
      ← affineSurjectiveTwoTermDetIso_baseChange hT hL c hc₀ hc₁ hTB hLB]
    ext x
    simp
  rw [← s1, s2, s3, sW, sF, sV]
  rfl

/-- Scalar-extended evaluation agrees with the base change of linear maps followed by
the identification `B ⊗[R] R ≅ B`. -/
theorem baseChangeEvaluationEquiv_eq_lidEquivBC_public
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (Y : Type u) [AddCommGroup Y] [Module R Y] [Module.Finite R Y] [Module.Projective R Y]
    (z : B ⊗[R] Dual R Y) (w : B ⊗[R] Y) :
    TauCeti.Module.Dual.baseChangeEvaluationEquiv (R := R) (A := B) (M := Y) z w =
      (lidEquivBC (A := R) (B := B)).hom (Stacks.TwoTermComplex.homBaseChangeEquiv B Y R z w) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul s ξ =>
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t y =>
      rw [TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
        TauCeti.Module.Dual.baseChangeEvaluation_tmul,
        Stacks.TwoTermComplex.homBaseChangeEquiv_tmul, LinearMap.smul_apply,
        LinearMap.baseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, lidEquivBC_hom_tmul]

/-- The base-change identification of two-term determinant spaces, followed by the
exterior powers of the identifications of extended-scalars modules with `B ⊗ M`,
is the determinant base change used for the pullback of the affine determinant
line: distribute, base-change the degree-`0` exterior power, and base-change the
dual of the degree-`-1` exterior power through linear maps and `B ⊗[R] R ≅ B`. -/
theorem affineTwoTermDetSpaceBaseChange_comp_extendScalarsIso
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁) :
    letI := hK.finite₁
    letI := hK.projective₁
    affineTwoTermDetSpaceBaseChange hK hKB ≪≫ₗ
      TensorProduct.congr
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.exteriorPower k₀)
        (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.exteriorPower
          k₁).symm.dualMap) =
    AlgebraTensorModule.distribBaseChange R B (⋀[R]^k₀ ↑(K.X 0))
        (Dual R ↑(⋀[R]^k₁ ↑(K.X (-1)))) ≪≫ₗ
      TensorProduct.congr (exteriorPower.baseChangeEquiv R ↑(K.X 0) B k₀)
        (Stacks.TwoTermComplex.homBaseChangeEquiv B ↑(⋀[R]^k₁ ↑(K.X (-1))) R ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[R] ↑(⋀[R]^k₁ ↑(K.X (-1)))))
            ((lidEquivBC (A := R) (B := B)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁)
            (LinearEquiv.refl B B)) := by
  letI := hK.finite₁
  letI := hK.projective₁
  rw [affineTwoTermDetSpaceBaseChange_eq, LinearEquiv.trans_assoc, ← TensorProduct.congr_trans]
  congr 2
  · rw [LinearEquiv.trans_assoc, ← LinearEquiv.exteriorPower_trans,
      LinearEquiv.symm_trans_self, LinearEquiv.exteriorPower_refl, LinearEquiv.trans_refl]
  · apply LinearEquiv.ext
    intro z
    apply LinearMap.ext
    intro w
    set c := (ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv
    set bce := exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B k₁
    have hw : (bce.trans (c.symm.exteriorPower k₁)).symm ((c.exteriorPower k₁).symm w) =
        bce.symm w := by
      rw [LinearEquiv.symm_trans_apply, (LinearEquiv.exteriorPower_symm c k₁).symm,
        LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    simp only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, Module.Dual.congr_apply_apply,
      LinearEquiv.arrowCongr_apply, LinearEquiv.refl_apply, LinearEquiv.refl_symm]
    rw [hw]
    exact baseChangeEvaluationEquiv_eq_lidEquivBC_public _ z (bce.symm w)

/-- The determinant of a composite of module isomorphisms is the composite of the
determinants. -/
private theorem detCongr_trans {A : Type u} [CommRing A] {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : ModuleCat.{u} A}
    (a₀ : X₀ ≅ Y₀) (a₁ : X₁ ≅ Y₁) (b₀ : Y₀ ≅ Z₀) (b₁ : Y₁ ≅ Z₁) (k₀ k₁ : ℕ) :
    TensorProduct.congr ((a₀ ≪≫ b₀).toLinearEquiv.exteriorPower k₀)
        (((a₁ ≪≫ b₁).toLinearEquiv.exteriorPower k₁).symm.dualMap) =
      TensorProduct.congr (a₀.toLinearEquiv.exteriorPower k₀)
          ((a₁.toLinearEquiv.exteriorPower k₁).symm.dualMap) ≪≫ₗ
        TensorProduct.congr (b₀.toLinearEquiv.exteriorPower k₀)
          ((b₁.toLinearEquiv.exteriorPower k₁).symm.dualMap) := by
  have h₀ : (a₀ ≪≫ b₀).toLinearEquiv = a₀.toLinearEquiv.trans b₀.toLinearEquiv :=
    LinearEquiv.ext fun _ => rfl
  have h₁ : (a₁ ≪≫ b₁).toLinearEquiv = a₁.toLinearEquiv.trans b₁.toLinearEquiv :=
    LinearEquiv.ext fun _ => rfl
  rw [h₀, h₁, LinearEquiv.exteriorPower_trans, LinearEquiv.exteriorPower_trans,
    LinearEquiv.trans_symm, ← LinearEquiv.dualMap_trans, ← TensorProduct.congr_trans]

/-- Pullback form of the base change of the roof determinant. With chain isomorphisms
`W`, `V` whose components are the scalar-extension identifications followed by module
isomorphisms `w`, `v`, the base change of the original determinant comparison,
conjugated by the determinant base changes used for the pullback of affine determinant
lines, is the determinant of `w`, the determinant comparison of the base-changed roof,
and the inverse determinant of `v`. -/
theorem affineTwoTermDetIso_baseChange_pullbackForm
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Nontrivial R] [Nontrivial B]
    {K L T : CochainComplex (ModuleCat.{u} R) ℤ} {k l t₀ t₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k (k - 1))
    (hL : HasTwoTermProjectiveRanks L l (l - 1))
    (hT : HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K) (c : T ⟶ L) (f : K ⟶ L) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c)
    [QuasiIso ((cochainComplexExtendScalars R B).map b)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c)]
    [QuasiIso ((cochainComplexExtendScalars R B).map f)]
    {K' L' : CochainComplex (ModuleCat.{u} B) ℤ}
    (hK' : HasTwoTermProjectiveRanks K' k (k - 1))
    (hL' : HasTwoTermProjectiveRanks L' l (l - 1))
    (W : (cochainComplexExtendScalars R B).obj K ≅ K')
    (V : (cochainComplexExtendScalars R B).obj L ≅ L')
    [QuasiIso ((cochainComplexExtendScalars R B).map b ≫ W.hom)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c ≫ V.hom)]
    (hb'₀ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f 0).hom)
    (hb'₁ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f (-1)).hom)
    (hc'₀ : Function.Surjective (((cochainComplexExtendScalars R B).map c ≫ V.hom).f 0).hom)
    (hc'₁ : Function.Surjective
      (((cochainComplexExtendScalars R B).map c ≫ V.hom).f (-1)).hom)
    (w₀ : ModuleCat.of B (B ⊗[R] K.X 0) ≅ K'.X 0) (w₁ : ModuleCat.of B (B ⊗[R] K.X (-1)) ≅ K'.X (-1))
    (hW₀ : HomologicalComplex.Hom.isoApp W 0 =
      ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0) ≪≫ w₀)
    (hW₁ : HomologicalComplex.Hom.isoApp W (-1) =
      ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1)) ≪≫ w₁)
    (v₀ : ModuleCat.of B (B ⊗[R] L.X 0) ≅ L'.X 0) (v₁ : ModuleCat.of B (B ⊗[R] L.X (-1)) ≅ L'.X (-1))
    (hV₀ : HomologicalComplex.Hom.isoApp V 0 =
      ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X 0) ≪≫ v₀)
    (hV₁ : HomologicalComplex.Hom.isoApp V (-1) =
      ModuleCat.extendScalarsAlgebraMapIso (S := B) (L.X (-1)) ≪≫ v₁) :
    letI := hK.finite₁
    letI := hK.projective₁
    letI := hL.finite₁
    letI := hL.projective₁
    (AlgebraTensorModule.distribBaseChange R B (⋀[R]^k ↑(K.X 0))
        (Dual R ↑(⋀[R]^(k - 1) ↑(K.X (-1)))) ≪≫ₗ
      TensorProduct.congr (exteriorPower.baseChangeEquiv R ↑(K.X 0) B k)
        (Stacks.TwoTermComplex.homBaseChangeEquiv B ↑(⋀[R]^(k - 1) ↑(K.X (-1))) R ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[R] ↑(⋀[R]^(k - 1) ↑(K.X (-1)))))
            ((lidEquivBC (A := R) (B := B)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv R ↑(K.X (-1)) B (k - 1))
            (LinearEquiv.refl B B))).symm ≪≫ₗ
      (affineTwoTermDetIso hK hL hT b c hb₀ hb₁ hc₀ hc₁).baseChange R B ≪≫ₗ
      (AlgebraTensorModule.distribBaseChange R B (⋀[R]^l ↑(L.X 0))
        (Dual R ↑(⋀[R]^(l - 1) ↑(L.X (-1)))) ≪≫ₗ
      TensorProduct.congr (exteriorPower.baseChangeEquiv R ↑(L.X 0) B l)
        (Stacks.TwoTermComplex.homBaseChangeEquiv B ↑(⋀[R]^(l - 1) ↑(L.X (-1))) R ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[R] ↑(⋀[R]^(l - 1) ↑(L.X (-1)))))
            ((lidEquivBC (A := R) (B := B)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv R ↑(L.X (-1)) B (l - 1))
            (LinearEquiv.refl B B))) =
    TensorProduct.congr (w₀.toLinearEquiv.exteriorPower k)
        ((w₁.toLinearEquiv.exteriorPower (k - 1)).symm.dualMap) ≪≫ₗ
      affineTwoTermDetIso hK' hL' (hasTwoTermProjectiveRanks_extendScalars hT)
        ((cochainComplexExtendScalars R B).map b ≫ W.hom)
        ((cochainComplexExtendScalars R B).map c ≫ V.hom) hb'₀ hb'₁ hc'₀ hc'₁ ≪≫ₗ
      (TensorProduct.congr (v₀.toLinearEquiv.exteriorPower l)
        ((v₁.toLinearEquiv.exteriorPower (l - 1)).symm.dualMap)).symm := by
  letI := hK.finite₁
  letI := hK.projective₁
  letI := hL.finite₁
  letI := hL.projective₁
  rw [affineTwoTermDetIso_baseChange_conj hK hL hT b c f hb₀ hb₁ hc₀ hc₁ H hK' hL' W V,
    ← affineTwoTermDetSpaceBaseChange_comp_extendScalarsIso hK
      (hasTwoTermProjectiveRanks_extendScalars hK),
    ← affineTwoTermDetSpaceBaseChange_comp_extendScalarsIso hL
      (hasTwoTermProjectiveRanks_extendScalars hL),
    hW₀, hW₁, hV₀, hV₁, detCongr_trans, detCongr_trans]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

end HodgeAtoms

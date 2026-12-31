module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_cotangent_comparison_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.ses_det_lift_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_det_iso_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.data_leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_det_iso_base_change_roof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_iso_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_det_tilde_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_tilde_pullback_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_tilde_pullback_term_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_comp_theta_base_change_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_comp_theta_base_change_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_tilde_pullback_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_two_term_det_iso_base_change.api
import StacksFrontier.Algebra.Homology.DoubleMapFunctor
import StacksFrontier.AlgebraicGeometry.Quot.PicardForgetTrivializationFibre
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A)
    (LCICurveChart.regular A) (LCICurveChart.conormalRank A)

/-- Tower version of `affineCotangentChain_comp_homotopy`: for a genuine
`K → M → L` tower, the first chain map is given only by its elementwise law
on pure tensors, and no self-base-change map is inserted. -/
private theorem affineCotangentChain_tower_homotopy
    {R K M L : Type u} [CommRing R] [CommRing K] [CommRing M] [CommRing L]
    [Algebra R K] [Algebra R M] [Algebra R L] [Algebra K M] [Algebra K L] [Algebra M L]
    [IsScalarTower R K M] [IsScalarTower R K L] [IsScalarTower R M L] [IsScalarTower K M L]
    (P : Algebra.Extension.{u} R K) (Q : Algebra.Extension.{u} R M)
    (T : Algebra.Extension.{u} R L)
    (φ₁ : P.Hom Q) (φ₂ : Q.Hom T) (φ : P.Hom T) :
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (P.cotangentComplex.baseChange L)
    let dQ := ModuleCat.ofHom (Q.cotangentComplex.baseChange L)
    let dT := ModuleCat.ofHom T.cotangentComplex
    let CP := HomologicalComplex.double dP hRel
    let CQ := HomologicalComplex.double dQ hRel
    let CT := HomologicalComplex.double dT hRel
    ∀ (f₁ : CP ⟶ CQ) (f₂ : CQ ⟶ CT) (f : CP ⟶ CT),
      (∀ (r : L) (x : P.Cotangent),
        ((HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f₁.f (-1) ≫
            (HomologicalComplex.doubleXIso₀ dQ hRel).hom) (r ⊗ₜ[K] x) =
          r ⊗ₜ[M] (Algebra.Extension.Cotangent.map φ₁ x)) →
      (∀ (r : L) (x : P.CotangentSpace),
        ((HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f₁.f (0) ≫
            (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).hom) (r ⊗ₜ[K] x) =
          r ⊗ₜ[M] (Algebra.Extension.CotangentSpace.map φ₁ x)) →
      (HomologicalComplex.doubleXIso₀ dQ hRel).inv ≫ f₂.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dT hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ₂).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₁ dQ hRel (by decide)).inv ≫ f₂.f (0) ≫
          (HomologicalComplex.doubleXIso₁ dT hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ₂).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₀ dP hRel).inv ≫ f.f (-1) ≫
          (HomologicalComplex.doubleXIso₀ dT hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L) →
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).inv ≫ f.f (0) ≫
          (HomologicalComplex.doubleXIso₁ dT hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L) →
      Nonempty (Homotopy (f₁ ≫ f₂) f) := by
  intro hRel dP dQ dT CP CQ CT f₁ f₂ f hf₁₁ hf₁₀ hf₂₁ hf₂₀ hf₁ hf₀
  have transport {X₀ X₁ X₂ Y₀ Y₁ Y₂ : ModuleCat.{u} L}
      (e₀ : X₀ ≅ Y₀) (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
      (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) :
      e₀.inv ≫ a ≫ b ≫ e₂.hom =
        (e₀.inv ≫ a ≫ e₁.hom) ≫ (e₁.inv ≫ b ≫ e₂.hom) := by
    simp [Category.assoc]
  apply affineCotangentComparison_homotopy P T (φ₂.comp φ₁) φ (f₁ ≫ f₂) f
  · simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [transport _ (HomologicalComplex.doubleXIso₀
      (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel) _]
    rw [hf₂₁]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
        have h := congrArg
          (LinearMap.liftBaseChange L (Algebra.Extension.Cotangent.map φ₂)) (hf₁₁ r x)
        simp [LinearMap.liftBaseChange_tmul, Algebra.Extension.Cotangent.map_comp] at h ⊢
        exact h
    | add x y hx hy => simp only [map_add, hx, hy]
  · simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [transport _ (HomologicalComplex.doubleXIso₁
      (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel (by decide)) _]
    rw [hf₂₀]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
        have h := congrArg
          (LinearMap.liftBaseChange L (Algebra.Extension.CotangentSpace.map φ₂)) (hf₁₀ r x)
        simp [LinearMap.liftBaseChange_tmul, Algebra.Extension.CotangentSpace.map_comp] at h ⊢
        exact h
    | add x y hx hy => simp only [map_add, hx, hy]
  · exact hf₁
  · exact hf₀


/-- Extension of scalars of a two-term complex, followed by module isomorphisms
making the square commute, is isomorphic to the target double complex. -/
private noncomputable def extendScalars_double_iso {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {X₀ X₁ : ModuleCat.{u} R} {Y₀ Y₁ : ModuleCat.{u} B}
    (δ : X₀ ⟶ X₁) (δ' : Y₀ ⟶ Y₁)
    (e₀ : (ModuleCat.extendScalars (algebraMap R B)).obj X₀ ≅ Y₀)
    (e₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₁ ≅ Y₁)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (w : (ModuleCat.extendScalars (algebraMap R B)).map δ ≫ e₁.hom = e₀.hom ≫ δ') :
    (cochainComplexExtendScalars R B).obj (HomologicalComplex.double δ hRel) ≅
      HomologicalComplex.double δ' hRel := by
  have hne : (-1 : ℤ) ≠ 0 := by decide
  have := Stacks.HomologicalComplex.isIso_doubleSquareHom ((ModuleCat.extendScalars (algebraMap R B)).map δ) hRel hne δ' e₀ e₁ w
  exact (Stacks.HomologicalComplex.doubleMapFunctorIso
    (ModuleCat.extendScalars (algebraMap R B)) δ hRel hne).symm ≪≫
    asIso (Stacks.HomologicalComplex.doubleSquareHom ((ModuleCat.extendScalars (algebraMap R B)).map δ) hRel hne δ' e₀ e₁ w)

/-- The determinant congruence of the identity complex isomorphism is the identity. -/
private theorem detCongr_refl_aux {B : Type u} [CommRing B]
    {X : CochainComplex (ModuleCat.{u} B) ℤ} {k₀ k₁ : ℕ} :
    TensorProduct.congr ((HomologicalComplex.Hom.isoApp (Iso.refl X) 0).toLinearEquiv.exteriorPower k₀)
        (((HomologicalComplex.Hom.isoApp (Iso.refl X) (-1)).toLinearEquiv.exteriorPower
          k₁).symm.dualMap) =
      LinearEquiv.refl B _ := by
  have hrefl : ∀ i : ℤ, (HomologicalComplex.Hom.isoApp (Iso.refl X) i).toLinearEquiv =
      LinearEquiv.refl B (X.X i) := by
    intro i
    ext x
    simp
  rw [hrefl 0, hrefl (-1), LinearEquiv.exteriorPower_refl, LinearEquiv.exteriorPower_refl,
    LinearEquiv.refl_symm, LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl]

/-- Solving a determinant conjugation equation for the base-changed determinant. -/
private theorem baseChange_eq_of_detConj {B : Type u} [CommRing B]
    {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : Type u} [AddCommGroup Y₀] [Module B Y₀] [AddCommGroup Y₁] [Module B Y₁]
    [AddCommGroup Z₀] [Module B Z₀] [AddCommGroup Z₁] [Module B Z₁] [AddCommGroup W₀] [Module B W₀]
    [AddCommGroup W₁] [Module B W₁]
    (congrW : Y₀ ≃ₗ[B] Z₀) (φK : W₀ ≃ₗ[B] Y₀) (base : W₀ ≃ₗ[B] W₁)
    (φL : W₁ ≃ₗ[B] Y₁) (congrV : Y₁ ≃ₗ[B] Z₁) (e : Z₀ ≃ₗ[B] Z₁)
    (h : e = congrW.symm ≪≫ₗ φK.symm ≪≫ₗ base ≪≫ₗ φL ≪≫ₗ congrV) :
    base = φK ≪≫ₗ congrW ≪≫ₗ e ≪≫ₗ congrV.symm ≪≫ₗ φL.symm := by
  ext x
  rw [h]
  simp

/-- Base change of a roof determinant isomorphism, conjugated by the determinant
congruence of `W` and the determinant-space base changes (the `V` identity case of
`affineTwoTermDetIso_baseChange_conj`, solved for the base change). -/
private theorem detIso_baseChange_roof {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Nontrivial R] [Nontrivial B]
    {K₁ K₂ T : CochainComplex (ModuleCat.{u} R) ℤ} {K₁' : CochainComplex (ModuleCat.{u} B) ℤ}
    {k l t₀ t₁ : ℕ}
    (hK₁ : HasTwoTermProjectiveRanks K₁ k (k - 1)) (hK₂ : HasTwoTermProjectiveRanks K₂ l (l - 1))
    (hT : HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K₁) (c : T ⟶ K₂) (f : K₁ ⟶ K₂) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c)
    [QuasiIso ((cochainComplexExtendScalars R B).map b)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c)]
    [QuasiIso ((cochainComplexExtendScalars R B).map f)]
    (hK₁' : HasTwoTermProjectiveRanks K₁' k (k - 1))
    (hK₂' : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K₂) l (l - 1))
    (W : (cochainComplexExtendScalars R B).obj K₁ ≅ K₁')
    [QuasiIso ((cochainComplexExtendScalars R B).map b ≫ W.hom)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom)]
    (hb'₀ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f 0).hom)
    (hb'₁ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f (-1)).hom)
    (hc'₀ : Function.Surjective
      (((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom).f 0).hom)
    (hc'₁ : Function.Surjective
      (((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom).f (-1)).hom)
    (eU : (((⋀[B]^k (K₁'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(k - 1) (K₁'.X (-1)))) ≃ₗ[B] B ⊗[R] (((⋀[R]^k (K₁.X 0)) ⊗[R] Module.Dual R (⋀[R]^(k - 1) (K₁.X (-1)))))))
    (heU : eU = (TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k)
        (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower
          (k - 1)).symm.dualMap)).symm ≪≫ₗ
      (affineTwoTermDetSpaceBaseChange hK₁ (hasTwoTermProjectiveRanks_extendScalars hK₁)).symm) :
    (affineTwoTermDetIso hK₁ hK₂ hT b c hb₀ hb₁ hc₀ hc₁).baseChange R B =
      eU.symm ≪≫ₗ
      affineTwoTermDetIso hK₁' hK₂' (hasTwoTermProjectiveRanks_extendScalars hT)
        ((cochainComplexExtendScalars R B).map b ≫ W.hom)
        ((cochainComplexExtendScalars R B).map c) hb'₀ hb'₁ hc'₀ hc'₁ ≪≫ₗ
      (affineTwoTermDetSpaceBaseChange hK₂ (hasTwoTermProjectiveRanks_extendScalars hK₂)).symm := by
  have hconj := affineTwoTermDetIso_baseChange_conj hK₁ hK₂ hT b c f hb₀ hb₁ hc₀ hc₁ H
    hK₁' hK₂' W (Iso.refl _) hb'₀ hb'₁ hc'₀ hc'₁
  rw [detCongr_refl_aux] at hconj
  simp only [Iso.refl_hom, Category.comp_id] at hconj
  rw [heU, hconj]
  ext x
  simp only [LinearEquiv.trans_apply, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]

/-- Assembly of the base-changed determinant isomorphism along `Spec` of an algebra
map, from the base-changed determinant identity. -/
private theorem detIso_tower_hdetT_aux {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {N₁ N₂ : Type u} [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
    (eM : N₁ ≃ₗ[A] N₂)
    {Z₁ Z₂ : Type u} [AddCommGroup Z₁] [Module B Z₁] [AddCommGroup Z₂] [Module B Z₂]
    (eU : Z₁ ≃ₗ[B] B ⊗[A] N₁) (eL : Z₁ ≃ₗ[B] Z₂) (φQ : B ⊗[A] N₂ ≃ₗ[B] Z₂)
    (hbase : eM.baseChange A B = eU.symm ≪≫ₗ eL ≪≫ₗ φQ.symm) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        ((tilde.functor (CommRingCat.of A)).mapIso eM.toModuleIso) =
      ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app (ModuleCat.of A N₁)) ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) (ModuleCat.of A N₁)) ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso (eU.symm ≪≫ₗ eL ≪≫ₗ φQ.symm).toModuleIso ≪≫
        ((tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) (ModuleCat.of A N₂))).symm ≪≫
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app (ModuleCat.of A N₂)).symm := by
  rw [hpulldet1gen (ModuleCat.of A N₁) (ModuleCat.of A N₂) eM.toModuleIso,
    extendScalars_mapIso_baseChange (ModuleCat.of A N₁) (ModuleCat.of A N₂) eM]
  have hmid : (tilde.functor (CommRingCat.of B)).mapIso (eM.baseChange A B).toModuleIso =
      (tilde.functor (CommRingCat.of B)).mapIso (eU.symm ≪≫ₗ eL ≪≫ₗ φQ.symm).toModuleIso := by
    rw [hbase]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, hmid, Iso.trans_assoc]

/-- Degree `0` homogeneous component of `extendScalars_double_iso` at `-1`. -/
private theorem extendScalars_double_iso_hom_f_neg1 {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {X₀ X₁ : ModuleCat.{u} R} {Y₀ Y₁ : ModuleCat.{u} B}
    (δ : X₀ ⟶ X₁) (δ' : Y₀ ⟶ Y₁)
    (e₀ : (ModuleCat.extendScalars (algebraMap R B)).obj X₀ ≅ Y₀)
    (e₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₁ ≅ Y₁)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (w : (ModuleCat.extendScalars (algebraMap R B)).map δ ≫ e₁.hom = e₀.hom ≫ δ') :
    (extendScalars_double_iso δ δ' e₀ e₁ hRel w).hom.f (-1) =
      (ModuleCat.extendScalars (algebraMap R B)).map
        (HomologicalComplex.doubleXIso₀ δ hRel).hom ≫
      e₀.hom ≫ (HomologicalComplex.doubleXIso₀ δ' hRel).inv := by
  simp only [extendScalars_double_iso, Iso.trans_hom, HomologicalComplex.comp_f,
    Stacks.HomologicalComplex.doubleMapFunctorIso, Stacks.HomologicalComplex.doubleMapFunctorHom,
    Stacks.HomologicalComplex.doubleSquareHom, HomologicalComplex.mkHomFromDouble_f₀, asIso_hom]
  simp [Category.assoc, ← CategoryTheory.Functor.map_inv]

/-- Degree `0` component of `extendScalars_double_iso` at `0`. -/
private theorem extendScalars_double_iso_hom_f_zero {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {X₀ X₁ : ModuleCat.{u} R} {Y₀ Y₁ : ModuleCat.{u} B}
    (δ : X₀ ⟶ X₁) (δ' : Y₀ ⟶ Y₁)
    (e₀ : (ModuleCat.extendScalars (algebraMap R B)).obj X₀ ≅ Y₀)
    (e₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₁ ≅ Y₁)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (w : (ModuleCat.extendScalars (algebraMap R B)).map δ ≫ e₁.hom = e₀.hom ≫ δ') :
    (extendScalars_double_iso δ δ' e₀ e₁ hRel w).hom.f 0 =
      (ModuleCat.extendScalars (algebraMap R B)).map
        (HomologicalComplex.doubleXIso₁ δ hRel (by decide)).hom ≫
      e₁.hom ≫ (HomologicalComplex.doubleXIso₁ δ' hRel (by decide)).inv := by
  simp only [extendScalars_double_iso, Iso.trans_hom, HomologicalComplex.comp_f,
    Stacks.HomologicalComplex.doubleMapFunctorIso, Stacks.HomologicalComplex.doubleMapFunctorHom,
    Stacks.HomologicalComplex.doubleSquareHom, HomologicalComplex.mkHomFromDouble_f₁, asIso_hom]
  simp [Category.assoc, ← CategoryTheory.Functor.map_inv]

/-- Inverse component of `extendScalars_double_iso` at `-1`. -/
private theorem extendScalars_double_iso_inv_f_neg1 {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {X₀ X₁ : ModuleCat.{u} R} {Y₀ Y₁ : ModuleCat.{u} B}
    (δ : X₀ ⟶ X₁) (δ' : Y₀ ⟶ Y₁)
    (e₀ : (ModuleCat.extendScalars (algebraMap R B)).obj X₀ ≅ Y₀)
    (e₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₁ ≅ Y₁)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (w : (ModuleCat.extendScalars (algebraMap R B)).map δ ≫ e₁.hom = e₀.hom ≫ δ') :
    (extendScalars_double_iso δ δ' e₀ e₁ hRel w).inv.f (-1) =
      (HomologicalComplex.doubleXIso₀ δ' hRel).hom ≫ e₀.inv ≫
      (ModuleCat.extendScalars (algebraMap R B)).map
        (HomologicalComplex.doubleXIso₀ δ hRel).inv := by
  rw [← HomologicalComplex.Hom.isoApp_inv, ← CategoryTheory.IsIso.Iso.inv_hom]
  refine CategoryTheory.IsIso.inv_eq_of_hom_inv_id (f :=
    (HomologicalComplex.Hom.isoApp (extendScalars_double_iso δ δ' e₀ e₁ hRel w) (-1)).hom) ?_
  have hmid2 : e₀.hom ≫ e₀.inv = 𝟙 _ := Iso.hom_inv_id _
  calc (HomologicalComplex.Hom.isoApp (extendScalars_double_iso δ δ' e₀ e₁ hRel w) (-1)).hom ≫
        ((HomologicalComplex.doubleXIso₀ δ' hRel).hom ≫ e₀.inv ≫
        (ModuleCat.extendScalars (algebraMap R B)).map
          (HomologicalComplex.doubleXIso₀ δ hRel).inv)
      = (ModuleCat.extendScalars (algebraMap R B)).map
          (HomologicalComplex.doubleXIso₀ δ hRel).hom ≫
        (e₀.hom ≫ e₀.inv) ≫
        (ModuleCat.extendScalars (algebraMap R B)).map
          (HomologicalComplex.doubleXIso₀ δ hRel).inv := by
        rw [HomologicalComplex.Hom.isoApp_hom, extendScalars_double_iso_hom_f_neg1]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_inv,
          CategoryTheory.IsIso.Iso.inv_inv]
    _ = 𝟙 _ := by rw [hmid2, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

/-- Inverse component of `extendScalars_double_iso` at `0`. -/
private theorem extendScalars_double_iso_inv_f_zero {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {X₀ X₁ : ModuleCat.{u} R} {Y₀ Y₁ : ModuleCat.{u} B}
    (δ : X₀ ⟶ X₁) (δ' : Y₀ ⟶ Y₁)
    (e₀ : (ModuleCat.extendScalars (algebraMap R B)).obj X₀ ≅ Y₀)
    (e₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₁ ≅ Y₁)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (w : (ModuleCat.extendScalars (algebraMap R B)).map δ ≫ e₁.hom = e₀.hom ≫ δ') :
    (extendScalars_double_iso δ δ' e₀ e₁ hRel w).inv.f 0 =
      (HomologicalComplex.doubleXIso₁ δ' hRel (by decide)).hom ≫ e₁.inv ≫
      (ModuleCat.extendScalars (algebraMap R B)).map
        (HomologicalComplex.doubleXIso₁ δ hRel (by decide)).inv := by
  rw [← HomologicalComplex.Hom.isoApp_inv, ← CategoryTheory.IsIso.Iso.inv_hom]
  refine CategoryTheory.IsIso.inv_eq_of_hom_inv_id (f :=
    (HomologicalComplex.Hom.isoApp (extendScalars_double_iso δ δ' e₀ e₁ hRel w) 0).hom) ?_
  have hmid2 : e₁.hom ≫ e₁.inv = 𝟙 _ := Iso.hom_inv_id _
  calc (HomologicalComplex.Hom.isoApp (extendScalars_double_iso δ δ' e₀ e₁ hRel w) 0).hom ≫
        ((HomologicalComplex.doubleXIso₁ δ' hRel (by decide)).hom ≫ e₁.inv ≫
        (ModuleCat.extendScalars (algebraMap R B)).map
          (HomologicalComplex.doubleXIso₁ δ hRel (by decide)).inv)
      = (ModuleCat.extendScalars (algebraMap R B)).map
          (HomologicalComplex.doubleXIso₁ δ hRel (by decide)).hom ≫
        (e₁.hom ≫ e₁.inv) ≫
        (ModuleCat.extendScalars (algebraMap R B)).map
          (HomologicalComplex.doubleXIso₁ δ hRel (by decide)).inv := by
        rw [HomologicalComplex.Hom.isoApp_hom, extendScalars_double_iso_hom_f_zero]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_inv,
          CategoryTheory.IsIso.Iso.inv_inv]
    _ = 𝟙 _ := by rw [hmid2, Category.id_comp, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

/-- Composite component of two `extendScalars_double_iso` isomorphisms at `-1`,
given the comparison law for the middle map. -/
private theorem extendScalars_double_comp_f_neg1 {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {X₀ X₁ X₂ X₃ : ModuleCat.{u} R} {Y₀ Y₁ Y₂ Y₃ : ModuleCat.{u} B}
    (δ₁ : X₀ ⟶ X₁) (δ₂ : X₂ ⟶ X₃) (δ₁' : Y₀ ⟶ Y₁) (δ₂' : Y₂ ⟶ Y₃)
    (e₀₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₀ ≅ Y₀)
    (e₁₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₁ ≅ Y₁)
    (e₀₂ : (ModuleCat.extendScalars (algebraMap R B)).obj X₂ ≅ Y₂)
    (e₁₂ : (ModuleCat.extendScalars (algebraMap R B)).obj X₃ ≅ Y₃)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (w₁ : (ModuleCat.extendScalars (algebraMap R B)).map δ₁ ≫ e₁₁.hom = e₀₁.hom ≫ δ₁')
    (w₂ : (ModuleCat.extendScalars (algebraMap R B)).map δ₂ ≫ e₁₂.hom = e₀₂.hom ≫ δ₂')
    (f : HomologicalComplex.double δ₁ hRel ⟶ HomologicalComplex.double δ₂ hRel)
    (ψ : X₀ ⟶ X₂)
    (hf : (HomologicalComplex.doubleXIso₀ δ₁ hRel).inv ≫ f.f (-1) ≫
      (HomologicalComplex.doubleXIso₀ δ₂ hRel).hom = ψ) :
    (HomologicalComplex.doubleXIso₀ δ₁' hRel).inv ≫
        (((extendScalars_double_iso δ₁ δ₁' e₀₁ e₁₁ hRel w₁).inv ≫
          (cochainComplexExtendScalars R B).map f) ≫
          (extendScalars_double_iso δ₂ δ₂' e₀₂ e₁₂ hRel w₂).hom).f (-1) ≫
        (HomologicalComplex.doubleXIso₀ δ₂' hRel).hom =
      e₀₁.inv ≫ (ModuleCat.extendScalars (algebraMap R B)).map ψ ≫ e₀₂.hom := by
  have hmid : (ModuleCat.extendScalars (algebraMap R B)).map
        (HomologicalComplex.doubleXIso₀ δ₁ hRel).inv ≫
      (ModuleCat.extendScalars (algebraMap R B)).map (f.f (-1)) ≫
      (ModuleCat.extendScalars (algebraMap R B)).map
        (HomologicalComplex.doubleXIso₀ δ₂ hRel).hom =
    (ModuleCat.extendScalars (algebraMap R B)).map ψ := by
    rw [← Functor.map_comp, ← Functor.map_comp, hf]
  calc (HomologicalComplex.doubleXIso₀ δ₁' hRel).inv ≫
        (((extendScalars_double_iso δ₁ δ₁' e₀₁ e₁₁ hRel w₁).inv ≫
          (cochainComplexExtendScalars R B).map f) ≫
          (extendScalars_double_iso δ₂ δ₂' e₀₂ e₁₂ hRel w₂).hom).f (-1) ≫
        (HomologicalComplex.doubleXIso₀ δ₂' hRel).hom
      = e₀₁.inv ≫ ((ModuleCat.extendScalars (algebraMap R B)).map
            (HomologicalComplex.doubleXIso₀ δ₁ hRel).inv ≫
          (ModuleCat.extendScalars (algebraMap R B)).map (f.f (-1)) ≫
          (ModuleCat.extendScalars (algebraMap R B)).map
            (HomologicalComplex.doubleXIso₀ δ₂ hRel).hom) ≫ e₀₂.hom := by
        simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
          extendScalars_double_iso_inv_f_neg1, extendScalars_double_iso_hom_f_neg1]
        simp [Category.assoc]
    _ = e₀₁.inv ≫ (ModuleCat.extendScalars (algebraMap R B)).map ψ ≫ e₀₂.hom := by
        rw [hmid]

/-- Composite component of two `extendScalars_double_iso` isomorphisms at `0`,
given the comparison law for the middle map. -/
private theorem extendScalars_double_comp_f_zero {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {X₀ X₁ X₂ X₃ : ModuleCat.{u} R} {Y₀ Y₁ Y₂ Y₃ : ModuleCat.{u} B}
    (δ₁ : X₀ ⟶ X₁) (δ₂ : X₂ ⟶ X₃) (δ₁' : Y₀ ⟶ Y₁) (δ₂' : Y₂ ⟶ Y₃)
    (e₀₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₀ ≅ Y₀)
    (e₁₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₁ ≅ Y₁)
    (e₀₂ : (ModuleCat.extendScalars (algebraMap R B)).obj X₂ ≅ Y₂)
    (e₁₂ : (ModuleCat.extendScalars (algebraMap R B)).obj X₃ ≅ Y₃)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (w₁ : (ModuleCat.extendScalars (algebraMap R B)).map δ₁ ≫ e₁₁.hom = e₀₁.hom ≫ δ₁')
    (w₂ : (ModuleCat.extendScalars (algebraMap R B)).map δ₂ ≫ e₁₂.hom = e₀₂.hom ≫ δ₂')
    (f : HomologicalComplex.double δ₁ hRel ⟶ HomologicalComplex.double δ₂ hRel)
    (ψ : X₁ ⟶ X₃)
    (hf : (HomologicalComplex.doubleXIso₁ δ₁ hRel (by decide)).inv ≫ f.f 0 ≫
      (HomologicalComplex.doubleXIso₁ δ₂ hRel (by decide)).hom = ψ) :
    (HomologicalComplex.doubleXIso₁ δ₁' hRel (by decide)).inv ≫
        (((extendScalars_double_iso δ₁ δ₁' e₀₁ e₁₁ hRel w₁).inv ≫
          (cochainComplexExtendScalars R B).map f) ≫
          (extendScalars_double_iso δ₂ δ₂' e₀₂ e₁₂ hRel w₂).hom).f 0 ≫
        (HomologicalComplex.doubleXIso₁ δ₂' hRel (by decide)).hom =
      e₁₁.inv ≫ (ModuleCat.extendScalars (algebraMap R B)).map ψ ≫ e₁₂.hom := by
  have hmid : (ModuleCat.extendScalars (algebraMap R B)).map
        (HomologicalComplex.doubleXIso₁ δ₁ hRel (by decide)).inv ≫
      (ModuleCat.extendScalars (algebraMap R B)).map (f.f 0) ≫
      (ModuleCat.extendScalars (algebraMap R B)).map
        (HomologicalComplex.doubleXIso₁ δ₂ hRel (by decide)).hom =
    (ModuleCat.extendScalars (algebraMap R B)).map ψ := by
    rw [← Functor.map_comp, ← Functor.map_comp, hf]
  calc (HomologicalComplex.doubleXIso₁ δ₁' hRel (by decide)).inv ≫
        (((extendScalars_double_iso δ₁ δ₁' e₀₁ e₁₁ hRel w₁).inv ≫
          (cochainComplexExtendScalars R B).map f) ≫
          (extendScalars_double_iso δ₂ δ₂' e₀₂ e₁₂ hRel w₂).hom).f 0 ≫
        (HomologicalComplex.doubleXIso₁ δ₂' hRel (by decide)).hom
      = e₁₁.inv ≫ ((ModuleCat.extendScalars (algebraMap R B)).map
            (HomologicalComplex.doubleXIso₁ δ₁ hRel (by decide)).inv ≫
          (ModuleCat.extendScalars (algebraMap R B)).map (f.f 0) ≫
          (ModuleCat.extendScalars (algebraMap R B)).map
            (HomologicalComplex.doubleXIso₁ δ₂ hRel (by decide)).hom) ≫ e₁₂.hom := by
        simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
          extendScalars_double_iso_inv_f_zero, extendScalars_double_iso_hom_f_zero]
        simp [Category.assoc]
    _ = e₁₁.inv ≫ (ModuleCat.extendScalars (algebraMap R B)).map ψ ≫ e₁₂.hom := by
        rw [hmid]

/-- The tower homotopy for the base-changed first comparison map, from the
comparison laws of the three maps and the double-isomorphism identifications. -/
private theorem tower_homotopy_aux {R K M L : Type u} [CommRing R] [CommRing K] [CommRing M]
    [CommRing L] [Algebra R K] [Algebra R M] [Algebra R L] [Algebra K M] [Algebra K L] [Algebra M L]
    [IsScalarTower R K M] [IsScalarTower R K L] [IsScalarTower R M L] [IsScalarTower K M L]
    (P : Algebra.Extension.{u} R K) (Q : Algebra.Extension.{u} R M) (T : Algebra.Extension.{u} R L)
    (φ₁ : P.Hom Q) (φ₂ : Q.Hom T) (φ : P.Hom T)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (ηP : (cochainComplexExtendScalars M L).obj
        (HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange M)) hRel) ≅
      HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange L)) hRel)
    (ηQ : (cochainComplexExtendScalars M L).obj
        (HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hRel) ≅
      HomologicalComplex.double (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel)
    (w₁ : (ModuleCat.extendScalars (algebraMap M L)).map
        (ModuleCat.ofHom (P.cotangentComplex.baseChange M)) ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso).hom ≫
        ModuleCat.ofHom (P.cotangentComplex.baseChange L))
    (w₂ : (ModuleCat.extendScalars (algebraMap M L)).map
        (ModuleCat.ofHom Q.cotangentComplex) ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _).hom ≫
        ModuleCat.ofHom (Q.cotangentComplex.baseChange L))
    (hηPdef : ηP = extendScalars_double_iso
      (ModuleCat.ofHom (P.cotangentComplex.baseChange M))
      (ModuleCat.ofHom (P.cotangentComplex.baseChange L))
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso)
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso)
      hRel w₁)
    (hηQdef : ηQ = extendScalars_double_iso
      (ModuleCat.ofHom Q.cotangentComplex)
      (ModuleCat.ofHom (Q.cotangentComplex.baseChange L))
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _)
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _)
      hRel w₂)
    (f₁ : HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange M)) hRel ⟶
      HomologicalComplex.double (ModuleCat.ofHom Q.cotangentComplex) hRel)
    (f₂ : HomologicalComplex.double (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel ⟶
      HomologicalComplex.double (ModuleCat.ofHom T.cotangentComplex) hRel)
    (f : HomologicalComplex.double (ModuleCat.ofHom (P.cotangentComplex.baseChange L)) hRel ⟶
      HomologicalComplex.double (ModuleCat.ofHom T.cotangentComplex) hRel)
    (hf₁ : (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (P.cotangentComplex.baseChange M)) hRel).inv ≫
        f₁.f (-1) ≫ (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom Q.cotangentComplex) hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ₁).liftBaseChange M) ∧
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (P.cotangentComplex.baseChange M)) hRel (by decide)).inv ≫
        f₁.f 0 ≫ (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom Q.cotangentComplex) hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ₁).liftBaseChange M))
    (hf₂ : (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel).inv ≫
        f₂.f (-1) ≫ (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.cotangentComplex) hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ₂).liftBaseChange L) ∧
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel (by decide)).inv ≫
        f₂.f 0 ≫ (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.cotangentComplex) hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ₂).liftBaseChange L))
    (hf : (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (P.cotangentComplex.baseChange L)) hRel).inv ≫
        f.f (-1) ≫ (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.cotangentComplex) hRel).hom =
        ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ).liftBaseChange L) ∧
      (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (P.cotangentComplex.baseChange L)) hRel (by decide)).inv ≫
        f.f 0 ≫ (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.cotangentComplex) hRel (by decide)).hom =
        ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ).liftBaseChange L)) :
    Nonempty (Homotopy
      (((ηP.inv ≫ (cochainComplexExtendScalars M L).map f₁) ≫ ηQ.hom) ≫ f₂) f) := by
  have hEqL1 : (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (P.cotangentComplex.baseChange L)) hRel).inv ≫
        (((ηP.inv ≫ (cochainComplexExtendScalars M L).map f₁) ≫ ηQ.hom)).f (-1) ≫
        (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso).inv ≫
      (ModuleCat.extendScalars (algebraMap M L)).map
        (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ₁).liftBaseChange M)) ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _).hom := by
    rw [hηPdef, hηQdef]
    exact extendScalars_double_comp_f_neg1 _ _ _ _ _ _ _ _ _ _ _ _ _ hf₁.1
  have hEqL0 : (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (P.cotangentComplex.baseChange L)) hRel (by decide)).inv ≫
        (((ηP.inv ≫ (cochainComplexExtendScalars M L).map f₁) ≫ ηQ.hom)).f 0 ≫
        (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel (by decide)).hom =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso).inv ≫
      (ModuleCat.extendScalars (algebraMap M L)).map
        (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ₁).liftBaseChange M)) ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _).hom := by
    rw [hηPdef, hηQdef]
    exact extendScalars_double_comp_f_zero _ _ _ _ _ _ _ _ _ _ _ _ _ hf₁.2
  have hL1 : ∀ (r : L) (x : P.Cotangent),
      ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (P.cotangentComplex.baseChange L)) hRel).inv ≫
        (((ηP.inv ≫ (cochainComplexExtendScalars M L).map f₁) ≫ ηQ.hom)).f (-1) ≫
        (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel).hom)
        (r ⊗ₜ[K] x) =
        r ⊗ₜ[M] (Algebra.Extension.Cotangent.map φ₁ x) := by
    intro r x
    have hmap : ∀ {X Y : ModuleCat.{u} M} (ψ : X ⟶ Y) (s : L) (y : X),
        ((ModuleCat.extendScalars (algebraMap M L)).map ψ).hom (s ⊗ₜ[M] y) =
          (s ⊗ₜ[M] (ψ.hom y) : ↑((ModuleCat.extendScalars (algebraMap M L)).obj Y)) :=
      fun ψ s y => ModuleCat.ExtendScalars.map_tmul (algebraMap M L) ψ s y
    have hinvP : ((ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M (M ⊗[K] P.Cotangent)) ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L P.Cotangent).toModuleIso).inv).hom
          (r ⊗ₜ[K] x) =
        (r ⊗ₜ[M] (1 ⊗ₜ[K] x) : ↑((ModuleCat.extendScalars (algebraMap M L)).obj
          (ModuleCat.of M (M ⊗[K] P.Cotangent)))) := by
      simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
        LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
      exact ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ r _
    have hhom : ((ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M Q.Cotangent)).hom).hom
          (r ⊗ₜ[M] (Algebra.Extension.Cotangent.map φ₁ x)) =
        r ⊗ₜ[M] (Algebra.Extension.Cotangent.map φ₁ x) :=
      ModuleCat.extendScalarsAlgebraMapIso_hom_tmul _ r _
    rw [hEqL1]
    show (ModuleCat.Hom.hom (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M Q.Cotangent)).hom)
        ((ModuleCat.Hom.hom ((ModuleCat.extendScalars (algebraMap M L)).map
            (ModuleCat.ofHom ((Algebra.Extension.Cotangent.map φ₁).liftBaseChange M))))
          ((ModuleCat.Hom.hom ((ModuleCat.extendScalarsAlgebraMapIso (S := L)
              (ModuleCat.of M (M ⊗[K] P.Cotangent)) ≪≫
            (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L P.Cotangent).toModuleIso).inv))
            (r ⊗ₜ[K] x))) =
      r ⊗ₜ[M] (Algebra.Extension.Cotangent.map φ₁ x)
    simp only [hinvP, hmap, ModuleCat.hom_ofHom, LinearMap.liftBaseChange_tmul, one_smul, hhom]
  have hL0 : ∀ (r : L) (x : P.CotangentSpace),
      ((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (P.cotangentComplex.baseChange L)) hRel (by decide)).inv ≫
        (((ηP.inv ≫ (cochainComplexExtendScalars M L).map f₁) ≫ ηQ.hom)).f 0 ≫
        (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (Q.cotangentComplex.baseChange L)) hRel (by decide)).hom)
        (r ⊗ₜ[K] x) =
        r ⊗ₜ[M] (Algebra.Extension.CotangentSpace.map φ₁ x) := by
    intro r x
    have hmap : ∀ {X Y : ModuleCat.{u} M} (ψ : X ⟶ Y) (s : L) (y : X),
        ((ModuleCat.extendScalars (algebraMap M L)).map ψ).hom (s ⊗ₜ[M] y) =
          (s ⊗ₜ[M] (ψ.hom y) : ↑((ModuleCat.extendScalars (algebraMap M L)).obj Y)) :=
      fun ψ s y => ModuleCat.ExtendScalars.map_tmul (algebraMap M L) ψ s y
    have hinvP : ((ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M (M ⊗[K] P.CotangentSpace)) ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L P.CotangentSpace).toModuleIso).inv).hom
          (r ⊗ₜ[K] x) =
        (r ⊗ₜ[M] (1 ⊗ₜ[K] x) : ↑((ModuleCat.extendScalars (algebraMap M L)).obj
          (ModuleCat.of M (M ⊗[K] P.CotangentSpace)))) := by
      simp only [Iso.trans_inv, ModuleCat.hom_comp, LinearMap.comp_apply,
        LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
      exact ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ r _
    have hhom : ((ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M Q.CotangentSpace)).hom).hom
          (r ⊗ₜ[M] (Algebra.Extension.CotangentSpace.map φ₁ x)) =
        r ⊗ₜ[M] (Algebra.Extension.CotangentSpace.map φ₁ x) :=
      ModuleCat.extendScalarsAlgebraMapIso_hom_tmul _ r _
    rw [hEqL0]
    show (ModuleCat.Hom.hom (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M Q.CotangentSpace)).hom)
        ((ModuleCat.Hom.hom ((ModuleCat.extendScalars (algebraMap M L)).map
            (ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map φ₁).liftBaseChange M))))
          ((ModuleCat.Hom.hom ((ModuleCat.extendScalarsAlgebraMapIso (S := L)
              (ModuleCat.of M (M ⊗[K] P.CotangentSpace)) ≪≫
            (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L P.CotangentSpace).toModuleIso).inv))
            (r ⊗ₜ[K] x))) =
      r ⊗ₜ[M] (Algebra.Extension.CotangentSpace.map φ₁ x)
    simp only [hinvP, hmap, ModuleCat.hom_ofHom, LinearMap.liftBaseChange_tmul, one_smul, hhom]
  exact affineCotangentChain_tower_homotopy P Q T φ₁ φ₂ φ
    (((ηP.inv ≫ (cochainComplexExtendScalars M L).map f₁) ≫ ηQ.hom)) f₂ f
    hL1 hL0 hf₂.1 hf₂.2 hf.1 hf.2

/-- The commuting square for extension of scalars of a base-changed map along a
tower, through the cancellation identifications. -/
private theorem extendScalars_square_tower {K M L : Type u} [CommRing K] [CommRing M] [CommRing L]
    [Algebra K M] [Algebra K L] [Algebra M L] [IsScalarTower K M L]
    {X₀ X₁ : ModuleCat.{u} K} (δ : X₀ ⟶ X₁) :
    (ModuleCat.extendScalars (algebraMap M L)).map (ModuleCat.ofHom (δ.hom.baseChange M)) ≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L X₁).toModuleIso).hom =
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L X₀).toModuleIso).hom ≫
      ModuleCat.ofHom (δ.hom.baseChange L) := by
  have key : (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L X₁).toLinearMap ∘ₗ
        LinearMap.baseChange L (LinearMap.baseChange M δ.hom) =
      LinearMap.baseChange L δ.hom ∘ₗ
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L X₀).toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul l y =>
        induction y using TensorProduct.inductionOn with
        | tmul m x =>
            simp [LinearMap.baseChange_tmul,
              TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  simp only [Iso.trans_hom, ← Category.assoc,
    ModuleCat.extendScalarsAlgebraMapIso_hom_naturality]
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearEquiv.toModuleIso_hom,
    LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ (ModuleCat.extendScalarsAlgebraMapIso (S := L)
    (ModuleCat.of M (M ⊗[K] X₀))).hom.hom) key

/-- Base change of a roof determinant isomorphism in the conjugated form, without
nontriviality hypotheses (the trivial-target case is by subsingelton extensionality). -/
private theorem detIso_tower_hbase_aux {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K₁ K₂ T : CochainComplex (ModuleCat.{u} R) ℤ} {K₁' : CochainComplex (ModuleCat.{u} B) ℤ}
    {k l t₀ t₁ : ℕ}
    (hK₁ : HasTwoTermProjectiveRanks K₁ k (k - 1)) (hK₂ : HasTwoTermProjectiveRanks K₂ l (l - 1))
    (hT : HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K₁) (c : T ⟶ K₂) (f : K₁ ⟶ K₂) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c)
    [QuasiIso ((cochainComplexExtendScalars R B).map b)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c)]
    [QuasiIso ((cochainComplexExtendScalars R B).map f)]
    (hK₁' : HasTwoTermProjectiveRanks K₁' k (k - 1))
    (hK₂' : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K₂) l (l - 1))
    (W : (cochainComplexExtendScalars R B).obj K₁ ≅ K₁')
    [QuasiIso ((cochainComplexExtendScalars R B).map b ≫ W.hom)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom)]
    (hb'₀ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f 0).hom)
    (hb'₁ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f (-1)).hom)
    (hc'₀ : Function.Surjective
      (((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom).f 0).hom)
    (hc'₁ : Function.Surjective
      (((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom).f (-1)).hom)
    (eU : (((⋀[B]^k (K₁'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(k - 1) (K₁'.X (-1)))) ≃ₗ[B]
      B ⊗[R] (((⋀[R]^k (K₁.X 0)) ⊗[R] Module.Dual R (⋀[R]^(k - 1) (K₁.X (-1)))))))
    (heU : eU = (TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k)
        (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower
          (k - 1)).symm.dualMap)).symm ≪≫ₗ
      (affineTwoTermDetSpaceBaseChange hK₁ (hasTwoTermProjectiveRanks_extendScalars hK₁)).symm) :
    (affineTwoTermDetIso hK₁ hK₂ hT b c hb₀ hb₁ hc₀ hc₁).baseChange R B =
      eU.symm ≪≫ₗ
      affineTwoTermDetIso hK₁' hK₂' (hasTwoTermProjectiveRanks_extendScalars hT)
        ((cochainComplexExtendScalars R B).map b ≫ W.hom)
        ((cochainComplexExtendScalars R B).map c) hb'₀ hb'₁ hc'₀ hc'₁ ≪≫ₗ
      (affineTwoTermDetSpaceBaseChange hK₂ (hasTwoTermProjectiveRanks_extendScalars hK₂)).symm := by
  by_cases hB : Nontrivial B
  · haveI := hB
    haveI : Nontrivial R := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have h01 : (0 : B) = 1 := by
        have h2 := congrArg (algebraMap R B) (Subsingleton.elim (0 : R) 1)
        simpa using h2
      exact zero_ne_one h01
    exact detIso_baseChange_roof hK₁ hK₂ hT b c f hb₀ hb₁ hc₀ hc₁ H hK₁' hK₂' W
      hb'₀ hb'₁ hc'₀ hc'₁ eU heU
  · haveI : Subsingleton B := not_nontrivial_iff_subsingleton.mp hB
    ext x
    exact Subsingleton.elim _ _


/-- Global sections of the pullback-by-identity inverse at a module section. -/
private theorem pullbackId_inv_app_toOpen {A : Type u} [CommRing A]
    {M : ModuleCat.{u} (CommRingCat.of A)} (b : M) :
    ((Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).inv.app
      ((tilde.functor (CommRingCat.of A)).obj M)).app ⊤ (tilde.toOpen M ⊤ b) =
    Scheme.Hom.pullbackSections (𝟙 (Spec (CommRingCat.of A)))
      ((tilde.functor (CommRingCat.of A)).obj M) ⊤ (tilde.toOpen M ⊤ b) := by
  have hinj : Function.Injective (((Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).hom.app
      ((tilde.functor (CommRingCat.of A)).obj M)).app ⊤) := by
    intro s t hst
    have h2 := congrArg (((Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).inv.app
      ((tilde.functor (CommRingCat.of A)).obj M)).app ⊤) hst
    have e1 : ∀ x : Γ((Scheme.Modules.pullback (𝟙 (Spec (CommRingCat.of A)))).obj
        ((tilde.functor (CommRingCat.of A)).obj M), ⊤),
        ((Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).inv.app
          ((tilde.functor (CommRingCat.of A)).obj M)).app ⊤
          (((Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).hom.app
            ((tilde.functor (CommRingCat.of A)).obj M)).app ⊤ x) = x := by
      intro x
      show (((Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).hom.app
          ((tilde.functor (CommRingCat.of A)).obj M) ≫
        (Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).inv.app
          ((tilde.functor (CommRingCat.of A)).obj M)).app ⊤) x = x
      rw [Iso.hom_inv_id_app]
      rfl
    rw [e1 s, e1 t] at h2
    exact h2
  apply hinj
  show (((Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).inv.app
      ((tilde.functor (CommRingCat.of A)).obj M) ≫
    (Scheme.Modules.pullbackId (Spec (CommRingCat.of A))).hom.app
      ((tilde.functor (CommRingCat.of A)).obj M)).app ⊤) (tilde.toOpen M ⊤ b) = _
  rw [Iso.inv_hom_id_app]
  show (tilde.toOpen M ⊤ b) = _
  exact (Scheme.Hom.pullbackSections_id ((tilde.functor (CommRingCat.of A)).obj M) ⊤ (tilde.toOpen M ⊤ b)).symm

/-- Cancelling the scalar-extension isomorphism inside a determinant congruence
leaves the congruence of the remaining isomorphism. -/
private theorem extCongr_cancel {R : Type u} [CommRing R]
    {P₀ P₁ Q₀ Q₁ S₀ S₁ : Type u}
    [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
    [AddCommGroup Q₀] [Module R Q₀] [AddCommGroup Q₁] [Module R Q₁]
    [AddCommGroup S₀] [Module R S₀] [AddCommGroup S₁] [Module R S₁]
    (c₀ : P₀ ≃ₗ[R] Q₀) (c₁ : P₁ ≃ₗ[R] Q₁) (a₀ : P₀ ≃ₗ[R] S₀) (a₁ : P₁ ≃ₗ[R] S₁)
    (k₀ k₁ : ℕ) :
    (TensorProduct.congr (c₀.exteriorPower k₀) ((c₁.exteriorPower k₁).symm.dualMap)).trans
        (TensorProduct.congr ((c₀.symm.trans a₀).exteriorPower k₀)
          (((c₁.symm.trans a₁).exteriorPower k₁).symm.dualMap)) =
      TensorProduct.congr (a₀.exteriorPower k₀) ((a₁.exteriorPower k₁).symm.dualMap) := by
  have h₀ : (c₀.exteriorPower k₀).trans ((c₀.symm.trans a₀).exteriorPower k₀) =
      a₀.exteriorPower k₀ := by
    calc (c₀.exteriorPower k₀).trans ((c₀.symm.trans a₀).exteriorPower k₀)
        = ((c₀.exteriorPower k₀).trans (c₀.exteriorPower k₀).symm).trans
            (a₀.exteriorPower k₀) := by
          rw [LinearEquiv.exteriorPower_trans, ← LinearEquiv.exteriorPower_symm]
          exact (LinearEquiv.trans_assoc _ _ _).symm
      _ = a₀.exteriorPower k₀ := by
          rw [LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]
  have h₁ : ((c₁.exteriorPower k₁).symm.dualMap).trans
      (((c₁.symm.trans a₁).exteriorPower k₁).symm.dualMap) =
      (a₁.exteriorPower k₁).symm.dualMap := by
    have hsym : ((c₁.symm.trans a₁).exteriorPower k₁).symm =
        (a₁.exteriorPower k₁).symm.trans (c₁.exteriorPower k₁) := by
      simp only [LinearEquiv.exteriorPower_trans, LinearEquiv.trans_symm,
        LinearEquiv.exteriorPower_symm, ← LinearEquiv.exteriorPower_symm,
        LinearEquiv.symm_symm]
    rw [hsym, LinearEquiv.dualMap_trans]
    have hinner : (((a₁.exteriorPower k₁).symm).trans (c₁.exteriorPower k₁)).trans
        (c₁.exteriorPower k₁).symm = (a₁.exteriorPower k₁).symm := by
      calc (((a₁.exteriorPower k₁).symm).trans (c₁.exteriorPower k₁)).trans
            (c₁.exteriorPower k₁).symm
          = ((a₁.exteriorPower k₁).symm).trans
              ((c₁.exteriorPower k₁).trans (c₁.exteriorPower k₁).symm) :=
            LinearEquiv.trans_assoc _ _ _
        _ = (a₁.exteriorPower k₁).symm := by
            rw [LinearEquiv.self_trans_symm, LinearEquiv.trans_refl]
    exact congrArg LinearEquiv.dualMap hinner
  rw [← TensorProduct.congr_trans, h₀, h₁]

/-- The determinant pullback tail, followed by the congruence of
`extendScalars ⁻¹ ≫ a`, is the determinant-space base change followed by the
congruence of `a`. -/
private theorem towerDetTail_of_extend {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {k₀ k₁ : ℕ}
    (hK : HasTwoTermProjectiveRanks K k₀ k₁)
    (hKB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K) k₀ k₁)
    {N₀ N₁ : ModuleCat.{u} B}
    (a₀ : (ModuleCat.extendScalars (algebraMap R B)).obj (K.X 0) ≅ N₀)
    (a₁ : (ModuleCat.extendScalars (algebraMap R B)).obj (K.X (-1)) ≅ N₁) :
    letI := hK.finite₁
    letI := hK.projective₁
    (affineTwoTermDetSpaceBaseChange hK hKB ≪≫ₗ
        TensorProduct.congr
          ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.exteriorPower k₀)
          (((ModuleCat.extendScalarsAlgebraMapIso (S := B)
            (K.X (-1))).toLinearEquiv.exteriorPower k₁).symm.dualMap)) ≪≫ₗ
      TensorProduct.congr
        (((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).symm ≪≫ a₀).toLinearEquiv.exteriorPower
          k₀)
        ((((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).symm ≪≫
          a₁).toLinearEquiv.exteriorPower k₁).symm.dualMap) =
      affineTwoTermDetSpaceBaseChange hK hKB ≪≫ₗ
        TensorProduct.congr (a₀.toLinearEquiv.exteriorPower k₀)
          ((a₁.toLinearEquiv.exteriorPower k₁).symm.dualMap) := by
  letI := hK.finite₁
  letI := hK.projective₁
  have hle₀ : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).symm ≪≫ a₀).toLinearEquiv =
      (ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv.symm.trans
        a₀.toLinearEquiv :=
    LinearEquiv.ext fun _ => rfl
  have hle₁ : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).symm ≪≫ a₁).toLinearEquiv =
      (ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv.symm.trans
        a₁.toLinearEquiv :=
    LinearEquiv.ext fun _ => rfl
  rw [LinearEquiv.trans_assoc]
  congr 1
  rw [hle₀, hle₁]
  exact extCongr_cancel
    (ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X 0)).toLinearEquiv
    (ModuleCat.extendScalarsAlgebraMapIso (S := B) (K.X (-1))).toLinearEquiv
    a₀.toLinearEquiv a₁.toLinearEquiv k₀ k₁

/-- From `a = p⁻¹ ≫ m ≫ r`, recover `m = p ≫ a ≫ r⁻¹`. -/
private theorem iso_left_cancel {C : Type*} [Category C] {X Y Z W : C}
    (p : X ≅ Y) (m : Y ≅ Z) (r : Z ≅ W) (a : X ≅ W)
    (h : a = p ≪≫ (m ≪≫ r)) : m = p.symm ≪≫ (a ≪≫ r.symm) := by
  apply Iso.ext
  rw [h]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- `toModuleIso` preserves composition of linear equivalences. -/
private theorem linearEquiv_toModuleIso_trans {R : Type u} [Ring R]
    {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (e : X ≃ₗ[R] Y) (f : Y ≃ₗ[R] Z) :
    (e.trans f).toModuleIso = e.toModuleIso.trans f.toModuleIso := rfl

/-- `toModuleIso` preserves inverses of linear equivalences. -/
private theorem linearEquiv_toModuleIso_symm {R : Type u} [Ring R]
    {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (e : X ≃ₗ[R] Y) :
    e.symm.toModuleIso = e.toModuleIso.symm := rfl

/-- Cancel two adjacent inverse pairs, then a pullback isomorphism and a
trailing inverse, in one hom equality. The pairs are associated as in the
middle-chart transport goal. -/
private theorem iso_hom_cancel_two_tail
    {C : Type*} [Category C] {X A Y S T U : C}
    (comp : X ≅ A) (m : X ≅ Y) (u : Y ≅ S) (d : S ≅ T) (e : T ≅ U)
    (t : S ≅ Y) (hYY : Y = Y) (ht : t.hom = u.inv ≫ eqToHom hYY) :
    ((comp ≪≫ (comp.symm ≪≫ m ≪≫ u ≪≫ d ≪≫ e)) ≪≫ ((e.symm ≪≫ d.symm) ≪≫ t)).hom =
      m.hom := by
  have hassoc :
      ((comp ≪≫ (comp.symm ≪≫ m ≪≫ u ≪≫ d ≪≫ e)) ≪≫ ((e.symm ≪≫ d.symm) ≪≫ t)) =
        (comp ≪≫ ((comp.symm ≪≫ m ≪≫ u ≪≫ d ≪≫ e) ≪≫ (e.symm ≪≫ d.symm)) ≪≫ t) := by
    rw [Iso.trans_assoc]
    rw [← Iso.trans_assoc (comp.symm ≪≫ m ≪≫ u ≪≫ d ≪≫ e) (e.symm ≪≫ d.symm) t]
  rw [hassoc]
  rw [Iso.trans_hom]
  have hcancel :
      ((comp.symm ≪≫ m ≪≫ u ≪≫ d ≪≫ e) ≪≫ (e.symm ≪≫ d.symm)) ≪≫ t =
        (comp.symm ≪≫ m) ≪≫ (u ≪≫ t) := by
    conv_lhs =>
      rw [← Iso.trans_assoc comp.symm m (u ≪≫ d ≪≫ e)]
      rw [← Iso.trans_assoc u d e]
      rw [← Iso.trans_assoc (comp.symm ≪≫ m) (u ≪≫ d) e]
      rw [Iso.trans_assoc ((comp.symm ≪≫ m) ≪≫ (u ≪≫ d)) e (e.symm ≪≫ d.symm)]
      rw [Iso.self_symm_id_assoc e d.symm]
      rw [Iso.trans_assoc (comp.symm ≪≫ m) (u ≪≫ d) d.symm]
      rw [Iso.trans_assoc u d d.symm]
      rw [Iso.self_symm_id d]
      rw [Iso.trans_refl]
      rw [Iso.trans_assoc (comp.symm ≪≫ m) u t]
  rw [hcancel, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc, Iso.trans_hom, ht, eqToHom_refl, Iso.hom_inv_id_assoc,
    Category.comp_id]

/-- A reflexivity proof gives the identity pullback congruence. -/
private theorem modulesPullbackCongr_rfl {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules) :
    (Scheme.Modules.pullbackCongr (rfl : f = f)).app E = Iso.refl _ := by
  apply Iso.ext
  simp [Scheme.Modules.pullbackCongr]

/-- One-step chart term with a final module isomorphism is the transport of the
term that already includes that isomorphism, up to base change of the isomorphism. -/
private theorem beta_e0_match {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {W : Scheme.{u}} (g : Spec (CommRingCat.of A) ⟶ W) {E : W.Modules}
    {M Y : ModuleCat.{u} A} {Y' : ModuleCat.{u} B}
    (e : (Scheme.Modules.pullback g).obj E ≅ (tilde.functor (CommRingCat.of A)).obj M)
    (y : M ≅ Y) (y' : ModuleCat.of B (B ⊗[A] M) ≅ Y') :
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) M)) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso y' =
    ((Scheme.Modules.pullbackCongr
        (rfl : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g =
          Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g)).app E).symm ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
          (e ≪≫ (tilde.functor (CommRingCat.of A)).mapIso y) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app Y ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) Y)) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        ((y.toLinearEquiv.baseChange A B M Y).toModuleIso.symm ≪≫ y') := by
  let g' : Spec (CommRingCat.of B) ⟶ W :=
    Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g
  have hg' : Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ g = g' := rfl
  let e' : (Scheme.Modules.pullback g').obj E ≅
      (tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B (B ⊗[A] M)) :=
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := B) M)
  have he' : e' =
      ((Scheme.Modules.pullbackCongr hg'.symm).app E ≪≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) g).symm.app E ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) M)) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso (Iso.refl _) := by
    have hg'refl : hg'.symm = (rfl : g' = g') := rfl
    rw [hg'refl, modulesPullbackCongr_rfl, Iso.refl_trans, Functor.mapIso_refl,
      Iso.trans_refl]
  have hfac := affineTildePullbackTerm_factor_single g g' hg' e e' (Iso.refl _) he' y y'
  rw [modulesPullbackCongr_rfl, Iso.refl_symm, Iso.refl_trans]
  exact hfac

/-- The module isomorphism carried by a one-step double-complex base change is
scalar extension inverse, then the degree-`0` component of `extendScalars_double_iso`. -/
private theorem extend_double_w {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {X₀ X₁ : ModuleCat.{u} R} {Y₀ : ModuleCat.{u} B}
    (δ : X₀ ⟶ X₁) (δ' : Y₀ ⟶ ModuleCat.of B (B ⊗[R] X₁))
    (e₀ : (ModuleCat.extendScalars (algebraMap R B)).obj X₀ ≅ Y₀)
    (e₁ : (ModuleCat.extendScalars (algebraMap R B)).obj X₁ ≅ ModuleCat.of B (B ⊗[R] X₁))
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (hsq : (ModuleCat.extendScalars (algebraMap R B)).map δ ≫ e₁.hom = e₀.hom ≫ δ')
    (he₁ : e₁ = ModuleCat.extendScalarsAlgebraMapIso (S := B) X₁) :
    let dX := HomologicalComplex.doubleXIso₁ δ hRel (by decide)
    let dY := HomologicalComplex.doubleXIso₁ δ' hRel (by decide)
    ((dX.symm.toLinearEquiv.baseChange R B _ _).symm.toModuleIso ≪≫ dY.symm) =
      (ModuleCat.extendScalarsAlgebraMapIso (S := B)
          ((HomologicalComplex.double δ hRel).X 0)).symm ≪≫
        HomologicalComplex.Hom.isoApp
          (extendScalars_double_iso δ δ' e₀ e₁ hRel hsq) 0 := by
  intro dX dY
  apply Iso.ext
  have hsym : (dX.symm.toLinearEquiv.baseChange R B _ _).symm =
      dX.toLinearEquiv.baseChange R B _ _ := by
    have h1 : dX.symm.toLinearEquiv = dX.toLinearEquiv.symm := LinearEquiv.ext fun _ => rfl
    rw [h1, LinearEquiv.baseChange_symm, LinearEquiv.symm_symm]
  have hstep : (ModuleCat.extendScalars (algebraMap R B)).map
        dX.toLinearEquiv.toModuleIso.hom =
      (ModuleCat.extendScalarsAlgebraMapIso (S := B)
        ((HomologicalComplex.double δ hRel).X 0)).hom ≫
        (dX.toLinearEquiv.baseChange R B).toModuleIso.hom ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := B) X₁).inv :=
    congrArg Iso.hom (extendScalars_mapIso_baseChange (L := B) _ _ dX.toLinearEquiv)
  simp only [Iso.trans_hom, Iso.symm_hom, LinearEquiv.toModuleIso_hom,
    HomologicalComplex.Hom.isoApp_hom]
  rw [hsym, extendScalars_double_iso_hom_f_zero, he₁,
    show (HomologicalComplex.doubleXIso₁ δ hRel (by decide)).hom =
      dX.toLinearEquiv.toModuleIso.hom from rfl]
  rw [hstep]
  simp [Category.assoc]
  rfl

/-- Base-changed roof determinant, transported back by `eU` and forward by `eD`,
is the composite determinant. -/
private theorem tower_det_linear {R : Type u} [CommRing R]
    {A B M N P Q : Type u}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (eU : A ≃ₗ[R] B) (det1bc : B ≃ₗ[R] M) (eDspace : M ≃ₗ[R] N) (dCong : N ≃ₗ[R] P)
    (detB : B ≃ₗ[R] N) (det2 : P ≃ₗ[R] Q) (detComp : A ≃ₗ[R] Q)
    (hbase : detB = det1bc.trans eDspace)
    (hdet : (eU.trans detB).trans (dCong.trans det2) = detComp) :
    (eU.trans det1bc).trans ((eDspace.trans dCong).trans det2) = detComp := by
  calc (eU.trans det1bc).trans ((eDspace.trans dCong).trans det2)
      = (eU.trans (det1bc.trans eDspace)).trans (dCong.trans det2) := by
        repeat rw [LinearEquiv.trans_assoc]
    _ = detComp := by
        rw [← hbase]
        exact hdet

/-- Surjectivity of a degreewise underlying linear map of a morphism of homological complexes of
modules over a ring is preserved by postcomposing with the identity isomorphism on the target. -/
private theorem surjective_comp_refl_hom {B : Type u} [Ring B] {ι : Type*} {c : ComplexShape ι}
    {X Y : HomologicalComplex (ModuleCat.{u} B) c} (φ : X ⟶ Y) (i : ι)
    (h : Function.Surjective (φ.f i).hom) :
    Function.Surjective ((φ ≫ (Iso.refl Y).hom).f i).hom := by
  simp only [Iso.refl_hom, HomologicalComplex.comp_f, HomologicalComplex.id_f,
    Category.comp_id]
  exact h

private noncomputable def detCongrOfIso {B : Type u} [CommRing B]
    {K L : CochainComplex (ModuleCat.{u} B) ℤ} {k₀ k₁ : ℕ} (W : K ≅ L) :
    ((⋀[B]^k₀ (K.X 0)) ⊗[B] Module.Dual B (⋀[B]^k₁ (K.X (-1)))) ≃ₗ[B]
      ((⋀[B]^k₀ (L.X 0)) ⊗[B] Module.Dual B (⋀[B]^k₁ (L.X (-1)))) :=
  TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k₀)
    (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower k₁).symm.dualMap)


/-- Determinant comparisons along two roofs composed through an isomorphism compose
to the determinant comparison of the composite roof. -/
private theorem detIso_trans_det {B : Type u} [CommRing B]
    {K₁ K₂' K₂ K₃ T₁ T₂ T : CochainComplex (ModuleCat.{u} B) ℤ}
    {k₁₀ k₁₁ k₂' k₃₀ k₃₁ t₁₀ t₁₁ t₂₀ t₂₁ t₀ t₁ : ℕ}
    (hK₁ : HasTwoTermProjectiveRanks K₁ k₁₀ k₁₁) (hK₂' : HasTwoTermProjectiveRanks K₂' k₂' (k₂' - 1))
    (hK₂ : HasTwoTermProjectiveRanks K₂ k₂' (k₂' - 1)) (hK₃ : HasTwoTermProjectiveRanks K₃ k₃₀ k₃₁)
    (hT₁ : HasTwoTermProjectiveRanks T₁ t₁₀ t₁₁) (hT₂ : HasTwoTermProjectiveRanks T₂ t₂₀ t₂₁)
    (hT : HasTwoTermProjectiveRanks T t₀ t₁)
    (b₁ : T₁ ⟶ K₁) (c₁ : T₁ ⟶ K₂') (f₁ : K₁ ⟶ K₂') [QuasiIso b₁] [QuasiIso c₁] [QuasiIso f₁]
    (hb₁₀ : Function.Surjective (b₁.f 0).hom) (hb₁₁ : Function.Surjective (b₁.f (-1)).hom)
    (hc₁₀ : Function.Surjective (c₁.f 0).hom) (hc₁₁ : Function.Surjective (c₁.f (-1)).hom)
    (H₁ : Homotopy (b₁ ≫ f₁) c₁)
    (ηiso : K₂' ≅ K₂)
    (b₂ : T₂ ⟶ K₂) (c₂ : T₂ ⟶ K₃) (f₂ : K₂ ⟶ K₃) [QuasiIso b₂] [QuasiIso c₂] [QuasiIso f₂]
    (hb₂₀ : Function.Surjective (b₂.f 0).hom) (hb₂₁ : Function.Surjective (b₂.f (-1)).hom)
    (hc₂₀ : Function.Surjective (c₂.f 0).hom) (hc₂₁ : Function.Surjective (c₂.f (-1)).hom)
    (H₂ : Homotopy (b₂ ≫ f₂) c₂)
    (b : T ⟶ K₁) (c : T ⟶ K₃) (f : K₁ ⟶ K₃) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c)
    (hchain : Nonempty (Homotopy ((f₁ ≫ ηiso.hom) ≫ f₂) f)) :
    ((affineTwoTermDetIso hK₁ hK₂' hT₁ b₁ c₁ hb₁₀ hb₁₁ hc₁₀ hc₁₁).trans
      (detCongrOfIso ηiso)).trans
      (affineTwoTermDetIso hK₂ hK₃ hT₂ b₂ c₂ hb₂₀ hb₂₁ hc₂₀ hc₂₁) =
      affineTwoTermDetIso hK₁ hK₃ hT b c hb₀ hb₁ hc₀ hc₁ := by
  obtain ⟨Det, -, hRoof, hHomotopy, -, hComposition⟩ := affineTwoTermDetIso_coherence B
  have hsurjId : ∀ (i : ℤ), Function.Surjective (((𝟙 K₂' : K₂' ⟶ K₂').f i).hom) :=
    fun i y => ⟨y, by simp⟩
  have hsurjIso : ∀ (i : ℤ), Function.Surjective (ηiso.hom.f i).hom := by
    intro i y
    refine ⟨(ηiso.inv.f i).hom y, ?_⟩
    have h := LinearMap.congr_fun (congrArg (fun φ : K₂ ⟶ K₂ => (φ.f i).hom) ηiso.inv_hom_id) y
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h
    exact h
  have hid : affineSurjectiveTwoTermDetIso hK₂' hK₂' (𝟙 K₂') (hsurjId 0) (hsurjId (-1)) =
      LinearEquiv.refl B _ := by
    have hId : affineSurjectiveTwoTermDetIso hK₂' hK₂' (𝟙 K₂') (hsurjId 0) (hsurjId (-1)) =
        TensorProduct.congr ((HomologicalComplex.Hom.isoApp (Iso.refl K₂') 0).toLinearEquiv.exteriorPower k₂')
          (((HomologicalComplex.Hom.isoApp (Iso.refl K₂') (-1)).toLinearEquiv.exteriorPower (k₂' - 1)).symm.dualMap) :=
      affineSurjectiveTwoTermDetIso_of_iso hK₂' hK₂' (Iso.refl K₂') (hsurjId 0) (hsurjId (-1))
    have hrefl : ∀ i : ℤ, (HomologicalComplex.Hom.isoApp (Iso.refl K₂') i).toLinearEquiv =
        LinearEquiv.refl B (K₂'.X i) := by
      intro i
      ext x
      simp
    rw [hId, hrefl 0, hrefl (-1), LinearEquiv.exteriorPower_refl, LinearEquiv.exteriorPower_refl,
      LinearEquiv.refl_symm, LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl]
  have hDm : Det hK₂' hK₂ ηiso.hom inferInstance =
      detCongrOfIso ηiso := by
    simp only [detCongrOfIso]
    have h := hRoof hK₂' hK₂ hK₂' ηiso.hom inferInstance (𝟙 K₂') ηiso.hom (hsurjId 0) (hsurjId (-1))
      (hsurjIso 0) (hsurjIso (-1)) (by rw [Category.id_comp])
    rw [h, affineTwoTermDetIso_eq, affineSurjectiveTwoTermDetIso_of_iso hK₂' hK₂ ηiso, hid]
    simp
  rw [← hRoof hK₁ hK₂' hT₁ f₁ inferInstance b₁ c₁ hb₁₀ hb₁₁ hc₁₀ hc₁₁ H₁,
    ← hRoof hK₂ hK₃ hT₂ f₂ inferInstance b₂ c₂ hb₂₀ hb₂₁ hc₂₀ hc₂₁ H₂,
    ← hRoof hK₁ hK₃ hT f inferInstance b c hb₀ hb₁ hc₀ hc₁ H, ← hDm]
  change ((Det hK₁ hK₂' f₁ inferInstance).trans (Det hK₂' hK₂ ηiso.hom _)).trans
      (Det hK₂ hK₃ f₂ inferInstance) = _
  rw [← hComposition hK₁ hK₂' hK₂ f₁ ηiso.hom,
    ← hComposition hK₁ hK₂ hK₃ (f₁ ≫ ηiso.hom) f₂]
  exact hHomotopy hK₁ hK₃ _ f inferInstance inferInstance hchain.some

/-- Components of a complex isomorphism are surjective. -/
private theorem surjective_isoApp_hom {B : Type u} [Ring B]
    {X Y : CochainComplex (ModuleCat.{u} B) ℤ} (m : X ≅ Y) (i : ℤ) :
    Function.Surjective (m.hom.f i).hom := by
  intro y
  refine ⟨(m.inv.f i).hom y, ?_⟩
  have h := LinearMap.congr_fun (congrArg (fun φ : Y ⟶ Y => (φ.f i).hom) m.inv_hom_id) y
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
    ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h
  exact h

/-- Surjectivity of a map is preserved by extension of scalars and composition
with a complex isomorphism. -/
private theorem surjective_extendScalars_comp {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {K L : CochainComplex (ModuleCat.{u} R) ℤ}
    {K' : CochainComplex (ModuleCat.{u} B) ℤ}
    (W : (cochainComplexExtendScalars R B).obj L ≅ K') (φ : K ⟶ L) (i : ℤ)
    (h : Function.Surjective (φ.f i).hom) :
    Function.Surjective (((cochainComplexExtendScalars R B).map φ ≫ W.hom).f i).hom := by
  have hs := cochainComplex_extendScalars_map_surjective (R := R) (B := B) φ i h
  have h2 := surjective_isoApp_hom W i
  intro y
  obtain ⟨x, hx⟩ := h2 y
  obtain ⟨z, hz⟩ := hs x
  refine ⟨z, ?_⟩
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hz, hx]

/-- Extension of scalars preserves a homotopy through a roof, conjugated by a
complex isomorphism. -/
private theorem extendScalars_homotopy_comp_aux {R B : Type u} [CommRing R] [CommRing B]
    [Algebra R B] {K L T : CochainComplex (ModuleCat.{u} R) ℤ}
    {K' : CochainComplex (ModuleCat.{u} B) ℤ}
    (η : (cochainComplexExtendScalars R B).obj K ≅ K') (f : K ⟶ L) (b : T ⟶ K) (c : T ⟶ L)
    (H : Homotopy (b ≫ f) c) :
    Nonempty (Homotopy
      (((cochainComplexExtendScalars R B).map b ≫ η.hom) ≫
        (η.inv ≫ (cochainComplexExtendScalars R B).map f))
      ((cochainComplexExtendScalars R B).map c)) := by
  have h := (ModuleCat.extendScalars (algebraMap R B)).mapHomotopy H
  have e : ((cochainComplexExtendScalars R B).map b ≫ η.hom) ≫
        (η.inv ≫ (cochainComplexExtendScalars R B).map f) =
      (cochainComplexExtendScalars R B).map (b ≫ f) := by
    have hstep : ((cochainComplexExtendScalars R B).map b ≫ η.hom) ≫
          (η.inv ≫ (cochainComplexExtendScalars R B).map f) =
        (cochainComplexExtendScalars R B).map b ≫ (cochainComplexExtendScalars R B).map f := by
      simp [Category.assoc]
    rw [hstep, Functor.map_comp]
  rw [e]
  exact ⟨h⟩


/-- The first chart determinant identification at `M`, extracted from the tower proof. -/
private noncomputable def affineTowerAlpha1 {S C : Scheme.{u}} {f : C ⟶ S} {A : LCICurveChart f}
    {R K M : Type u} [CommRing R] [CommRing K] [CommRing M] [Algebra R K] [Algebra R M] [Algebra K M]
    [IsScalarTower R K M] {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base) (hRel : (ComplexShape.up ℤ).Rel (-1) 0) :
    letI : IsClosedImmersion A.i := A.regular.1
    let αP : (TopCat.Sheaf.pullback CommRingCat A.p.base).obj S.sheaf ⟶ A.P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
        S.sheaf A.P.sheaf).symm ⟨A.p.c⟩
    let ΩP : A.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αP.hom)
    let E₀ := (Scheme.Modules.pullback A.i).obj ΩP
    let E₁ : Scheme.Modules _ := A.i.conormal.obj
    ∀ [AlgebraicGeometry.Smooth A.p] [AlgebraicGeometry.SmoothOfRelativeDimension A.d A.p]
      [Flat (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)]
      [Module.FinitePresentation M (((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X (-1)).exteriorPower (A.d - 1))]
      [E₀.IsQuasicoherent] [E₁.IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf A.d).obj E₀).IsQuasicoherent]
      [((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj E₁).IsFinitePresentation],
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)).obj
        (localDeterminantLine A.p A.i A.d A.smooth A.positive A.regular A.conormalRank) ≅
      tilde (ModuleCat.of M
        ((⋀[M]^A.d ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X 0)) ⊗[M]
          Module.Dual M (⋀[M]^(A.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X (-1))))) := by
  intros
  haveI : IsClosedImmersion A.i := A.regular.1
  haveI : IsOpenImmersion U.ambient := U.ambientOpen
  haveI : IsOpenImmersion U.source := U.sourceOpen
  exact affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
    (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)
    ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X 0) ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X (-1))
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K M))) U.source).symm.app _ ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).mapIso
        (Classical.choose (ExistsUnique.exists
          (affineChartCotangentFactors A.p base U.extension U.ambient U.source
            U.overBase U.cartesian).1)) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K M))).app (ModuleCat.of K U.extension.CotangentSpace) ≪≫
      (tilde.functor (CommRingCat.of M)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := M)
        (ModuleCat.of K U.extension.CotangentSpace))) ≪≫
      (tilde.functor (CommRingCat.of M)).mapIso (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel (by decide)).symm)
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K M))) U.source).symm.app _ ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).mapIso
        (Classical.choose (ExistsUnique.exists (Classical.choose_spec
          (affineChartCotangentFactors A.p base U.extension U.ambient U.source
            U.overBase U.cartesian).2))) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K M))).app (ModuleCat.of K U.extension.Cotangent) ≪≫
      (tilde.functor (CommRingCat.of M)).mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := M)
        (ModuleCat.of K U.extension.Cotangent))) ≪≫
      (tilde.functor (CommRingCat.of M)).mapIso (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).symm)

/-- The middle chart determinant identification at `M`, extracted from the tower proof. -/
private noncomputable def affineTowerBeta1 {S C : Scheme.{u}} {f : C ⟶ S} {D : LCICurveChart f}
    {R M : Type u} [CommRing R] [CommRing M] [Algebra R M]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (T : AffineLCIChartPresentation D (B := M) base) (hRel : (ComplexShape.up ℤ).Rel (-1) 0) :
    letI : IsClosedImmersion D.i := D.regular.1
    let αP : (TopCat.Sheaf.pullback CommRingCat D.p.base).obj S.sheaf ⟶ D.P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv
        S.sheaf D.P.sheaf).symm ⟨D.p.c⟩
    let ΩP : D.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αP.hom)
    let E₀ := (Scheme.Modules.pullback D.i).obj ΩP
    let E₁ : Scheme.Modules _ := D.i.conormal.obj
    ∀ [AlgebraicGeometry.Smooth D.p] [AlgebraicGeometry.SmoothOfRelativeDimension D.d D.p]
      [Flat T.source]
      [Module.FinitePresentation M (((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)).exteriorPower (D.d - 1))]
      [E₀.IsQuasicoherent] [E₁.IsQuasicoherent]
      [((SheafOfModules.exteriorPower D.W.sheaf D.d).obj E₀).IsQuasicoherent]
      [((SheafOfModules.exteriorPower D.W.sheaf (D.d - 1)).obj E₁).IsFinitePresentation],
    (Scheme.Modules.pullback T.source).obj
        (localDeterminantLine D.p D.i D.d D.smooth D.positive D.regular D.conormalRank) ≅
      tilde (ModuleCat.of M
        ((⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) ⊗[M]
          Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))))) := by
  intros
  haveI : IsClosedImmersion D.i := D.regular.1
  haveI : IsOpenImmersion T.ambient := T.ambientOpen
  haveI : IsOpenImmersion T.source := T.sourceOpen
  exact affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive D.conormalRank
    T.source ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))
    (Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors D.p base T.extension T.ambient T.source
        T.overBase T.cartesian).1) ≪≫
      (tilde.functor (CommRingCat.of M)).mapIso (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.extension.cotangentComplex)
        hRel (by decide)).symm)
    (Classical.choose (ExistsUnique.exists (Classical.choose_spec
      (affineChartCotangentFactors D.p base T.extension T.ambient T.source
        T.overBase T.cartesian).2)) ≪≫
      (tilde.functor (CommRingCat.of M)).mapIso (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
        hRel).symm)

/-- The normalized comparison data for a composable pair of affine chart
presentations, extracted from `affine_orientation_comparison`. -/
private theorem affine_comparison_data {S C : Scheme.{u}} {f : C ⟶ S} {A D : LCICurveChart f}
    {R K M : Type u} [CommRing R] [CommRing K] [CommRing M] [Algebra R K] [Algebra R M] [Algebra K M]
    [IsScalarTower R K M] [Algebra.Etale K M] [IsImmersion A.i] [IsImmersion D.i]
    [AlgebraicGeometry.SmoothOfRelativeDimension A.d A.p]
    [AlgebraicGeometry.SmoothOfRelativeDimension D.d D.p]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base) (T : AffineLCIChartPresentation D (B := M) base)
    (r : D.W ⟶ A.W)
    (h₁ : Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source = T.source ≫ r)
    (g : U.extension.Hom T.extension) (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    [IsOpenImmersion U.source] [IsOpenImmersion T.source] [IsOpenImmersion U.ambient]
    [IsOpenImmersion T.ambient] [Algebra.Smooth R U.extension.Ring] [Algebra.Smooth R T.extension.Ring] :
    let αA : (TopCat.Sheaf.pullback CommRingCat A.p.base).obj S.sheaf ⟶ A.P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
        S.sheaf A.P.sheaf).symm ⟨A.p.c⟩
    let ΩA : A.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αA.hom)
    let αD : (TopCat.Sheaf.pullback CommRingCat D.p.base).obj S.sheaf ⟶ D.P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv
        S.sheaf D.P.sheaf).symm ⟨D.p.c⟩
    let ΩD : D.P.Modules :=
      (PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' αD.hom)
    ∃ (hCP : HasTwoTermProjectiveRanks
        (HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel)
        A.d (A.d - 1))
      (hCQ : HasTwoTermProjectiveRanks
        (HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel)
        D.d (D.d - 1))
      (_ : ((Scheme.Modules.pullback A.i).obj ΩA).IsQuasicoherent)
      (_ : (A.i.conormal.obj).IsQuasicoherent)
      (_ : ((Scheme.Modules.pullback D.i).obj ΩD).IsQuasicoherent)
      (_ : (D.i.conormal.obj).IsQuasicoherent)
      (_ : (((SheafOfModules.exteriorPower A.W.sheaf A.d).obj
        ((Scheme.Modules.pullback A.i).obj ΩA))).IsQuasicoherent)
      (_ : (((SheafOfModules.exteriorPower D.W.sheaf D.d).obj
        ((Scheme.Modules.pullback D.i).obj ΩD))).IsQuasicoherent)
      (_ : (((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj A.i.conormal.obj)).IsFinitePresentation)
      (_ : (((SheafOfModules.exteriorPower D.W.sheaf (D.d - 1)).obj D.i.conormal.obj)).IsFinitePresentation)
      (f₁ : HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel ⟶
        HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel)
      (_ : (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).inv ≫
          f₁.f (-1) ≫ (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex) hRel).hom =
          ModuleCat.ofHom ((Algebra.Extension.Cotangent.map g).liftBaseChange M) ∧
        (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel (by decide)).inv ≫
          f₁.f 0 ≫ (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.extension.cotangentComplex) hRel (by decide)).hom =
          ModuleCat.ofHom ((Algebra.Extension.CotangentSpace.map g).liftBaseChange M))
      (_ : QuasiIso f₁)
      (Tr₁ : CochainComplex (ModuleCat.{u} M) ℤ) (t₀₁ t₁₁ : ℕ)
      (hT₁ : HasTwoTermProjectiveRanks Tr₁ t₀₁ t₁₁) (mb₁ mc₁ : ℕ)
      (_ : t₀₁ = mb₁ + A.d ∧ t₀₁ = mc₁ + D.d)
      (_ : t₁₁ = mb₁ + (A.d - 1) ∧ t₁₁ = mc₁ + (D.d - 1))
      (b₁ : Tr₁ ⟶ HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel)
      (c₁ : Tr₁ ⟶ HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel),
      QuasiIso b₁ ∧ QuasiIso c₁ ∧
      Function.Surjective (b₁.f 0).hom ∧ Function.Surjective (b₁.f (-1)).hom ∧
      Function.Surjective (c₁.f 0).hom ∧ Function.Surjective (c₁.f (-1)).hom ∧
      Nonempty (Homotopy (b₁ ≫ f₁) c₁) := by
  have hAO := affine_orientation_comparison base r A.p D.p A.d D.d A.positive D.positive
    A.i D.i A.regular D.regular A.conormalRank D.conormalRank U.source T.source h₁
    U.extension T.extension U.ambient T.ambient U.overBase T.overBase U.cartesian T.cartesian g
  obtain ⟨hCP, hCQ, i1, i2, i3, i4, i5, i6, i7, i8⟩ := hAO.1
  obtain ⟨hex, _⟩ := hAO.2 hCP hCQ
  obtain ⟨f₁, hf₁, hf₁q, Tr₁, t₀₁, t₁₁, hT₁, mb₁, mc₁, hm_b, hm_c, b₁, c₁, hb₁q, hc₁q,
    hb₁₀, hb₁₁, hc₁₀, hc₁₁, hhom⟩ := hex
  exact ⟨hCP, hCQ, i1, i2, i3, i4, i5, i6, i7, i8, f₁, hf₁, hf₁q, Tr₁, t₀₁, t₁₁, hT₁,
    mb₁, mc₁, hm_b, hm_c, b₁, c₁, hb₁q, hc₁q, hb₁₀, hb₁₁, hc₁₀, hc₁₁, hhom⟩

/-- Object cast for the codomain of the tilde-pullback comparison. -/
private theorem tower_hobj2_aux {M L : Type u} [CommRing M] [CommRing L] [Algebra M L]
    (X : ModuleCat.{u} (CommRingCat.of M)) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).obj (tilde X) =
      (((tilde.functor (CommRingCat.of M)) ⋙
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L))))).obj X) :=
  rfl

/-- `affineTowerBeta1` is the affine determinant tilde identification at the
middle chart presentation, with the chosen chart term identifications. -/
private theorem tower_hbeta1eq_aux {S C : Scheme.{u}} {f : C ⟶ S} {D : LCICurveChart f}
    {R M : Type u} [CommRing R] [CommRing M] [Algebra R M]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (T : AffineLCIChartPresentation D (B := M) base)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    [AlgebraicGeometry.Smooth D.p] [AlgebraicGeometry.SmoothOfRelativeDimension D.d D.p]
    [IsClosedImmersion D.i] [IsOpenImmersion T.ambient] [IsOpenImmersion T.source]
    [Flat T.source]
    [Module.FinitePresentation M (((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)).exteriorPower (D.d - 1))]
    [((Scheme.Modules.pullback D.i).obj ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom))).IsQuasicoherent] [(D.i.conormal.obj).IsQuasicoherent]
    [((SheafOfModules.exteriorPower D.W.sheaf D.d).obj ((Scheme.Modules.pullback D.i).obj ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom)))).IsQuasicoherent]
    [((SheafOfModules.exteriorPower D.W.sheaf (D.d - 1)).obj (D.i.conormal.obj)).IsFinitePresentation] :
    affineTowerBeta1 T hRel = affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive
      D.conormalRank T.source ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))
      ((Classical.choose (ExistsUnique.exists (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase T.cartesian).1)) ≪≫ (tilde.functor (CommRingCat.of M)).mapIso (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.extension.cotangentComplex) hRel (by decide)).symm)
      ((Classical.choose (ExistsUnique.exists (Classical.choose_spec (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase T.cartesian).2))) ≪≫ (tilde.functor (CommRingCat.of M)).mapIso (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex) hRel).symm) :=
  rfl

/-- `affineTowerAlpha1` is the affine determinant tilde identification at the
middle chart pulled back to `L`. -/
private theorem tower_halpha2eq_aux {S C : Scheme.{u}} {f : C ⟶ S} {D : LCICurveChart f}
    {R M L : Type u} [CommRing R] [CommRing M] [CommRing L]
    [Algebra R M] [Algebra R L] [Algebra M L] [IsScalarTower R M L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (T : AffineLCIChartPresentation D (B := M) base)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    [AlgebraicGeometry.Smooth D.p] [AlgebraicGeometry.SmoothOfRelativeDimension D.d D.p]
    [IsClosedImmersion D.i] [IsOpenImmersion T.ambient] [IsOpenImmersion T.source]
    [Flat (Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source)]
    [Module.FinitePresentation L (((HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).X (-1)).exteriorPower (D.d - 1))]
    [((Scheme.Modules.pullback D.i).obj ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom))).IsQuasicoherent] [(D.i.conormal.obj).IsQuasicoherent]
    [((SheafOfModules.exteriorPower D.W.sheaf D.d).obj ((Scheme.Modules.pullback D.i).obj ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom)))).IsQuasicoherent]
    [((SheafOfModules.exteriorPower D.W.sheaf (D.d - 1)).obj (D.i.conormal.obj)).IsFinitePresentation] :
    affineTowerAlpha1 (M := L) T hRel = affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive
      D.conormalRank (Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source)
      ((HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).X 0) ((HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).X (-1))
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
          T.source).symm.app ((Scheme.Modules.pullback D.i).obj ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom))) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
          (Classical.choose (ExistsUnique.exists (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase T.cartesian).1)) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap M L))).app
          (ModuleCat.of M T.extension.CotangentSpace) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of M T.extension.CotangentSpace))) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (HomologicalComplex.doubleXIso₁
            (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L))
            hRel (by decide)).symm)
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
          T.source).symm.app (D.i.conormal.obj) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
          (Classical.choose (ExistsUnique.exists (Classical.choose_spec (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase T.cartesian).2))) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap M L))).app
          (ModuleCat.of M T.extension.Cotangent) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of M T.extension.Cotangent))) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (HomologicalComplex.doubleXIso₀
            (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).symm) :=
  rfl

/-- The determinant tail for the middle chart: the distributed base change
followed by the determinant congruence of the extended-complex identification
is the determinant-space base change followed by the determinant congruence of
the identification itself. Extracted from `tower_hbetaT_aux`. -/
private theorem tower_hlin2_aux {S C : Scheme.{u}} {f : C ⟶ S} {D : LCICurveChart f}
    {R M L : Type u} [CommRing R] [CommRing M] [CommRing L]
    [Algebra R M] [Algebra R L] [Algebra M L] [IsScalarTower R M L] [Algebra.Etale M L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (T : AffineLCIChartPresentation D (B := M) base)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (hCQmid : HasTwoTermProjectiveRanks (HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel) D.d (D.d - 1))
    [Module.Finite M ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)] [Module.Projective M ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)]
    [Module.Finite M ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))] [Module.Projective M ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))] :
    (TensorProduct.AlgebraTensorModule.distribBaseChange M L
        (⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) (Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)))) ≪≫ₗ
      TensorProduct.congr (exteriorPower.baseChangeEquiv M ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0) L D.d)
        (Stacks.TwoTermComplex.homBaseChangeEquiv L (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))) M ≪≫ₗ
          LinearEquiv.arrowCongr
            (LinearEquiv.refl L (L ⊗[M] (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)))))
            ((lidEquivBC (A := M) (B := L)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr
            (exteriorPower.baseChangeEquiv M ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)) L (D.d - 1))
            (LinearEquiv.refl L L))) ≪≫ₗ
      TensorProduct.congr (((ModuleCat.extendScalarsAlgebraMapIso (S := L) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)).symm ≪≫ HomologicalComplex.Hom.isoApp (extendScalars_double_iso (ModuleCat.ofHom T.extension.cotangentComplex) (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) hRel (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _)) 0).toLinearEquiv.exteriorPower D.d)
        ((((ModuleCat.extendScalarsAlgebraMapIso (S := L) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))).symm ≪≫ HomologicalComplex.Hom.isoApp (extendScalars_double_iso (ModuleCat.ofHom T.extension.cotangentComplex) (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) hRel (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _)) (-1)).toLinearEquiv.exteriorPower (D.d - 1)).symm.dualMap) =
    affineTwoTermDetSpaceBaseChange hCQmid (hasTwoTermProjectiveRanks_extendScalars hCQmid) ≪≫ₗ
      detCongrOfIso (extendScalars_double_iso (ModuleCat.ofHom T.extension.cotangentComplex) (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) hRel (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _)) := by
  let CQmid := (HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel)
  let CP2c := (HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel)
  set hCQmid' : HasTwoTermProjectiveRanks CQmid D.d (D.d - 1) := hCQmid with hCQmidEq
  set ηQ := (extendScalars_double_iso (ModuleCat.ofHom T.extension.cotangentComplex) (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) hRel (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _)) with hηQ
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap M L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  haveI : Module.Finite M (CQmid.X (-1)) := hCQmid.finite₁
  haveI : Module.Projective M (CQmid.X (-1)) := hCQmid.projective₁
  haveI : Module.Finite M (CQmid.X 0) := hCQmid.finite₀
  haveI : Module.Projective M (CQmid.X 0) := hCQmid.projective₀
  set w₀ : ModuleCat.of L (L ⊗[M] (CQmid.X 0)) ≅ CP2c.X 0 :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X 0)).symm ≪≫
      HomologicalComplex.Hom.isoApp ηQ 0 with hw₀
  set w₁ : ModuleCat.of L (L ⊗[M] (CQmid.X (-1))) ≅ CP2c.X (-1) :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X (-1))).symm ≪≫
      HomologicalComplex.Hom.isoApp ηQ (-1) with hw₁
  have hcomp := (affineTwoTermDetSpaceBaseChange_comp_extendScalarsIso (B := L) hCQmid'
    (hasTwoTermProjectiveRanks_extendScalars hCQmid')).symm
  have hw0' : w₀.toLinearEquiv =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X 0)).toLinearEquiv.symm.trans
        (HomologicalComplex.Hom.isoApp ηQ 0).toLinearEquiv := by
    rw [hw₀]
    rfl
  have hw1' : w₁.toLinearEquiv =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X (-1))).toLinearEquiv.symm.trans
        (HomologicalComplex.Hom.isoApp ηQ (-1)).toLinearEquiv := by
    rw [hw₁]
    rfl
  rw [hcomp, LinearEquiv.trans_assoc]
  congr 1
  rw [hw0', hw1',
    extCongr_cancel
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X 0)).toLinearEquiv
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X (-1))).toLinearEquiv
      (HomologicalComplex.Hom.isoApp ηQ 0).toLinearEquiv
      (HomologicalComplex.Hom.isoApp ηQ (-1)).toLinearEquiv D.d (D.d - 1)]
  rfl

/-- The middle chart determinant identification transported along `Spec (M → L)`:
the pullback of the middle identification at `M` is the middle identification at
`L` followed by the inverse determinant-space base change and the inverse
tilde-pullback comparison (given abstractly as `tildeD`, with its hom identified
with the concrete comparison up to the object casts `hobj`, `hobj2`).
Extracted from `affCompTheta_tower`. -/
private theorem tower_hbetaT_aux {S C : Scheme.{u}} {f : C ⟶ S} {D : LCICurveChart f}
    {R M L : Type u} [CommRing R] [CommRing M] [CommRing L]
    [Algebra R M] [Algebra R L] [Algebra M L] [IsScalarTower R M L] [Algebra.Etale M L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (T : AffineLCIChartPresentation D (B := M) base)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (hCQmid : HasTwoTermProjectiveRanks (HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel) D.d (D.d - 1))
    [AlgebraicGeometry.Smooth D.p] [AlgebraicGeometry.SmoothOfRelativeDimension D.d D.p]
    [IsClosedImmersion D.i] [IsOpenImmersion T.ambient] [IsOpenImmersion T.source]
    [Flat T.source] [Flat (Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source)]
    [Module.FinitePresentation M (((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)).exteriorPower (D.d - 1))]
    [Module.FinitePresentation L (((HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).X (-1)).exteriorPower (D.d - 1))]
    [((Scheme.Modules.pullback D.i).obj ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom))).IsQuasicoherent] [(D.i.conormal.obj).IsQuasicoherent]
    [((SheafOfModules.exteriorPower D.W.sheaf D.d).obj ((Scheme.Modules.pullback D.i).obj ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom)))).IsQuasicoherent]
    [((SheafOfModules.exteriorPower D.W.sheaf (D.d - 1)).obj (D.i.conormal.obj)).IsFinitePresentation]
    (β1 : (Scheme.Modules.pullback T.source).obj Line[D] ≅
      tilde (ModuleCat.of M ((⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) ⊗[M]
        Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))))))
    (α2 : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source)).obj Line[D] ≅
      tilde (ModuleCat.of L ((⋀[L]^D.d ((HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).X (-1))))))
    (tildeD : ((ModuleCat.extendScalars (algebraMap M L)) ⋙ (tilde.functor (CommRingCat.of L))).obj (ModuleCat.of M ((⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) ⊗[M] Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))))) ≅
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).obj (tilde (ModuleCat.of M ((⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) ⊗[M] Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)))))))
    (hobj2 : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).obj (tilde (ModuleCat.of M ((⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) ⊗[M] Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)))))) =
      (((tilde.functor (CommRingCat.of M)) ⋙ (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L))))).obj (ModuleCat.of M ((⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) ⊗[M] Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)))))))
    (htildeDhom : tildeD.hom = ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap M L))).app (ModuleCat.of M ((⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) ⊗[M] Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)))))).inv ≫
      eqToHom hobj2.symm)
    (hβ1eq : β1 = affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive
      D.conormalRank T.source ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1))
      ((Classical.choose (ExistsUnique.exists (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase T.cartesian).1)) ≪≫ (tilde.functor (CommRingCat.of M)).mapIso (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.extension.cotangentComplex) hRel (by decide)).symm)
      ((Classical.choose (ExistsUnique.exists (Classical.choose_spec (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase T.cartesian).2))) ≪≫ (tilde.functor (CommRingCat.of M)).mapIso (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex) hRel).symm))
    (hα2eq : α2 = affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive
      D.conormalRank (Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source)
      ((HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).X 0) ((HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).X (-1))
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
          T.source).symm.app ((Scheme.Modules.pullback D.i).obj ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom))) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
          (Classical.choose (ExistsUnique.exists (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase T.cartesian).1)) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap M L))).app
          (ModuleCat.of M T.extension.CotangentSpace) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of M T.extension.CotangentSpace))) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (HomologicalComplex.doubleXIso₁
            (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L))
            hRel (by decide)).symm)
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
          T.source).symm.app (D.i.conormal.obj) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
          (Classical.choose (ExistsUnique.exists (Classical.choose_spec (affineChartCotangentFactors D.p base T.extension T.ambient T.source T.overBase T.cartesian).2))) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap M L))).app
          (ModuleCat.of M T.extension.Cotangent) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of M T.extension.Cotangent))) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (HomologicalComplex.doubleXIso₀
            (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).symm)) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso β1 =
      ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
        T.source).app Line[D]) ≪≫ α2 ≪≫
        ((tilde.functor (CommRingCat.of L)).mapIso ((affineTwoTermDetSpaceBaseChange hCQmid (hasTwoTermProjectiveRanks_extendScalars hCQmid) ≪≫ₗ detCongrOfIso (extendScalars_double_iso (ModuleCat.ofHom T.extension.cotangentComplex) (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) hRel (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _))).toModuleIso.symm ≪≫ (ModuleCat.extendScalarsAlgebraMapIso (S := L) (ModuleCat.of M ((⋀[M]^D.d ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X 0)) ⊗[M] Module.Dual M (⋀[M]^(D.d - 1) ((HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel).X (-1)))))).symm)) ≪≫ tildeD := by
  let CQmid := (HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel)
  let CP2c := (HomologicalComplex.double (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel)
  have hCQmid' : HasTwoTermProjectiveRanks CQmid D.d (D.d - 1) := hCQmid
  set ηQ := (extendScalars_double_iso (ModuleCat.ofHom T.extension.cotangentComplex) (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) hRel (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _)) with hηQ
  haveI : SmoothOfRelativeDimension D.d D.p := D.smooth
  haveI : Smooth D.p := SmoothOfRelativeDimension.smooth D.d D.p
  haveI : IsClosedImmersion D.i := D.regular.1
  haveI : IsOpenImmersion T.source := T.sourceOpen
  haveI : IsOpenImmersion T.ambient := T.ambientOpen
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap M L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  haveI : Module.Finite M (CQmid.X (-1)) := hCQmid.finite₁
  haveI : Module.Projective M (CQmid.X (-1)) := hCQmid.projective₁
  haveI : Module.Finite M (CQmid.X 0) := hCQmid.finite₀
  haveI : Module.Projective M (CQmid.X 0) := hCQmid.projective₀
  haveI : Module.FinitePresentation M ((CQmid.X (-1)).exteriorPower (D.d - 1)) :=
    @Module.finitePresentation_of_projective M _ _ _ _ (exteriorPower.instProjective _) exteriorPower.instFinite
  set EP0D : D.W.Modules := (Scheme.Modules.pullback D.i).obj
    ((PresheafOfModules.sheafification (𝟙 D.P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat D.p.base).homEquiv
          S.sheaf D.P.sheaf).symm ⟨D.p.c⟩).hom)) with hEP0D
  set EP1D : D.W.Modules := D.i.conormal.obj with hEP1D
  set choose₀ : (Scheme.Modules.pullback T.source).obj EP0D ≅
      (tilde.functor (CommRingCat.of M)).obj (ModuleCat.of M T.extension.CotangentSpace) :=
    Classical.choose (ExistsUnique.exists
      (affineChartCotangentFactors D.p base T.extension T.ambient T.source
        T.overBase T.cartesian).1) with hchoose₀
  set choose₁ : (Scheme.Modules.pullback T.source).obj EP1D ≅
      (tilde.functor (CommRingCat.of M)).obj (ModuleCat.of M T.extension.Cotangent) :=
    Classical.choose (ExistsUnique.exists (Classical.choose_spec
      (affineChartCotangentFactors D.p base T.extension T.ambient T.source
        T.overBase T.cartesian).2)) with hchoose₁
  set y₀ : ModuleCat.of M T.extension.CotangentSpace ≅ CQmid.X 0 :=
    (HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.extension.cotangentComplex)
      hRel (by decide)).symm with hy₀
  set y₁ : ModuleCat.of M T.extension.Cotangent ≅ CQmid.X (-1) :=
    (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
      hRel).symm with hy₁
  set w₀ : ModuleCat.of L (L ⊗[M] (CQmid.X 0)) ≅ CP2c.X 0 :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X 0)).symm ≪≫
      HomologicalComplex.Hom.isoApp ηQ 0 with hw₀
  set w₁ : ModuleCat.of L (L ⊗[M] (CQmid.X (-1))) ≅ CP2c.X (-1) :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X (-1))).symm ≪≫
      HomologicalComplex.Hom.isoApp ηQ (-1) with hw₁
  have hbcSymm : ∀ {X Y : Type u} [AddCommGroup X] [Module L X] [AddCommGroup Y]
      [Module L Y] (e : X ≃ₗ[L] Y), e.symm.toModuleIso = e.toModuleIso.symm :=
    fun e => rfl
  have hwd0 : (((HomologicalComplex.doubleXIso₁ (ModuleCat.ofHom T.extension.cotangentComplex)
        hRel (by decide)).symm.toLinearEquiv.baseChange M L _ _).symm.toModuleIso ≪≫
      (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm) =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X 0)).symm ≪≫
        HomologicalComplex.Hom.isoApp ηQ 0 :=
    extend_double_w (ModuleCat.ofHom T.extension.cotangentComplex)
      (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L))
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _)
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) hRel
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _) rfl
  have hwd1 : (((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
        hRel).symm.toLinearEquiv.baseChange M L _ _).symm.toModuleIso ≪≫
      (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).symm) =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X (-1))).symm ≪≫
        HomologicalComplex.Hom.isoApp ηQ (-1) := by
    have hsym1 : ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
        hRel).symm.toLinearEquiv.baseChange M L _ _).symm =
        (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
          hRel).toLinearEquiv.baseChange M L _ _ := by
      have h1 : (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
          hRel).symm.toLinearEquiv =
          ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
            hRel).toLinearEquiv).symm := LinearEquiv.ext fun _ => rfl
      rw [h1, LinearEquiv.baseChange_symm, LinearEquiv.symm_symm]
    have hstep1 : (ModuleCat.extendScalars (algebraMap M L)).map
          (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
            hRel).toLinearEquiv.toModuleIso.hom =
        (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X (-1))).hom ≫
          ((HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
            hRel).toLinearEquiv.baseChange M L).toModuleIso.hom ≫
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of M T.extension.Cotangent)).inv :=
      congrArg Iso.hom (extendScalars_mapIso_baseChange (L := L) _ _
        (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex) hRel).toLinearEquiv)
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, LinearEquiv.toModuleIso_hom,
      HomologicalComplex.Hom.isoApp_hom]
    rw [hηQ, hsym1, extendScalars_double_iso_hom_f_neg1,
      show (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
          hRel).hom =
        (HomologicalComplex.doubleXIso₀ (ModuleCat.ofHom T.extension.cotangentComplex)
          hRel).toLinearEquiv.toModuleIso.hom from rfl, hstep1]
    simp [Category.assoc]
  have hwid0 : (y₀.toLinearEquiv.baseChange M L _ _).toModuleIso ≪≫ w₀ =
      (HomologicalComplex.doubleXIso₁
        (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm := by
    rw [hw₀, ← hwd0, hy₀, ← Iso.trans_assoc, hbcSymm, Iso.self_symm_id, Iso.refl_trans]
  have hwid1 : (y₁.toLinearEquiv.baseChange M L _ _).toModuleIso ≪≫ w₁ =
      (HomologicalComplex.doubleXIso₀
        (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).symm := by
    rw [hw₁, ← hwd1, hy₁, ← Iso.trans_assoc, hbcSymm, Iso.self_symm_id, Iso.refl_trans]
  have he0 : (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
        T.source).symm.app EP0D ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
        choose₀ ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap M L))).app
        (ModuleCat.of M T.extension.CotangentSpace) ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M T.extension.CotangentSpace))) ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (HomologicalComplex.doubleXIso₁
          (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm =
      ((Scheme.Modules.pullbackCongr (rfl : Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
          T.source = Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source)).app EP0D).symm ≪≫
        (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
            T.source).symm.app EP0D ≪≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
            (choose₀ ≪≫ (tilde.functor (CommRingCat.of M)).mapIso y₀) ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap M L))).app (CQmid.X 0) ≪≫
          (tilde.functor (CommRingCat.of L)).mapIso
            (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X 0))) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso w₀)) := by
    have hbc := beta_e0_match T.source choose₀ y₀
      ((y₀.toLinearEquiv.baseChange M L _ _).toModuleIso ≪≫ w₀)
    rw [hwid0, show ((y₀.toLinearEquiv.baseChange M L _ _).toModuleIso.symm ≪≫
        (HomologicalComplex.doubleXIso₁
          (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm) = w₀ from by
          rw [← hwid0, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]] at hbc
    exact hbc
  have he1 : (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
        T.source).symm.app EP1D ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
        choose₁ ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap M L))).app
        (ModuleCat.of M T.extension.Cotangent) ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M T.extension.Cotangent))) ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (HomologicalComplex.doubleXIso₀
          (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).symm =
      ((Scheme.Modules.pullbackCongr (rfl : Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
          T.source = Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source)).app EP1D).symm ≪≫
        (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
            T.source).symm.app EP1D ≪≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
            (choose₁ ≪≫ (tilde.functor (CommRingCat.of M)).mapIso y₁) ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap M L))).app (CQmid.X (-1)) ≪≫
          (tilde.functor (CommRingCat.of L)).mapIso
            (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CQmid.X (-1)))) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso w₁)) := by
    have hbc := beta_e0_match T.source choose₁ y₁
      ((y₁.toLinearEquiv.baseChange M L _ _).toModuleIso ≪≫ w₁)
    rw [hwid1, show ((y₁.toLinearEquiv.baseChange M L _ _).toModuleIso.symm ≪≫
        (HomologicalComplex.doubleXIso₀
          (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).symm) = w₁ from by
          rw [← hwid1, ← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]] at hbc
    exact hbc
  haveI : Module.FinitePresentation L
      ((ModuleCat.of L (L ⊗[M] (CQmid.X (-1)))).exteriorPower (D.d - 1)) :=
    @Module.finitePresentation_of_projective L _ _ _ _ (exteriorPower.instProjective _) exteriorPower.instFinite
  have htransport := affineLocalDeterminantTilde_transport D.p D.i D.d D.regular
    D.positive D.conormalRank (g := Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
      T.source) rfl (CQmid.X 0) (CQmid.X (-1)) (CP2c.X 0) (CP2c.X (-1))
    (choose₀ ≪≫ (tilde.functor (CommRingCat.of M)).mapIso y₀)
    (choose₁ ≪≫ (tilde.functor (CommRingCat.of M)).mapIso y₁) w₀ w₁
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
        T.source).symm.app EP0D ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
        choose₀ ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap M L))).app
        (ModuleCat.of M T.extension.CotangentSpace) ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M T.extension.CotangentSpace))) ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (HomologicalComplex.doubleXIso₁
          (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm)
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
        T.source).symm.app EP1D ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
        choose₁ ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap M L))).app
        (ModuleCat.of M T.extension.Cotangent) ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of M T.extension.Cotangent))) ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        (HomologicalComplex.doubleXIso₀
          (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel).symm)
    he0 he1
  rw [modulesPullbackCongr_rfl, Iso.refl_symm, Iso.refl_trans] at htransport
  rw [hchoose₀, hchoose₁, hy₀, hy₁, hw₀, hw₁, hηQ] at htransport
  rw [hβ1eq, hα2eq]
  erw [htransport]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_assoc]
  try simp only [← Functor.mapIso_trans]
  rw [← linearEquiv_toModuleIso_trans, tower_hlin2_aux T hRel hCQmid]
  rw [hηQ]
  unfold y₀ y₁
  rw [Functor.mapIso_trans]
  rw [Functor.mapIso_symm]
  apply Iso.ext
  let comp :=
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L))) T.source).app
      Line[D]
  let m :=
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
      (affineLocalDeterminantTildeIso D.p D.i D.d D.regular D.positive D.conormalRank
        T.source (CQmid.X 0) (CQmid.X (-1))
        (choose₀ ≪≫ (tilde.functor (CommRingCat.of M)).mapIso y₀)
        (choose₁ ≪≫ (tilde.functor (CommRingCat.of M)).mapIso y₁))
  let u :=
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap M L))).app
      (ModuleCat.of M ((⋀[M]^D.d (CQmid.X 0)) ⊗[M]
        Module.Dual M (⋀[M]^(D.d - 1) (CQmid.X (-1)))))
  let d :=
    (tilde.functor (CommRingCat.of L)).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (S := L)
        (ModuleCat.of M ((⋀[M]^D.d (CQmid.X 0)) ⊗[M]
          Module.Dual M (⋀[M]^(D.d - 1) (CQmid.X (-1))))))
  let eLin :=
    affineTwoTermDetSpaceBaseChange hCQmid
      (hasTwoTermProjectiveRanks_extendScalars hCQmid) ≪≫ₗ
    detCongrOfIso (extendScalars_double_iso (ModuleCat.ofHom T.extension.cotangentComplex)
      (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L))
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _)
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _) hRel
      (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _))
  let eIso : ModuleCat.of L (L ⊗[M] ((⋀[M]^D.d (CQmid.X 0)) ⊗[M]
        Module.Dual M (⋀[M]^(D.d - 1) (CQmid.X (-1))))) ≅
      ModuleCat.of L ((⋀[L]^D.d (CP2c.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) (CP2c.X (-1)))) := eLin.toModuleIso
  let e := (tilde.functor (CommRingCat.of L)).mapIso eIso
  have hcancel := (iso_hom_cancel_two_tail comp m u d e tildeD rfl htildeDhom).symm
  exact hcancel

/-- Equal proofs of the same morphism equality give the same pullback congruence. -/
private theorem pullbackCongr_proof_irrel {X Y : Scheme.{u}} {f g : X ⟶ Y}
    (h₁ h₂ : f = g) (E : Y.Modules) :
    (Scheme.Modules.pullbackCongr h₁).app E = (Scheme.Modules.pullbackCongr h₂).app E := by
  cases h₁
  cases h₂
  rfl

/-- A pullback congruence followed by the inverse of another congruence with a
common target morphism is the inverse of the congruence between the endpoints. -/
private theorem pullbackCongr_trans_symm_app {X Y : Scheme.{u}} {f g h : X ⟶ Y}
    (h₁ : f = g) (h₂ : h = g) (h₃ : h = f) (E : Y.Modules) :
    (Scheme.Modules.pullbackCongr h₁).app E ≪≫ ((Scheme.Modules.pullbackCongr h₂).app E).symm =
      ((Scheme.Modules.pullbackCongr h₃).app E).symm := by
  cases h₁
  cases h₂
  cases h₃
  simp [modulesPullbackCongr_rfl]

/-- The left-associated composite of three isomorphisms. -/
private noncomputable def isoCompLeft3 {C : Type*} [Category C] {W X Y Z : C}
    (α : W ≅ X) (β : X ≅ Y) (γ : Y ≅ Z) : W ≅ Z :=
  (α ≪≫ β) ≪≫ γ

/-- The right-associated composite of three isomorphisms followed by an inverse. -/
private noncomputable def isoCompRight4 {C : Type*} [Category C] {V W X Y Z : C}
    (α : V ≅ W) (β : W ≅ X) (γ : X ≅ Y) (δ : Z ≅ Y) : V ≅ Z :=
  α ≪≫ β ≪≫ γ ≪≫ δ.symm

private theorem isoCompLeft3_hom_app {C : Type*} [Category C] {W X Y Z : C}
    (α : W ≅ X) (β : X ≅ Y) (γ : Y ≅ Z) :
    (isoCompLeft3 α β γ).hom = α.hom ≫ β.hom ≫ γ.hom := by
  simp only [isoCompLeft3, Iso.trans_hom, Category.assoc]

private theorem isoCompRight4_hom_app {C : Type*} [Category C] {V W X Y Z : C}
    (α : V ≅ W) (β : W ≅ X) (γ : X ≅ Y) (δ : Z ≅ Y) :
    (isoCompRight4 α β γ δ).hom = α.hom ≫ β.hom ≫ γ.hom ≫ δ.inv := by
  simp only [isoCompRight4, Iso.trans_hom, Iso.symm_hom]

/-- Pack an expanded three-factor/four-factor isomorphism equality. -/
private theorem isoComp_left3_right4_of_eq {C : Type*} [Category C]
    {W X Y Z V U T : C} (p : W ≅ X) (q : X ≅ Y) (r : Y ≅ Z)
    (a : W ≅ V) (b : V ≅ U) (c : U ≅ T) (d : Z ≅ T)
    (h : (p ≪≫ q) ≪≫ r = a ≪≫ b ≪≫ c ≪≫ d.symm) :
    isoCompLeft3 p q r = isoCompRight4 a b c d := by
  exact h

/-- Congruence for a two-step isomorphism tail. -/
private theorem iso_trans_congr_left_aux {C : Type*} [Category C] {X Y Z W : C}
    {a b : X ≅ Y} (h : a = b) (r : Y ≅ Z) (t : Z ≅ W) :
    (a ≪≫ r) ≪≫ t = (b ≪≫ r) ≪≫ t := by
  rw [h]

/-- Affine comparisons along `K → M` and `K → L` agree after pullback along
`Spec (M → L)`, up to the determinant-space base change of the first chart. -/
private theorem tower_halphaT_aux
    {S C : Scheme.{u}} {f : C ⟶ S} {A : LCICurveChart f}
    {R K M L : Type u} [CommRing R] [CommRing K] [CommRing M] [CommRing L]
    [Algebra R K] [Algebra R M] [Algebra R L] [Algebra K M] [Algebra K L] [Algebra M L]
    [IsScalarTower R K M] [IsScalarTower R K L] [IsScalarTower R M L] [IsScalarTower K M L]
    [Algebra.Etale K M] [Algebra.Etale K L] [Algebra.Etale M L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (hRel : (ComplexShape.up ℤ).Rel (-1) 0)
    (ht : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source =
      Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source))
    [AlgebraicGeometry.Smooth A.p] [AlgebraicGeometry.SmoothOfRelativeDimension A.d A.p]
    [IsClosedImmersion A.i] [IsOpenImmersion U.ambient] [IsOpenImmersion U.source]
    [Flat (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)]
    [Flat (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)]
    [Flat (Spec.map (CommRingCat.ofHom (algebraMap M L)))]
    [Flat (Spec.map (CommRingCat.ofHom (algebraMap K M)))]
    [Flat (Spec.map (CommRingCat.ofHom (algebraMap K L)))]
    (hCPM : HasTwoTermProjectiveRanks
      (HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel)
      A.d (A.d - 1))
    [Module.FinitePresentation M (((HomologicalComplex.double
      (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X (-1)).exteriorPower
        (A.d - 1))]
    [Module.FinitePresentation L (((HomologicalComplex.double
      (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).X (-1)).exteriorPower
        (A.d - 1))]
    [((Scheme.Modules.pullback A.i).obj ((PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
          S.sheaf A.P.sheaf).symm ⟨A.p.c⟩).hom))).IsQuasicoherent]
    [(A.i.conormal.obj).IsQuasicoherent]
    [((SheafOfModules.exteriorPower A.W.sheaf A.d).obj ((Scheme.Modules.pullback A.i).obj
      ((PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
          (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
            S.sheaf A.P.sheaf).symm ⟨A.p.c⟩).hom)))).IsQuasicoherent]
    [((SheafOfModules.exteriorPower A.W.sheaf (A.d - 1)).obj (A.i.conormal.obj)).IsFinitePresentation]
    (α : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)).obj
        Line[A] ≅
      tilde (ModuleCat.of L ((⋀[L]^A.d ((HomologicalComplex.double
        (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) ((HomologicalComplex.double
          (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).X (-1))))))
    (α1 : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)).obj
        Line[A] ≅
      tilde (ModuleCat.of M ((⋀[M]^A.d ((HomologicalComplex.double
        (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X 0)) ⊗[M]
        Module.Dual M (⋀[M]^(A.d - 1) ((HomologicalComplex.double
          (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X (-1))))))
    (hα : α = affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
      (Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source)
      ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).X 0)
      ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).X (-1))
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K L))) U.source).symm.app
          ((Scheme.Modules.pullback A.i).obj ((PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
            (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
              (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
                S.sheaf A.P.sheaf).symm ⟨A.p.c⟩).hom))) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso
          (Classical.choose (ExistsUnique.exists
            (affineChartCotangentFactors A.p base U.extension U.ambient U.source
              U.overBase U.cartesian).1)) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app (ModuleCat.of K U.extension.CotangentSpace) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L) (ModuleCat.of K U.extension.CotangentSpace))) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (HomologicalComplex.doubleXIso₁
            (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm)
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K L))) U.source).symm.app
          (A.i.conormal.obj) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso
          (Classical.choose (ExistsUnique.exists (Classical.choose_spec
            (affineChartCotangentFactors A.p base U.extension U.ambient U.source
              U.overBase U.cartesian).2))) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app (ModuleCat.of K U.extension.Cotangent) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L) (ModuleCat.of K U.extension.Cotangent))) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (HomologicalComplex.doubleXIso₀
            (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).symm))
    (hα1 : α1 = affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
      (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)
      ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X 0)
      ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X (-1))
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K M))) U.source).symm.app
          ((Scheme.Modules.pullback A.i).obj ((PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
            (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
              (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
                S.sheaf A.P.sheaf).symm ⟨A.p.c⟩).hom))) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).mapIso
          (Classical.choose (ExistsUnique.exists
            (affineChartCotangentFactors A.p base U.extension U.ambient U.source
              U.overBase U.cartesian).1)) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K M))).app (ModuleCat.of K U.extension.CotangentSpace) ≪≫
        (tilde.functor (CommRingCat.of M)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := M) (ModuleCat.of K U.extension.CotangentSpace))) ≪≫
        (tilde.functor (CommRingCat.of M)).mapIso
          (HomologicalComplex.doubleXIso₁
            (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel (by decide)).symm)
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K M))) U.source).symm.app
          (A.i.conormal.obj) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).mapIso
          (Classical.choose (ExistsUnique.exists (Classical.choose_spec
            (affineChartCotangentFactors A.p base U.extension U.ambient U.source
              U.overBase U.cartesian).2))) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K M))).app (ModuleCat.of K U.extension.Cotangent) ≪≫
        (tilde.functor (CommRingCat.of M)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := M) (ModuleCat.of K U.extension.Cotangent))) ≪≫
        (tilde.functor (CommRingCat.of M)).mapIso
          (HomologicalComplex.doubleXIso₀
            (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).symm)) :
    ((Scheme.Modules.pullbackCongr ht).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
          (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)).app Line[A]).symm) ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso α1 =
      α ≪≫ (tilde.functor (CommRingCat.of L)).mapIso
          (((detCongrOfIso (extendScalars_double_iso
              (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M))
              (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L))
              (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
                (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso)
              (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
                (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso)
              hRel (extendScalars_square_tower (ModuleCat.ofHom U.extension.cotangentComplex)))).symm ≪≫ₗ
            (affineTwoTermDetSpaceBaseChange hCPM
              (hasTwoTermProjectiveRanks_extendScalars hCPM)).symm).toModuleIso) ≪≫
        (tilde.functor (CommRingCat.of L)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of M ((⋀[M]^A.d ((HomologicalComplex.double
              (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X 0)) ⊗[M]
              Module.Dual M (⋀[M]^(A.d - 1) ((HomologicalComplex.double
                (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X (-1)))))).symm ≪≫
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap M L))).app
          (ModuleCat.of M ((⋀[M]^A.d ((HomologicalComplex.double
            (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X 0)) ⊗[M]
            Module.Dual M (⋀[M]^(A.d - 1) ((HomologicalComplex.double
              (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).X (-1)))))).symm := by
  let CPM := HomologicalComplex.double
    (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel
  let CP := HomologicalComplex.double
    (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel
  let ηP : (cochainComplexExtendScalars M L).obj CPM ≅ CP :=
    extendScalars_double_iso (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M))
      (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L))
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso)
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso)
      hRel (extendScalars_square_tower (ModuleCat.ofHom U.extension.cotangentComplex))
  haveI : Module.Finite M (CPM.X 0) := hCPM.finite₀
  haveI : Module.Projective M (CPM.X 0) := hCPM.projective₀
  haveI : Module.Finite M (CPM.X (-1)) := hCPM.finite₁
  haveI : Module.Projective M (CPM.X (-1)) := hCPM.projective₁
  haveI : Module.FinitePresentation L
      ((ModuleCat.of L (L ⊗[M] (CPM.X (-1)))).exteriorPower (A.d - 1)) :=
    @Module.finitePresentation_of_projective L _ _ _ _
      (exteriorPower.instProjective _) exteriorPower.instFinite
  let F := tilde.functor (CommRingCat.of L)
  let FM := tilde.functor (CommRingCat.of M)
  let EP0 : A.W.Modules := (Scheme.Modules.pullback A.i).obj
    ((PresheafOfModules.sheafification (𝟙 A.P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat A.p.base).homEquiv
          S.sheaf A.P.sheaf).symm ⟨A.p.c⟩).hom))
  let EP1 : A.W.Modules := A.i.conormal.obj
  let choose0 := Classical.choose (ExistsUnique.exists
    (affineChartCotangentFactors A.p base U.extension U.ambient U.source
      U.overBase U.cartesian).1)
  let choose1 := Classical.choose (ExistsUnique.exists (Classical.choose_spec
    (affineChartCotangentFactors A.p base U.extension U.ambient U.source
      U.overBase U.cartesian).2))
  let g : Spec (CommRingCat.of K) ⟶ A.W := U.source
  let gL : Spec (CommRingCat.of L) ⟶ A.W :=
    Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source
  have hgL : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ g = gL := rfl
  let e0' : (Scheme.Modules.pullback gL).obj EP0 ≅
      F.obj (ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace)) :=
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K L))) g).symm.app EP0 ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso choose0 ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K L))).app (ModuleCat.of K U.extension.CotangentSpace) ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
        (ModuleCat.of K U.extension.CotangentSpace))
  let e1' : (Scheme.Modules.pullback gL).obj EP1 ≅
      F.obj (ModuleCat.of L (L ⊗[K] U.extension.Cotangent)) :=
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K L))) g).symm.app EP1 ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso choose1 ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K L))).app (ModuleCat.of K U.extension.Cotangent) ≪≫
      F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
        (ModuleCat.of K U.extension.Cotangent))
  have he0' : e0' =
      ((Scheme.Modules.pullbackCongr hgL.symm).app EP0 ≪≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K L))) g).symm.app EP0 ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso choose0 ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app (ModuleCat.of K U.extension.CotangentSpace) ≪≫
        F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of K U.extension.CotangentSpace))) ≪≫
      F.mapIso (Iso.refl _) := by
    rw [modulesPullbackCongr_rfl, Iso.refl_trans, Functor.mapIso_refl, Iso.trans_refl]
  have he1' : e1' =
      ((Scheme.Modules.pullbackCongr hgL.symm).app EP1 ≪≫
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K L))) g).symm.app EP1 ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K L)))).mapIso choose1 ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K L))).app (ModuleCat.of K U.extension.Cotangent) ≪≫
        F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
          (ModuleCat.of K U.extension.Cotangent))) ≪≫
      F.mapIso (Iso.refl _) := by
    rw [modulesPullbackCongr_rfl, Iso.refl_trans, Functor.mapIso_refl, Iso.trans_refl]
  let x0 : ModuleCat.of M (M ⊗[K] U.extension.CotangentSpace) ≅ CPM.X 0 :=
    (HomologicalComplex.doubleXIso₁
      (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel (by decide)).symm
  let x1 : ModuleCat.of M (M ⊗[K] U.extension.Cotangent) ≅ CPM.X (-1) :=
    (HomologicalComplex.doubleXIso₀
      (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).symm
  let y0 : ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace) ≅ CP.X 0 :=
    (HomologicalComplex.doubleXIso₁
      (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel (by decide)).symm
  let y1 : ModuleCat.of L (L ⊗[K] U.extension.Cotangent) ≅ CP.X (-1) :=
    (HomologicalComplex.doubleXIso₀
      (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).symm
  set w0 : ModuleCat.of L (L ⊗[M] (CPM.X 0)) ≅ CP.X 0 :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CPM.X 0)).symm ≪≫
      HomologicalComplex.Hom.isoApp ηP 0
  set w1 : ModuleCat.of L (L ⊗[M] (CPM.X (-1))) ≅ CP.X (-1) :=
    (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CPM.X (-1))).symm ≪≫
      HomologicalComplex.Hom.isoApp ηP (-1)
  let τ0 : ModuleCat.of L (L ⊗[L] (L ⊗[K] U.extension.CotangentSpace)) ≅
      ModuleCat.of L (L ⊗[M] (M ⊗[K] U.extension.CotangentSpace)) :=
    (TensorProduct.lid L (L ⊗[K] U.extension.CotangentSpace)).toModuleIso ≪≫
      (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L
        U.extension.CotangentSpace).symm.toModuleIso
  have hτ0 : ∀ m : U.extension.CotangentSpace,
      τ0.hom ((1 : L) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m)) =
        (1 : L) ⊗ₜ[M] ((1 : M) ⊗ₜ[K] m) := by
    intro m
    unfold τ0
    rw [Iso.trans_hom, ConcreteCategory.comp_apply, LinearEquiv.toModuleIso_hom,
      LinearEquiv.toModuleIso_hom, ConcreteCategory.hom_ofHom, ConcreteCategory.hom_ofHom]
    erw [TensorProduct.lid_tmul ((1 : L) ⊗ₜ[K] m) (1 : L)]
    simp only [one_smul]
    erw [LinearEquiv.symm_apply_eq]
    simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  have hh : Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K M)) =
      Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    simp only [Algebra.algebraMap_self, CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_id,
      Category.id_comp]
    rw [← AlgebraicGeometry.Spec.map_comp, ← CommRingCat.ofHom_comp,
      IsScalarTower.algebraMap_eq K M L]
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ g) =
      Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ gL := by
    have hright : Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ gL = gL := by
      simp [Algebra.algebraMap_self, CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_id,
        Category.id_comp]
    rw [hright]
    exact ht.symm
  let x0' : ModuleCat.of L (L ⊗[L] (L ⊗[K] U.extension.CotangentSpace)) ≅ CP.X 0 :=
    (TensorProduct.lid L (L ⊗[K] U.extension.CotangentSpace)).toModuleIso ≪≫ y0
  have hfac0 := affineTildePullbackTerm_factor_square g gL hgL choose0 e0'
    (Iso.refl (ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace))) he0' x0 x0' hh h1 τ0 hτ0
  have hid : gL = Spec.map (CommRingCat.ofHom (algebraMap L L)) ≫ gL := by
    simp [Algebra.algebraMap_self, CommRingCat.ofHom_id, AlgebraicGeometry.Spec.map_id,
      Category.id_comp]
  have hφ0 : (x0.toLinearEquiv.baseChange M L _ _).toModuleIso.symm ≪≫ τ0.symm ≪≫
      ((Iso.refl (ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace))).toLinearEquiv.baseChange
        L L _ _).toModuleIso ≪≫ x0' = w0 := by
    apply Iso.ext
    have hsymIso : (x0.symm.toLinearEquiv.baseChange M L _ _).toModuleIso =
        (x0.toLinearEquiv.baseChange M L _ _).toModuleIso.symm := by
      rw [show x0.symm.toLinearEquiv = x0.toLinearEquiv.symm from LinearEquiv.ext fun _ => rfl,
        LinearEquiv.baseChange_symm, linearEquiv_toModuleIso_symm]
    have hstep := congrArg Iso.hom
      (extendScalars_mapIso_baseChange (L := L) _ _ x0.symm.toLinearEquiv)
    have hrefl_hom : ((Iso.refl (ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace))).toLinearEquiv.baseChange
        L L _ _).toModuleIso.hom = 𝟙 _ := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext ?_
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul s m =>
          simp only [LinearEquiv.toModuleIso_hom, LinearEquiv.coe_toLinearMap,
            LinearEquiv.baseChange_tmul, LinearMap.id_apply]
          rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    have hrhs : w0.hom = (x0.toLinearEquiv.baseChange M L _ _).toModuleIso.symm.hom ≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L
          U.extension.CotangentSpace).toModuleIso.hom ≫ y0.hom := by
      conv_lhs =>
        rw [show w0 = (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CPM.X 0)).symm ≪≫
            HomologicalComplex.Hom.isoApp ηP 0 from rfl]
        rw [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.Hom.isoApp_hom]
        dsimp only [ηP]
        rw [extendScalars_double_iso_hom_f_zero]
        rw [show (HomologicalComplex.doubleXIso₁
              (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel (by decide)).hom =
            x0.symm.toLinearEquiv.toModuleIso.hom from rfl]
        rw [show (HomologicalComplex.doubleXIso₁
              (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel (by decide)).inv =
            y0.hom from rfl]
        rw [← Functor.mapIso_hom]
        rw [hstep]
        rw [hsymIso]
        rw [Iso.trans_hom]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
          Iso.hom_inv_id_assoc]
      rfl
    have hlhs : ((x0.toLinearEquiv.baseChange M L _ _).toModuleIso.symm ≪≫ τ0.symm ≪≫
        ((Iso.refl (ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace))).toLinearEquiv.baseChange
          L L _ _).toModuleIso ≪≫ x0').hom =
        (x0.toLinearEquiv.baseChange M L _ _).toModuleIso.symm.hom ≫
          (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L
            U.extension.CotangentSpace).toModuleIso.hom ≫ y0.hom := by
      conv_lhs =>
        dsimp only [τ0, x0']
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, LinearEquiv.symm_symm,
          linearEquiv_toModuleIso_symm, Category.assoc]
        rw [hrefl_hom, Category.id_comp, Iso.inv_hom_id_assoc]
      rfl
    rw [hlhs, hrhs]
  let τ1 : ModuleCat.of L (L ⊗[L] (L ⊗[K] U.extension.Cotangent)) ≅
      ModuleCat.of L (L ⊗[M] (M ⊗[K] U.extension.Cotangent)) :=
    (TensorProduct.lid L (L ⊗[K] U.extension.Cotangent)).toModuleIso ≪≫
      (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L
        U.extension.Cotangent).symm.toModuleIso
  have hτ1 : ∀ m : U.extension.Cotangent,
      τ1.hom ((1 : L) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] m)) =
        (1 : L) ⊗ₜ[M] ((1 : M) ⊗ₜ[K] m) := by
    intro m
    unfold τ1
    rw [Iso.trans_hom, ConcreteCategory.comp_apply, LinearEquiv.toModuleIso_hom,
      LinearEquiv.toModuleIso_hom, ConcreteCategory.hom_ofHom, ConcreteCategory.hom_ofHom]
    erw [TensorProduct.lid_tmul ((1 : L) ⊗ₜ[K] m) (1 : L)]
    simp only [one_smul]
    erw [LinearEquiv.symm_apply_eq]
    simp only [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  let x1' : ModuleCat.of L (L ⊗[L] (L ⊗[K] U.extension.Cotangent)) ≅ CP.X (-1) :=
    (TensorProduct.lid L (L ⊗[K] U.extension.Cotangent)).toModuleIso ≪≫ y1
  have hfac1 := affineTildePullbackTerm_factor_square g gL hgL choose1 e1'
    (Iso.refl (ModuleCat.of L (L ⊗[K] U.extension.Cotangent))) he1' x1 x1' hh h1 τ1 hτ1
  have hφ1 : (x1.toLinearEquiv.baseChange M L _ _).toModuleIso.symm ≪≫ τ1.symm ≪≫
      ((Iso.refl (ModuleCat.of L (L ⊗[K] U.extension.Cotangent))).toLinearEquiv.baseChange
        L L _ _).toModuleIso ≪≫ x1' = w1 := by
    apply Iso.ext
    have hsymIso : (x1.symm.toLinearEquiv.baseChange M L _ _).toModuleIso =
        (x1.toLinearEquiv.baseChange M L _ _).toModuleIso.symm := by
      rw [show x1.symm.toLinearEquiv = x1.toLinearEquiv.symm from LinearEquiv.ext fun _ => rfl,
        LinearEquiv.baseChange_symm, linearEquiv_toModuleIso_symm]
    have hstep := congrArg Iso.hom
      (extendScalars_mapIso_baseChange (L := L) _ _ x1.symm.toLinearEquiv)
    have hrefl_hom : ((Iso.refl (ModuleCat.of L (L ⊗[K] U.extension.Cotangent))).toLinearEquiv.baseChange
        L L _ _).toModuleIso.hom = 𝟙 _ := by
      apply ModuleCat.hom_ext
      refine LinearMap.ext ?_
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul s m =>
          simp only [LinearEquiv.toModuleIso_hom, LinearEquiv.coe_toLinearMap,
            LinearEquiv.baseChange_tmul, LinearMap.id_apply]
          rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    have hrhs : w1.hom = (x1.toLinearEquiv.baseChange M L _ _).toModuleIso.symm.hom ≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L
          U.extension.Cotangent).toModuleIso.hom ≫ y1.hom := by
      conv_lhs =>
        rw [show w1 = (ModuleCat.extendScalarsAlgebraMapIso (S := L) (CPM.X (-1))).symm ≪≫
            HomologicalComplex.Hom.isoApp ηP (-1) from rfl]
        rw [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.Hom.isoApp_hom]
        dsimp only [ηP]
        rw [extendScalars_double_iso_hom_f_neg1]
        rw [show (HomologicalComplex.doubleXIso₀
              (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel).hom =
            x1.symm.toLinearEquiv.toModuleIso.hom from rfl]
        rw [show (HomologicalComplex.doubleXIso₀
              (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel).inv =
            y1.hom from rfl]
        rw [← Functor.mapIso_hom]
        rw [hstep]
        rw [hsymIso]
        rw [Iso.trans_hom]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
          Iso.hom_inv_id_assoc]
      rfl
    have hlhs : ((x1.toLinearEquiv.baseChange M L _ _).toModuleIso.symm ≪≫ τ1.symm ≪≫
        ((Iso.refl (ModuleCat.of L (L ⊗[K] U.extension.Cotangent))).toLinearEquiv.baseChange
          L L _ _).toModuleIso ≪≫ x1').hom =
        (x1.toLinearEquiv.baseChange M L _ _).toModuleIso.symm.hom ≫
          (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L
            U.extension.Cotangent).toModuleIso.hom ≫ y1.hom := by
      conv_lhs =>
        dsimp only [τ1, x1']
        simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_symm, LinearEquiv.symm_symm,
          linearEquiv_toModuleIso_symm, Category.assoc]
        rw [hrefl_hom, Category.id_comp, Iso.inv_hom_id_assoc]
      rfl
    rw [hlhs, hrhs]
  have htransport := affineLocalDeterminantTilde_transport A.p A.i A.d A.regular
    A.positive A.conormalRank (f := Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)
    (g := gL) ht.symm (CPM.X 0) (CPM.X (-1)) (CP.X 0) (CP.X (-1))
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K M)))
        U.source).symm.app EP0 ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).mapIso choose0 ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K M))).app (ModuleCat.of K U.extension.CotangentSpace) ≪≫
      FM.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := M)
        (ModuleCat.of K U.extension.CotangentSpace))) ≪≫ FM.mapIso x0)
    (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K M)))
        U.source).symm.app EP1 ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).mapIso choose1 ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap K M))).app (ModuleCat.of K U.extension.Cotangent) ≪≫
      FM.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := M)
        (ModuleCat.of K U.extension.Cotangent))) ≪≫ FM.mapIso x1)
    w0 w1
    (e0' ≪≫ F.mapIso y0) (e1' ≪≫ F.mapIso y1)
    (by
      have hfac0' := hfac0
      rw [hφ0] at hfac0'
      rw [show x0' = (TensorProduct.lid L (L ⊗[K] U.extension.CotangentSpace)).toModuleIso ≪≫ y0
        from rfl] at hfac0'
      rw [show F.mapIso ((TensorProduct.lid L (L ⊗[K] U.extension.CotangentSpace)).toModuleIso ≪≫
          y0) = F.mapIso (TensorProduct.lid L (L ⊗[K] U.extension.CotangentSpace)).toModuleIso ≪≫
          F.mapIso y0 from Functor.mapIso_trans _ _ _] at hfac0'
      let inner0 :=
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap L L))) gL).symm.app
            EP0 ≪≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L L)))).mapIso e0' ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap L L))).app
            (ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace)) ≪≫
          F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of L (L ⊗[K] U.extension.CotangentSpace)))
      rw [← Iso.trans_assoc inner0
        (F.mapIso (TensorProduct.lid L (L ⊗[K] U.extension.CotangentSpace)).toModuleIso)
        (F.mapIso y0)] at hfac0'
      have hself0' : inner0 ≪≫
          F.mapIso (TensorProduct.lid L (L ⊗[K] U.extension.CotangentSpace)).toModuleIso =
          ((Scheme.Modules.pullbackCongr hid).app EP0).symm ≪≫ e0' := by
        have hterm0 : inner0 = ((Scheme.Modules.pullbackCongr hid).app EP0).symm ≪≫ e0' ≪≫
            F.mapIso (TensorProduct.lid L (L ⊗[K] U.extension.CotangentSpace)).symm.toModuleIso :=
          affineTildePullbackTerm (A := CommRingCat.of L) gL e0' hid
        rw [hterm0, Iso.trans_assoc, Iso.trans_assoc, ← Functor.mapIso_trans,
          linearEquiv_toModuleIso_symm, Iso.symm_self_id, Functor.mapIso_refl, Iso.trans_refl]
      rw [hself0'] at hfac0'
      rw [Iso.trans_assoc (((Scheme.Modules.pullbackCongr hid).app EP0).symm) e0'
        (F.mapIso y0)] at hfac0'
      have hcancel0 := congrArg
        (fun t => (Scheme.Modules.pullbackCongr hid).app EP0 ≪≫ t) hfac0'
      rw [← Iso.trans_assoc ((Scheme.Modules.pullbackCongr hid).app EP0)
        (((Scheme.Modules.pullbackCongr hid).app EP0).symm) (e0' ≪≫ F.mapIso y0),
        Iso.self_symm_id, Iso.refl_trans] at hcancel0
      conv_rhs at hcancel0 => rw [← Iso.trans_assoc]
      rw [pullbackCongr_trans_symm_app hid h1 ht.symm EP0] at hcancel0
      exact hcancel0)
    (by
      have hfac1' := hfac1
      rw [hφ1] at hfac1'
      rw [show x1' = (TensorProduct.lid L (L ⊗[K] U.extension.Cotangent)).toModuleIso ≪≫ y1
        from rfl] at hfac1'
      rw [show F.mapIso ((TensorProduct.lid L (L ⊗[K] U.extension.Cotangent)).toModuleIso ≪≫ y1) =
          F.mapIso (TensorProduct.lid L (L ⊗[K] U.extension.Cotangent)).toModuleIso ≪≫
            F.mapIso y1 from Functor.mapIso_trans _ _ _] at hfac1'
      let inner1 :=
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap L L))) gL).symm.app
            EP1 ≪≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap L L)))).mapIso e1' ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap L L))).app
            (ModuleCat.of L (L ⊗[K] U.extension.Cotangent)) ≪≫
          F.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := L)
            (ModuleCat.of L (L ⊗[K] U.extension.Cotangent)))
      rw [← Iso.trans_assoc inner1
        (F.mapIso (TensorProduct.lid L (L ⊗[K] U.extension.Cotangent)).toModuleIso)
        (F.mapIso y1)] at hfac1'
      have hself1' : inner1 ≪≫
          F.mapIso (TensorProduct.lid L (L ⊗[K] U.extension.Cotangent)).toModuleIso =
          ((Scheme.Modules.pullbackCongr hid).app EP1).symm ≪≫ e1' := by
        have hterm1 : inner1 = ((Scheme.Modules.pullbackCongr hid).app EP1).symm ≪≫ e1' ≪≫
            F.mapIso (TensorProduct.lid L (L ⊗[K] U.extension.Cotangent)).symm.toModuleIso :=
          affineTildePullbackTerm (A := CommRingCat.of L) gL e1' hid
        rw [hterm1, Iso.trans_assoc, Iso.trans_assoc, ← Functor.mapIso_trans,
          linearEquiv_toModuleIso_symm, Iso.symm_self_id, Functor.mapIso_refl, Iso.trans_refl]
      rw [hself1'] at hfac1'
      rw [Iso.trans_assoc (((Scheme.Modules.pullbackCongr hid).app EP1).symm) e1'
        (F.mapIso y1)] at hfac1'
      have hcancel1 := congrArg
        (fun t => (Scheme.Modules.pullbackCongr hid).app EP1 ≪≫ t) hfac1'
      rw [← Iso.trans_assoc ((Scheme.Modules.pullbackCongr hid).app EP1)
        (((Scheme.Modules.pullbackCongr hid).app EP1).symm) (e1' ≪≫ F.mapIso y1),
        Iso.self_symm_id, Iso.refl_trans] at hcancel1
      conv_rhs at hcancel1 => rw [← Iso.trans_assoc]
      rw [pullbackCongr_trans_symm_app hid h1 ht.symm EP1] at hcancel1
      exact hcancel1)
  have hbig := affineTwoTermDetSpaceBaseChange_comp_extendScalarsIso (B := L) hCPM
    (hasTwoTermProjectiveRanks_extendScalars hCPM)
  have hlin := towerDetTail_of_extend hCPM (hasTwoTermProjectiveRanks_extendScalars hCPM)
    (HomologicalComplex.Hom.isoApp ηP 0) (HomologicalComplex.Hom.isoApp ηP (-1))
  rw [hbig] at hlin
  have happ_symm : ((Scheme.Modules.pullbackCongr ht.symm).app Line[A]).symm =
      (Scheme.Modules.pullbackCongr ht).app Line[A] :=
    HodgeAtoms.pullbackCongr_app_symm ht.symm Line[A]
  have hα' : α = affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
      gL (CP.X 0) (CP.X (-1)) (e0' ≪≫ F.mapIso y0) (e1' ≪≫ F.mapIso y1) := by
    rw [hα]
  have hα1' : α1 = affineLocalDeterminantTildeIso A.p A.i A.d A.regular A.positive A.conormalRank
      (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source) (CPM.X 0) (CPM.X (-1))
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K M)))
          U.source).symm.app EP0 ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).mapIso choose0 ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K M))).app (ModuleCat.of K U.extension.CotangentSpace) ≪≫
        FM.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := M)
          (ModuleCat.of K U.extension.CotangentSpace))) ≪≫ FM.mapIso x0)
      (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap K M)))
          U.source).symm.app EP1 ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap K M)))).mapIso choose1 ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap K M))).app (ModuleCat.of K U.extension.Cotangent) ≪≫
        FM.mapIso (ModuleCat.extendScalarsAlgebraMapIso (S := M)
          (ModuleCat.of K U.extension.Cotangent))) ≪≫ FM.mapIso x1) := by
    rw [hα1]
  rw [happ_symm] at htransport
  erw [← hα', ← hα1'] at htransport
  rw [← Iso.trans_assoc, ← Iso.trans_assoc] at htransport
  have iso_inv_tail {C : Type (u + 1)} [Category.{u} C] {X Y Z : C}
      (G : X ≅ Y) (T : Y ≅ Z) (a : X ≅ Z) (h : a = G ≪≫ T) : G = a ≪≫ T.symm := by
    apply Iso.ext
    rw [h, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  let eDet := ModuleCat.extendScalarsAlgebraMapIso (S := L)
    (ModuleCat.of M ((⋀[M]^A.d (CPM.X 0)) ⊗[M]
      Module.Dual M (⋀[M]^(A.d - 1) (CPM.X (-1)))))
  let dd : ModuleCat.of L (L ⊗[M] ((⋀[M]^A.d (CPM.X 0)) ⊗[M]
        Module.Dual M (⋀[M]^(A.d - 1) (CPM.X (-1))))) ≅
      ModuleCat.of L ((⋀[L]^A.d (L ⊗[M] (CPM.X 0))) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) (L ⊗[M] (CPM.X (-1))))) :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange M L
      (⋀[M]^A.d (CPM.X 0))
      (Module.Dual M (⋀[M]^(A.d - 1) (CPM.X (-1)))) ≪≫ₗ
    TensorProduct.congr (exteriorPower.baseChangeEquiv M (CPM.X 0) L A.d)
      (Stacks.TwoTermComplex.homBaseChangeEquiv L (⋀[M]^(A.d - 1) (CPM.X (-1))) M ≪≫ₗ
        LinearEquiv.arrowCongr
          (LinearEquiv.refl L (L ⊗[M] (⋀[M]^(A.d - 1) (CPM.X (-1)))))
          ((lidEquivBC (A := M) (B := L)).toLinearEquiv) ≪≫ₗ
        LinearEquiv.arrowCongr
          (exteriorPower.baseChangeEquiv M (CPM.X (-1)) L (A.d - 1))
          (LinearEquiv.refl L L))).toModuleIso
  let dw : ModuleCat.of L ((⋀[L]^A.d (L ⊗[M] (CPM.X 0))) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) (L ⊗[M] (CPM.X (-1))))) ≅
      ModuleCat.of L ((⋀[L]^A.d (CP.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) (CP.X (-1)))) :=
    (TensorProduct.congr (w0.toLinearEquiv.exteriorPower A.d)
      ((w1.toLinearEquiv.exteriorPower (A.d - 1)).symm.dualMap)).toModuleIso
  let t1 : ModuleCat.of L ((⋀[L]^A.d (CP.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) (CP.X (-1)))) ≅
      ModuleCat.of L (L ⊗[M] ((⋀[M]^A.d (CPM.X 0)) ⊗[M]
        Module.Dual M (⋀[M]^(A.d - 1) (CPM.X (-1))))) :=
    ((detCongrOfIso ηP).symm ≪≫ₗ
      (affineTwoTermDetSpaceBaseChange hCPM
        (hasTwoTermProjectiveRanks_extendScalars hCPM)).symm).toModuleIso
  have hsymLin := congrArg LinearEquiv.symm hlin
  simp only [LinearEquiv.trans_symm] at hsymLin
  have htail2 : (F.mapIso dw).symm ≪≫ (F.mapIso (eDet ≪≫ dd)).symm =
      F.mapIso t1 ≪≫ F.mapIso eDet.symm := by
    rw [← Functor.mapIso_symm, ← Functor.mapIso_symm, Iso.trans_symm,
      ← Functor.mapIso_trans, ← Functor.mapIso_trans]
    refine congrArg F.mapIso ?_
    rw [← Iso.trans_assoc]
    refine congrArg (· ≪≫ eDet.symm) ?_
    rw [← linearEquiv_toModuleIso_symm, ← linearEquiv_toModuleIso_symm,
      ← linearEquiv_toModuleIso_trans]
    exact congrArg LinearEquiv.toModuleIso hsymLin
  let Gc := ((Scheme.Modules.pullbackCongr ht).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
          (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)).app Line[A]).symm) ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso α1
  let Tc := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap M L))).app
        (ModuleCat.of M ((⋀[M]^A.d (CPM.X 0)) ⊗[M]
          Module.Dual M (⋀[M]^(A.d - 1) (CPM.X (-1))))) ≪≫
      F.mapIso (eDet ≪≫ dd) ≪≫ F.mapIso dw
  have hGc : α = Gc ≪≫ Tc := by
    rw [htransport]
    rfl
  have hG : Gc = α ≪≫ Tc.symm := by
    rw [hGc]
    exact (Stacks.CategoryTheory.Iso.trans_trans_symm_cancel Gc Tc).symm
  refine Eq.trans hG ?_
  refine congrArg (fun t => α ≪≫ t) ?_
  rw [Iso.trans_symm, Iso.trans_symm, htail2]
  simp only [Iso.trans_assoc] <;> rfl

/-- Reassociation of the transported determinant comparison. -/
private theorem tower_assembly_aux {C : Type (u + 1)} [Category.{u} C]
    {X X' A P' B Y Y' Q' R Z : C}
    (p : X ≅ X') (a : X' ≅ A) (α : X ≅ P') (v : P' ≅ A) (m : A ≅ B)
    (b : Y ≅ B) (q : Y ≅ Y') (c : Y' ≅ Q') (w : Q' ≅ B)
    (d : Q' ≅ R) (β β2 : Z ≅ R) (t : P' ≅ R)
    (ha : p ≪≫ a = α ≪≫ v) (hb : b = q ≪≫ c ≪≫ w) (hβ : β = β2)
    (ht : v ≪≫ m ≪≫ w.symm ≪≫ d = t) :
    p ≪≫ (a ≪≫ m ≪≫ b.symm) ≪≫ q ≪≫ c ≪≫ d ≪≫ β2.symm =
      α ≪≫ t ≪≫ β.symm := by
  subst β
  calc
    p ≪≫ (a ≪≫ m ≪≫ b.symm) ≪≫ q ≪≫ c ≪≫ d ≪≫ β2.symm =
        ((p ≪≫ a) ≪≫ m ≪≫ b.symm) ≪≫ q ≪≫ c ≪≫ d ≪≫ β2.symm := by
      apply Iso.ext
      simp only [Iso.trans_hom, Category.assoc]
    _ = α ≪≫ t ≪≫ β2.symm := by
      rw [ha, hb]
      have h := congrArg Iso.hom ht
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc] at h
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc,
        Iso.inv_hom_id_assoc]
      simpa only [Category.assoc] using congrArg (fun z => α.hom ≫ z ≫ β2.inv) h

/-- An equality of linear equivalences gives the corresponding equality of module isomorphisms. -/
private theorem tower_iso_conj_aux {R X Y Z W : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
    (e : X ≃ₗ[R] Y) (a : Z ≃ₗ[R] X) (d : Z ≃ₗ[R] W) (bc : Y ≃ₗ[R] W)
    (h : e = a.symm ≪≫ₗ d ≪≫ₗ bc.symm) :
    e.toModuleIso = a.toModuleIso.symm ≪≫ d.toModuleIso ≪≫ bc.toModuleIso.symm := by
  rw [h]
  simp only [linearEquiv_toModuleIso_trans, linearEquiv_toModuleIso_symm, Iso.trans_assoc]

/-- Transfer a scalar-extension equality to the associated module isomorphisms. -/
private theorem tower_scalar_baseIso_aux
    {A B U V X Y : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
    [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]
    (m : U ≃ₗ[A] V) (a : X ≃ₗ[B] B ⊗[A] U) (d : X ≃ₗ[B] Y)
    (bc : B ⊗[A] V ≃ₗ[B] Y)
    (h : m.baseChange A B = a.symm ≪≫ₗ d ≪≫ₗ bc.symm) :
    (m.toModuleIso.toLinearEquiv.baseChange A B).toModuleIso =
      a.toModuleIso.symm ≪≫ d.toModuleIso ≪≫ bc.toModuleIso.symm := by
  have he : m.toModuleIso.toLinearEquiv = m := by ext x; rfl
  rw [he]
  exact tower_iso_conj_aux (m.baseChange A B) a d bc h

/-- Base change of a roof determinant, expressed as module isomorphisms. -/
private theorem tower_roof_baseIso_aux {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {K₁ K₂ T : CochainComplex (ModuleCat.{u} R) ℤ} {K₁' : CochainComplex (ModuleCat.{u} B) ℤ}
    {k l t₀ t₁ : ℕ}
    (hK₁ : HasTwoTermProjectiveRanks K₁ k (k - 1)) (hK₂ : HasTwoTermProjectiveRanks K₂ l (l - 1))
    (hT : HasTwoTermProjectiveRanks T t₀ t₁)
    (b : T ⟶ K₁) (c : T ⟶ K₂) (f : K₁ ⟶ K₂) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c)
    [QuasiIso ((cochainComplexExtendScalars R B).map b)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c)]
    [QuasiIso ((cochainComplexExtendScalars R B).map f)]
    (hK₁' : HasTwoTermProjectiveRanks K₁' k (k - 1))
    (hK₂' : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars R B).obj K₂) l (l - 1))
    (W : (cochainComplexExtendScalars R B).obj K₁ ≅ K₁')
    [QuasiIso ((cochainComplexExtendScalars R B).map b ≫ W.hom)]
    [QuasiIso ((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom)]
    (hb'₀ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f 0).hom)
    (hb'₁ : Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f (-1)).hom)
    (hc'₀ : Function.Surjective
      (((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom).f 0).hom)
    (hc'₁ : Function.Surjective
      (((cochainComplexExtendScalars R B).map c ≫ (Iso.refl _).hom).f (-1)).hom)
    (eU : (((⋀[B]^k (K₁'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(k - 1) (K₁'.X (-1)))) ≃ₗ[B]
      B ⊗[R] (((⋀[R]^k (K₁.X 0)) ⊗[R] Module.Dual R (⋀[R]^(k - 1) (K₁.X (-1)))))))
    (heU : eU = (TensorProduct.congr ((HomologicalComplex.Hom.isoApp W 0).toLinearEquiv.exteriorPower k)
        (((HomologicalComplex.Hom.isoApp W (-1)).toLinearEquiv.exteriorPower
          (k - 1)).symm.dualMap)).symm ≪≫ₗ
      (affineTwoTermDetSpaceBaseChange hK₁ (hasTwoTermProjectiveRanks_extendScalars hK₁)).symm) :
    let mIso : ModuleCat.of R ((⋀[R]^k (K₁.X 0)) ⊗[R]
          Module.Dual R (⋀[R]^(k - 1) (K₁.X (-1)))) ≅
        ModuleCat.of R ((⋀[R]^l (K₂.X 0)) ⊗[R]
          Module.Dual R (⋀[R]^(l - 1) (K₂.X (-1)))) :=
      (affineTwoTermDetIso hK₁ hK₂ hT b c hb₀ hb₁ hc₀ hc₁).toModuleIso
    let uIso : ModuleCat.of B ((⋀[B]^k (K₁'.X 0)) ⊗[B]
          Module.Dual B (⋀[B]^(k - 1) (K₁'.X (-1)))) ≅
        ModuleCat.of B (B ⊗[R] ((⋀[R]^k (K₁.X 0)) ⊗[R]
          Module.Dual R (⋀[R]^(k - 1) (K₁.X (-1))))) := eU.toModuleIso
    let dIso : ModuleCat.of B ((⋀[B]^k (K₁'.X 0)) ⊗[B]
          Module.Dual B (⋀[B]^(k - 1) (K₁'.X (-1)))) ≅
        ModuleCat.of B ((⋀[B]^l (((cochainComplexExtendScalars R B).obj K₂).X 0)) ⊗[B]
          Module.Dual B (⋀[B]^(l - 1) (((cochainComplexExtendScalars R B).obj K₂).X (-1)))) :=
      (affineTwoTermDetIso hK₁' hK₂' (hasTwoTermProjectiveRanks_extendScalars (B := B) hT)
        ((cochainComplexExtendScalars R B).map b ≫ W.hom)
        ((cochainComplexExtendScalars R B).map c) hb'₀ hb'₁ hc'₀ hc'₁).toModuleIso
    let bcIso : ModuleCat.of B (B ⊗[R] ((⋀[R]^l (K₂.X 0)) ⊗[R]
          Module.Dual R (⋀[R]^(l - 1) (K₂.X (-1))))) ≅
        ModuleCat.of B ((⋀[B]^l (((cochainComplexExtendScalars R B).obj K₂).X 0)) ⊗[B]
          Module.Dual B (⋀[B]^(l - 1) (((cochainComplexExtendScalars R B).obj K₂).X (-1)))) :=
      (affineTwoTermDetSpaceBaseChange hK₂ hK₂').toModuleIso
    (mIso.toLinearEquiv.baseChange R B).toModuleIso = uIso.symm ≪≫ dIso ≪≫ bcIso.symm := by
  intro mIso uIso dIso bcIso
  let dLin : ((⋀[B]^k (K₁'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(k - 1) (K₁'.X (-1)))) ≃ₗ[B]
      ((⋀[B]^l (((cochainComplexExtendScalars R B).obj K₂).X 0)) ⊗[B]
        Module.Dual B (⋀[B]^(l - 1) (((cochainComplexExtendScalars R B).obj K₂).X (-1)))) :=
    affineTwoTermDetIso hK₁' hK₂' (hasTwoTermProjectiveRanks_extendScalars (B := B) hT)
      ((cochainComplexExtendScalars R B).map b ≫ W.hom)
      ((cochainComplexExtendScalars R B).map c) hb'₀ hb'₁ hc'₀ hc'₁
  let bcLin : B ⊗[R] ((⋀[R]^l (K₂.X 0)) ⊗[R] Module.Dual R (⋀[R]^(l - 1) (K₂.X (-1)))) ≃ₗ[B]
      ((⋀[B]^l (((cochainComplexExtendScalars R B).obj K₂).X 0)) ⊗[B]
        Module.Dual B (⋀[B]^(l - 1) (((cochainComplexExtendScalars R B).obj K₂).X (-1)))) :=
    affineTwoTermDetSpaceBaseChange hK₂ hK₂'
  have hm : mIso.toLinearEquiv = affineTwoTermDetIso hK₁ hK₂ hT b c hb₀ hb₁ hc₀ hc₁ := by
    ext x
    rfl
  have hu : eU.toModuleIso = uIso := rfl
  have hd : dLin.toModuleIso = dIso := rfl
  have hbc : bcLin.toModuleIso = bcIso := rfl
  have hlin := detIso_tower_hbase_aux hK₁ hK₂ hT b c f hb₀ hb₁ hc₀ hc₁ H hK₁' hK₂' W
    hb'₀ hb'₁ hc'₀ hc'₁ eU heU
  have hmBase : mIso.toLinearEquiv.baseChange R B = eU.symm ≪≫ₗ dLin ≪≫ₗ bcLin.symm := by
    rw [hm]
    exact hlin
  clear_value mIso uIso dIso bcIso dLin bcLin
  have hh := tower_iso_conj_aux (R := B)
    (X := B ⊗[R] ((⋀[R]^k (K₁.X 0)) ⊗[R] Module.Dual R (⋀[R]^(k - 1) (K₁.X (-1)))))
    (Y := B ⊗[R] ((⋀[R]^l (K₂.X 0)) ⊗[R] Module.Dual R (⋀[R]^(l - 1) (K₂.X (-1)))))
    (Z := (⋀[B]^k (K₁'.X 0)) ⊗[B] Module.Dual B (⋀[B]^(k - 1) (K₁'.X (-1))))
    (W := (⋀[B]^l (((cochainComplexExtendScalars R B).obj K₂).X 0)) ⊗[B]
      Module.Dual B (⋀[B]^(l - 1) (((cochainComplexExtendScalars R B).obj K₂).X (-1))))
    (mIso.toLinearEquiv.baseChange R B) eU dLin bcLin hmBase
  rw [hu, hd, hbc] at hh
  exact hh

/-- Cancel a base-change equivalence in a composite of linear equivalences. -/
private theorem tower_linear_cancel_aux {R X Y Z W V : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
    [AddCommGroup V] [Module R V]
    (f : X ≃ₗ[R] Y) (c : Z ≃ₗ[R] Y) (e : Z ≃ₗ[R] W) (k : Y ≃ₗ[R] W)
    (j : W ≃ₗ[R] V) (tot : X ≃ₗ[R] V)
    (he : e = c ≪≫ₗ k) (h : (f ≪≫ₗ k) ≪≫ₗ j = tot) :
    ((f ≪≫ₗ c.symm) ≪≫ₗ e) ≪≫ₗ j = tot := by
  subst e
  ext x
  have hh := LinearEquiv.congr_fun h x
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hh

/-- Transport a composite equality of linear equivalences to module isomorphisms. -/
private theorem tower_linear_toIso_aux {R X Y Z W V : Type u} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]
    [AddCommGroup V] [Module R V]
    (f : X ≃ₗ[R] Y) (c : Z ≃ₗ[R] Y) (e : Z ≃ₗ[R] W)
    (j : W ≃ₗ[R] V) (tot : X ≃ₗ[R] V)
    (h : ((f ≪≫ₗ c.symm) ≪≫ₗ e) ≪≫ₗ j = tot) :
    f.toModuleIso ≪≫ c.toModuleIso.symm ≪≫ e.toModuleIso ≪≫ j.toModuleIso =
      tot.toModuleIso := by
  have hh := congrArg (fun t : X ≃ₗ[R] V => t.toModuleIso) h
  simpa only [linearEquiv_toModuleIso_trans, linearEquiv_toModuleIso_symm, Iso.trans_assoc] using hh

/-- Cancel the common change-of-scalars isomorphisms in a determinant composite. -/
private theorem tower_det_cancel_aux {C : Type (u + 1)} [Category.{u} C]
    {X A B D E F G H J : C}
    (a : X ≅ A) (s : A ≅ B) (t : B ≅ J) (d : X ≅ D)
    (e : E ≅ D) (f : E ≅ F) (z : E ≅ G) (g : F ≅ H) :
    (a ≪≫ s ≪≫ t) ≪≫ (t.symm ≪≫ s.symm ≪≫ a.symm ≪≫ d ≪≫ e.symm ≪≫ z) ≪≫
      (f.symm ≪≫ z).symm ≪≫ g = d ≪≫ e.symm ≪≫ f ≪≫ g := by
  apply Iso.ext
  simp

/-- The determinant comparison after pullback through an algebra map, reduced to
module-level base change and determinant composition. -/
private theorem tower_tilde_tail_aux {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {P Q : ModuleCat.{u} A} {X Y Z W : ModuleCat.{u} B}
    (m : P ≅ Q) (a : X ≅ ModuleCat.of B (B ⊗[A] P)) (d : X ≅ Y)
    (bc : ModuleCat.of B (B ⊗[A] Q) ≅ Y) (e : ModuleCat.of B (B ⊗[A] Q) ≅ Z)
    (e2 : Z ≅ W) (tot : X ≅ W)
    (hbase : (m.toLinearEquiv.baseChange A B).toModuleIso = a.symm ≪≫ d ≪≫ bc.symm)
    (hdet : (tilde.functor (CommRingCat.of B)).mapIso d ≪≫
      ((tilde.functor (CommRingCat.of B)).mapIso bc).symm ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso e ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso e2 =
      (tilde.functor (CommRingCat.of B)).mapIso tot) :
    let F := tilde.functor (CommRingCat.of B)
    let FM := tilde.functor (CommRingCat.of A)
    let PB := Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    let τ1 := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A B))).app P
    let τ2 := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A B))).app Q
    let κ1 := ModuleCat.extendScalarsAlgebraMapIso (S := B) P
    let κ2 := ModuleCat.extendScalarsAlgebraMapIso (S := B) Q
    (F.mapIso a ≪≫ (F.mapIso κ1).symm ≪≫ τ1.symm) ≪≫
      PB.mapIso (FM.mapIso m) ≪≫
      (F.mapIso (e.symm ≪≫ κ2.symm) ≪≫ τ2.symm).symm ≪≫ F.mapIso e2 = F.mapIso tot := by
  intro F FM PB τ1 τ2 κ1 κ2
  have hn : PB.mapIso (FM.mapIso m) = τ1 ≪≫
      F.mapIso ((ModuleCat.extendScalars (algebraMap A B)).mapIso m) ≪≫ τ2.symm :=
    hpulldet1gen (M := A) (L := B) P Q m
  have hm : (ModuleCat.extendScalars (algebraMap A B)).mapIso m =
      κ1 ≪≫ (m.toLinearEquiv.baseChange A B).toModuleIso ≪≫ κ2.symm := by
    have hconv : m.toLinearEquiv.toModuleIso = m := Iso.ext (by ext x; rfl)
    simpa only [hconv] using extendScalars_mapIso_baseChange (L := B) P Q m.toLinearEquiv
  rw [hn, hm, hbase]
  have hc := tower_det_cancel_aux (F.mapIso a) ((F.mapIso κ1).symm) τ1.symm
    (F.mapIso d) (F.mapIso bc) (F.mapIso e)
    ((F.mapIso κ2).symm ≪≫ τ2.symm) (F.mapIso e2)
  have hc' : (F.mapIso a ≪≫ (F.mapIso κ1).symm ≪≫ τ1.symm) ≪≫
      (τ1 ≪≫ F.mapIso (κ1 ≪≫ (a.symm ≪≫ d ≪≫ bc.symm) ≪≫ κ2.symm) ≪≫ τ2.symm) ≪≫
      (F.mapIso (e.symm ≪≫ κ2.symm) ≪≫ τ2.symm).symm ≪≫ F.mapIso e2 =
      F.mapIso d ≪≫ (F.mapIso bc).symm ≪≫ F.mapIso e ≪≫ F.mapIso e2 := by
    have hτ : τ1.symm.symm = τ1 := by apply Iso.ext; rfl
    have hκ : (F.mapIso κ1).symm.symm = F.mapIso κ1 := by apply Iso.ext; rfl
    simpa only [Functor.mapIso_trans, Functor.mapIso_symm, hτ, hκ, Iso.trans_assoc] using hc
  exact hc'.trans hdet

/-- Functorial form of the final categorical reassociation. -/
private theorem tower_functor_assembly_aux {C D : Type (u + 1)}
    [Category.{u} C] [Category.{u} D] (G : C ⥤ D)
    {X X' P' Y' Q' R Z : D} {U V W : C}
    (p : X ≅ X') (a : X' ≅ G.obj U) (i : U ≅ V) (b : W ≅ V)
    (α : X ≅ P') (v : P' ≅ G.obj U) (q : G.obj W ≅ Y') (c : Y' ≅ Q')
    (w : Q' ≅ G.obj V) (d : Q' ≅ R) (β β2 : Z ≅ R) (t : P' ≅ R)
    (ha : p ≪≫ a = α ≪≫ v) (hb : G.mapIso b = q ≪≫ c ≪≫ w) (hβ : β = β2)
    (ht : v ≪≫ G.mapIso i ≪≫ w.symm ≪≫ d = t) :
    p ≪≫ (a ≪≫ G.mapIso (i ≪≫ b.symm)) ≪≫ q ≪≫ c ≪≫ d ≪≫ β2.symm =
      α ≪≫ t ≪≫ β.symm := by
  have hmap : G.mapIso (i ≪≫ b.symm) = G.mapIso i ≪≫ (G.mapIso b).symm :=
    (Functor.mapIso_trans G i b.symm).trans
      (congrArg (fun z => G.mapIso i ≪≫ z) (Functor.mapIso_symm G b))
  calc
    _ = p ≪≫ (a ≪≫ (G.mapIso i ≪≫ (G.mapIso b).symm)) ≪≫ q ≪≫ c ≪≫ d ≪≫ β2.symm :=
      congrArg (fun z => p ≪≫ (a ≪≫ z) ≪≫ q ≪≫ c ≪≫ d ≪≫ β2.symm) hmap
    _ = α ≪≫ t ≪≫ β.symm := by
      simpa only [Iso.trans_assoc] using
        tower_assembly_aux p a α v (G.mapIso i) (G.mapIso b) q c w d β β2 t ha hb hβ ht

/-- Affine comparisons for composable extension lifts compose over an étale tower. -/
@[blueprint "affine_orientation_tower"]
theorem affCompTheta_tower
    {S C : Scheme.{u}} {f : C ⟶ S} {A D E : LCICurveChart f}
    {R K M L : Type u} [CommRing R] [CommRing K] [CommRing M] [CommRing L]
    [Algebra R K] [Algebra R M] [Algebra R L] [Algebra K M] [Algebra K L] [Algebra M L]
    [IsScalarTower R K M] [IsScalarTower R K L] [IsScalarTower R M L] [IsScalarTower K M L]
    [Algebra.Etale K M] [Algebra.Etale K L] [Algebra.Etale M L]
    {base : Spec (CommRingCat.of R) ⟶ S} [IsOpenImmersion base]
    (U : AffineLCIChartPresentation A (B := K) base)
    (T : AffineLCIChartPresentation D (B := M) base)
    (V : AffineLCIChartPresentation E (B := L) base)
    (r : D.W ⟶ A.W) (s : E.W ⟶ D.W)
    (hr : r ≫ A.e = D.e) (hs : s ≫ D.e = E.e)
    (h₁ : Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source = T.source ≫ r)
    (h₂ : Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫ T.source = V.source ≫ s)
    (h₃ : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source = V.source ≫ s ≫ r)
    (ht : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ U.source =
      Spec.map (CommRingCat.ofHom (algebraMap M L)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source))
    (g : U.extension.Hom T.extension) (j : T.extension.Hom V.extension) :
    affCompTheta U V (s ≫ r) h₃ (j.comp g) =
      ((Scheme.Modules.pullbackCongr ht).app Line[A] ≪≫
        ((Scheme.Modules.pullbackComp
          (Spec.map (CommRingCat.ofHom (algebraMap M L)))
          (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)).app Line[A]).symm) ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
        (affCompTheta U T r h₁ g) ≪≫
      ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
        T.source).app Line[D]) ≪≫ affCompTheta T V s h₂ j := by
  haveI : SmoothOfRelativeDimension A.d A.p := A.smooth
  haveI : SmoothOfRelativeDimension D.d D.p := D.smooth
  haveI : SmoothOfRelativeDimension E.d E.p := E.smooth
  haveI : Smooth A.p := SmoothOfRelativeDimension.smooth A.d A.p
  haveI : Smooth D.p := SmoothOfRelativeDimension.smooth D.d D.p
  haveI : Smooth E.p := SmoothOfRelativeDimension.smooth E.d E.p
  haveI : IsOpenImmersion U.source := U.sourceOpen
  haveI : IsOpenImmersion T.source := T.sourceOpen
  haveI : IsOpenImmersion V.source := V.sourceOpen
  haveI : IsOpenImmersion U.ambient := U.ambientOpen
  haveI : IsOpenImmersion T.ambient := T.ambientOpen
  haveI : IsOpenImmersion V.ambient := V.ambientOpen
  haveI : Algebra.Smooth R U.extension.Ring := U.smooth
  haveI : Algebra.Smooth R T.extension.Ring := T.smooth
  haveI : Algebra.Smooth R V.extension.Ring := V.smooth
  haveI : IsClosedImmersion E.i := E.regular.1
  haveI : IsClosedImmersion D.i := D.regular.1
  haveI : IsClosedImmersion A.i := A.regular.1
  symm
  let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
  let CP := HomologicalComplex.double
    (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L)) hRel
  let CQ := HomologicalComplex.double (ModuleCat.ofHom V.extension.cotangentComplex) hRel
  let F := tilde.functor (CommRingCat.of L)
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap K L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap M L))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap K M))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hAO3 := affine_orientation_comparison base (s ≫ r) A.p E.p A.d E.d A.positive E.positive
    A.i E.i A.regular E.regular A.conormalRank E.conormalRank U.source V.source h₃
    U.extension V.extension U.ambient V.ambient U.overBase V.overBase U.cartesian V.cartesian (j.comp g)
  obtain ⟨hCP, hCQ, hEP0₃, hEP1₃, hEQ0₃, hEQ1₃, hExt0₃, hExt1₃, hFP0₃, hFP1₃⟩ := hAO3.1
  haveI := hEP0₃
  haveI := hEP1₃
  haveI := hEQ0₃
  haveI := hEQ1₃
  haveI := hExt0₃
  haveI := hExt1₃
  haveI := hFP0₃
  haveI := hFP1₃
  obtain ⟨hCP1a, hCQmid, hEP0₁, hEP1₁, hEQ0₁, hEQ1₁, hExt0₁, hExt1₁, hFP0₁, hFP1₁, f1,
    hf1comp, hf1q, Tr1, t01, t11, hT1, mb1, mc1, hm1b, hm1c, b1, c1, hb1q, hc1q, hb10, hb11,
    hc10, hc11, hhom1⟩ := affine_comparison_data U T r h₁ g hRel
  haveI := hEP0₁
  haveI := hEP1₁
  haveI := hEQ0₁
  haveI := hEQ1₁
  haveI := hExt0₁
  haveI := hExt1₁
  haveI := hFP0₁
  haveI := hFP1₁
  obtain ⟨hhom1⟩ := hhom1
  haveI : QuasiIso f1 := hf1q
  haveI : QuasiIso b1 := hb1q
  haveI : QuasiIso c1 := hc1q
  obtain ⟨hCP2, hCQ2a, hEP0₂, hEP1₂, hEQ0₂, hEQ1₂, hExt0₂, hExt1₂, hFP0₂, hFP1₂, f2,
    hf2comp, hf2q, Tr2, t02, t12, hT2, mb2, mc2, hm2b, hm2c, b2, c2, hb2q, hc2q, hb20, hb21,
    hc20, hc21, hhom2⟩ := affine_comparison_data T V s h₂ j hRel
  haveI := hEP0₂
  haveI := hEP1₂
  haveI := hEQ0₂
  haveI := hEQ1₂
  haveI := hExt0₂
  haveI := hExt1₂
  haveI := hFP0₂
  haveI := hFP1₂
  obtain ⟨hhom2⟩ := hhom2
  haveI : QuasiIso f2 := hf2q
  haveI : QuasiIso b2 := hb2q
  haveI : QuasiIso c2 := hc2q
  let CPM := HomologicalComplex.double
    (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M)) hRel
  let CQmid := HomologicalComplex.double (ModuleCat.ofHom T.extension.cotangentComplex) hRel
  let CP2c := HomologicalComplex.double
    (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L)) hRel
  let CQ2c := HomologicalComplex.double (ModuleCat.ofHom V.extension.cotangentComplex) hRel
  haveI : Module.Projective M (CPM.X (-1)) := hCP1a.projective₁
  haveI : Module.Projective M (CQmid.X (-1)) := hCQmid.projective₁
  haveI : Module.Projective L (CP2c.X (-1)) := hCP2.projective₁
  haveI : Module.Projective L (CQ2c.X (-1)) := hCQ2a.projective₁
  haveI : Module.Finite M (CPM.X (-1)) := hCP1a.finite₁
  haveI : Module.Finite M (CQmid.X (-1)) := hCQmid.finite₁
  haveI : Module.Finite L (CP2c.X (-1)) := hCP2.finite₁
  haveI : Module.Finite L (CQ2c.X (-1)) := hCQ2a.finite₁
  haveI : Module.FinitePresentation M ((CPM.X (-1)).exteriorPower (A.d - 1)) :=
    Module.finitePresentation_of_projective M (⋀[M]^(A.d - 1) (CPM.X (-1)))
  haveI : Module.FinitePresentation M ((CQmid.X (-1)).exteriorPower (D.d - 1)) :=
    Module.finitePresentation_of_projective M (⋀[M]^(D.d - 1) (CQmid.X (-1)))
  haveI : Module.FinitePresentation L ((CP2c.X (-1)).exteriorPower (D.d - 1)) :=
    Module.finitePresentation_of_projective L (⋀[L]^(D.d - 1) (CP2c.X (-1)))
  haveI : Module.FinitePresentation L ((CQ2c.X (-1)).exteriorPower (E.d - 1)) :=
    Module.finitePresentation_of_projective L (⋀[L]^(E.d - 1) (CQ2c.X (-1)))
  have h1 := affCompTheta_spec U T r h₁ g hCP1a hCQmid g f1 Tr1 t01 t11 hT1
    mb1 mc1 hm1b hm1c b1 c1 hb10 hb11 hc10 hc11 hf1comp hhom1
  have h2 := affCompTheta_spec T V s h₂ j hCP2 hCQ2a j f2 Tr2 t02 t12 hT2
    mb2 mc2 hm2b hm2c b2 c2 hb20 hb21 hc20 hc21 hf2comp hhom2
  let FM := tilde.functor (CommRingCat.of M)
  haveI : Module.Finite M (CPM.X 0) := hCP1a.finite₀
  haveI : Module.Projective M (CPM.X 0) := hCP1a.projective₀
  haveI : Module.Finite M (CQmid.X 0) := hCQmid.finite₀
  haveI : Module.Projective M (CQmid.X 0) := hCQmid.projective₀
  haveI : Module.Finite L (CP2c.X 0) := hCP2.finite₀
  haveI : Module.Projective L (CP2c.X 0) := hCP2.projective₀
  haveI : Module.Finite L (CQ2c.X 0) := hCQ2a.finite₀
  haveI : Module.Projective L (CQ2c.X 0) := hCQ2a.projective₀
  haveI : Module.Finite L
      ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L))
        hRel).X (-1)) := hCP.finite₁
  haveI : Module.Projective L
      ((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L))
        hRel).X (-1)) := hCP.projective₁
  haveI : Module.FinitePresentation L
      (((HomologicalComplex.double (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L))
        hRel).X (-1)).exteriorPower (A.d - 1)) :=
    @Module.finitePresentation_of_projective L _ _ _ _
      (exteriorPower.instProjective _) exteriorPower.instFinite
  let N1 : Type u := (⋀[M]^A.d (CPM.X 0)) ⊗[M]
    Module.Dual M (⋀[M]^(A.d - 1) (CPM.X (-1)))
  let N2 : Type u := (⋀[M]^D.d (CQmid.X 0)) ⊗[M]
    Module.Dual M (⋀[M]^(D.d - 1) (CQmid.X (-1)))
  let det1 := affineTwoTermDetIso hCP1a hCQmid hT1 b1 c1 hb10 hb11 hc10 hc11
  let det2 := affineTwoTermDetIso hCP2 hCQ2a hT2 b2 c2 hb20 hb21 hc20 hc21
  let det1Iso : ModuleCat.of M N1 ≅ ModuleCat.of M N2 := det1.toModuleIso
  let det2Iso : ModuleCat.of L ((⋀[L]^D.d (CP2c.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) (CP2c.X (-1)))) ≅
      ModuleCat.of L ((⋀[L]^E.d (CQ2c.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(E.d - 1) (CQ2c.X (-1)))) := det2.toModuleIso
  -- Transport the first comparison and its roof along Spec(M → L).
  let ηP : (cochainComplexExtendScalars M L).obj CPM ≅ CP :=
    extendScalars_double_iso (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange M))
      (ModuleCat.ofHom (U.extension.cotangentComplex.baseChange L))
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso)
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _ ≪≫
        (TensorProduct.AlgebraTensorModule.cancelBaseChange K M L L _).toModuleIso)
      hRel (extendScalars_square_tower (ModuleCat.ofHom U.extension.cotangentComplex))
  let ηQ : (cochainComplexExtendScalars M L).obj CQmid ≅ CP2c :=
    extendScalars_double_iso (ModuleCat.ofHom T.extension.cotangentComplex)
      (ModuleCat.ofHom (T.extension.cotangentComplex.baseChange L))
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _)
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) _)
      hRel (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality _)
  have hCQmidB : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars M L).obj CQmid)
      D.d (D.d - 1) := hasTwoTermProjectiveRanks_extendScalars hCQmid
  have hT1B : HasTwoTermProjectiveRanks ((cochainComplexExtendScalars M L).obj Tr1)
      t01 t11 := hasTwoTermProjectiveRanks_extendScalars hT1
  haveI : QuasiIso ((cochainComplexExtendScalars M L).map f1) :=
    quasiIso_cochainComplexExtendScalars_map f1
  haveI : QuasiIso ((cochainComplexExtendScalars M L).map b1) :=
    quasiIso_cochainComplexExtendScalars_map b1
  haveI : QuasiIso ((cochainComplexExtendScalars M L).map c1) :=
    quasiIso_cochainComplexExtendScalars_map c1
  let f1B : CP ⟶ (cochainComplexExtendScalars M L).obj CQmid :=
    ηP.inv ≫ (cochainComplexExtendScalars M L).map f1
  let b1B : (cochainComplexExtendScalars M L).obj Tr1 ⟶ CP :=
    (cochainComplexExtendScalars M L).map b1 ≫ ηP.hom
  let c1B : (cochainComplexExtendScalars M L).obj Tr1 ⟶
      (cochainComplexExtendScalars M L).obj CQmid :=
    (cochainComplexExtendScalars M L).map c1
  haveI : QuasiIso f1B :=
    inferInstanceAs (QuasiIso (ηP.inv ≫ (cochainComplexExtendScalars M L).map f1))
  haveI : QuasiIso b1B :=
    inferInstanceAs (QuasiIso ((cochainComplexExtendScalars M L).map b1 ≫ ηP.hom))
  haveI : QuasiIso c1B :=
    inferInstanceAs (QuasiIso ((cochainComplexExtendScalars M L).map c1))
  have hb1B0 : Function.Surjective (b1B.f 0).hom :=
    surjective_extendScalars_comp ηP b1 0 hb10
  have hb1B1 : Function.Surjective (b1B.f (-1)).hom :=
    surjective_extendScalars_comp ηP b1 (-1) hb11
  have hc1B0 : Function.Surjective (c1B.f 0).hom :=
    cochainComplex_extendScalars_map_surjective c1 0 hc10
  have hc1B1 : Function.Surjective (c1B.f (-1)).hom :=
    cochainComplex_extendScalars_map_surjective c1 (-1) hc11
  have hhom1B : Nonempty (Homotopy (b1B ≫ f1B) c1B) :=
    extendScalars_homotopy_comp_aux ηP f1 b1 c1 hhom1
  let eU : ((⋀[L]^A.d (CP.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) (CP.X (-1)))) ≃ₗ[L]
      (L ⊗[M] ((⋀[M]^A.d (CPM.X 0)) ⊗[M] Module.Dual M (⋀[M]^(A.d - 1) (CPM.X (-1))))) :=
    (detCongrOfIso ηP).symm ≪≫ₗ
      (affineTwoTermDetSpaceBaseChange hCP1a
        (hasTwoTermProjectiveRanks_extendScalars hCP1a)).symm
  let eD : (L ⊗[M] ((⋀[M]^D.d (CQmid.X 0)) ⊗[M]
        Module.Dual M (⋀[M]^(D.d - 1) (CQmid.X (-1))))) ≃ₗ[L]
      ((⋀[L]^D.d (CP2c.X 0)) ⊗[L] Module.Dual L (⋀[L]^(D.d - 1) (CP2c.X (-1)))) :=
    affineTwoTermDetSpaceBaseChange hCQmid (hasTwoTermProjectiveRanks_extendScalars hCQmid) ≪≫ₗ
      detCongrOfIso ηQ
  haveI : QuasiIso ((cochainComplexExtendScalars M L).map b1 ≫ ηP.hom) :=
    inferInstanceAs (QuasiIso b1B)
  haveI : QuasiIso ((cochainComplexExtendScalars M L).map c1 ≫ (Iso.refl _).hom) :=
    inferInstanceAs (QuasiIso c1B)
  let τ1 := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
    (CommRingCat.ofHom (algebraMap M L))).app (ModuleCat.of M N1)
  let τ2 := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
    (CommRingCat.ofHom (algebraMap M L))).app (ModuleCat.of M N2)
  let κ1 := ModuleCat.extendScalarsAlgebraMapIso (S := L) (ModuleCat.of M N1)
  let κ2 := ModuleCat.extendScalarsAlgebraMapIso (S := L) (ModuleCat.of M N2)
  let uIso : ModuleCat.of L ((⋀[L]^A.d (CP.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) (CP.X (-1)))) ≅
      ModuleCat.of L (L ⊗[M] N1) := eU.toModuleIso
  let dIso : ModuleCat.of L ((⋀[L]^D.d (CP2c.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) (CP2c.X (-1)))) ≅
      ModuleCat.of L (L ⊗[M] N2) := eD.symm.toModuleIso
  let up := F.mapIso uIso ≪≫ (F.mapIso κ1).symm ≪≫ τ1.symm
  let down := F.mapIso (dIso ≪≫ κ2.symm) ≪≫ τ2.symm
  let P := (Scheme.Modules.pullbackCongr ht).app Line[A] ≪≫
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
      (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ U.source)).app Line[A]).symm
  let Q := (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap M L)))
    T.source).app Line[D]
  let PB := Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))
  let baseIso : ModuleCat.of L (L ⊗[M] N1) ≅ ModuleCat.of L (L ⊗[M] N2) :=
    (det1Iso.toLinearEquiv.baseChange M L).toModuleIso
  let detB := affineTwoTermDetIso hCP hCQmidB hT1B b1B c1B hb1B0 hb1B1 hc1B0 hc1B1
  let bc := affineTwoTermDetSpaceBaseChange hCQmid hCQmidB
  let detBIso : ModuleCat.of L ((⋀[L]^A.d (CP.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) (CP.X (-1)))) ≅
      ModuleCat.of L ((⋀[L]^D.d (((cochainComplexExtendScalars M L).obj CQmid).X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) (((cochainComplexExtendScalars M L).obj CQmid).X (-1)))) :=
    detB.toModuleIso
  let bcIso : ModuleCat.of L (L ⊗[M] N2) ≅
      ModuleCat.of L ((⋀[L]^D.d (((cochainComplexExtendScalars M L).obj CQmid).X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) (((cochainComplexExtendScalars M L).obj CQmid).X (-1)))) :=
    bc.toModuleIso
  let eIso : ModuleCat.of L (L ⊗[M] N2) ≅
      ModuleCat.of L ((⋀[L]^D.d (CP2c.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) (CP2c.X (-1)))) := eD.toModuleIso
  have hbasecat : baseIso = uIso.symm ≪≫ detBIso ≪≫ bcIso.symm :=
    tower_roof_baseIso_aux hCP1a hCQmid hT1 b1 c1 f1 hb10 hb11 hc10 hc11 hhom1
      hCP hCQmidB ηP hb1B0 hb1B1
      (surjective_comp_refl_hom ((cochainComplexExtendScalars M L).map c1) 0 hc1B0)
      (surjective_comp_refl_hom ((cochainComplexExtendScalars M L).map c1) (-1) hc1B1)
      eU rfl
  obtain ⟨hex3, _⟩ := hAO3.2 hCP hCQ
  obtain ⟨f3, hfcomp, hfQ, Tr, t0, t1, hT, mb, mc, hm_b, hm_c, b, c, hbq, hcq,
    hb0, hb1, hc0, hc1, hhom⟩ := hex3
  obtain ⟨hhom⟩ := hhom
  haveI : QuasiIso f3 := hfQ
  haveI : QuasiIso b := hbq
  haveI : QuasiIso c := hcq
  have h3 := affCompTheta_spec U V (s ≫ r) h₃ (j.comp g) hCP hCQ (j.comp g) f3 Tr t0 t1 hT
    mb mc hm_b hm_c b c hb0 hb1 hc0 hc1 hfcomp hhom
  let detAll := affineTwoTermDetIso hCP hCQ hT b c hb0 hb1 hc0 hc1
  let detAllIso : ModuleCat.of L ((⋀[L]^A.d (CP.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(A.d - 1) (CP.X (-1)))) ≅
      ModuleCat.of L ((⋀[L]^E.d (CQ.X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(E.d - 1) (CQ.X (-1)))) := detAll.toModuleIso
  let α1 := affineTowerAlpha1 (M := M) U hRel
  let β1 := affineTowerBeta1 T hRel
  let α2 := affineTowerAlpha1 (M := L) T hRel
  let β2 := affineTowerBeta1 V hRel
  let α := affineTowerAlpha1 (M := L) U hRel
  let β := affineTowerBeta1 V hRel
  have h1' : affCompTheta U T r h₁ g =
      α1 ≪≫ FM.mapIso det1Iso ≪≫ β1.symm := h1
  have h2' : affCompTheta T V s h₂ j =
      α2 ≪≫ F.mapIso det2Iso ≪≫ β2.symm := h2
  have h3' : affCompTheta U V (s ≫ r) h₃ (j.comp g) =
      α ≪≫ F.mapIso detAllIso ≪≫ β.symm := h3
  have hαT := tower_halphaT_aux U hRel ht hCP1a α α1 rfl rfl
  have hβT := tower_hbetaT_aux T hRel hCQmid β1 α2
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap M L))).app
      (ModuleCat.of M ((⋀[M]^D.d (CQmid.X 0)) ⊗[M]
        Module.Dual M (⋀[M]^(D.d - 1) (CQmid.X (-1)))))).symm rfl rfl rfl rfl
  have hβ : β = β2 := rfl
  have ha : P ≪≫ PB.mapIso α1 = α ≪≫ up := hαT
  have hb : PB.mapIso β1 = Q ≪≫ α2 ≪≫ down := hβT
  have hchain : Nonempty (Homotopy ((f1B ≫ ηQ.hom) ≫ f2) f3) :=
    tower_homotopy_aux U.extension T.extension V.extension g j (j.comp g) hRel ηP ηQ _ _ rfl rfl
      f1 f2 f3 hf1comp hf2comp hfcomp
  have hdet := detIso_trans_det hCP hCQmidB hCP2 hCQ2a hT1B hT2 hT
    b1B c1B f1B hb1B0 hb1B1 hc1B0 hc1B1 hhom1B.some ηQ
    b2 c2 f2 hb20 hb21 hc20 hc21 hhom2 b c f3 hb0 hb1 hc0 hc1 hhom hchain
  have heD : eD = bc ≪≫ₗ detCongrOfIso ηQ := rfl
  have hdet' : (detB ≪≫ₗ detCongrOfIso ηQ) ≪≫ₗ det2 = detAll := hdet
  have hlin : ((detB ≪≫ₗ bc.symm) ≪≫ₗ eD) ≪≫ₗ det2 = detAll :=
    tower_linear_cancel_aux (R := L)
      (X := (⋀[L]^A.d (CP.X 0)) ⊗[L] Module.Dual L (⋀[L]^(A.d - 1) (CP.X (-1))))
      (Y := (⋀[L]^D.d (((cochainComplexExtendScalars M L).obj CQmid).X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) (((cochainComplexExtendScalars M L).obj CQmid).X (-1))))
      (Z := L ⊗[M] N2)
      (W := (⋀[L]^D.d (CP2c.X 0)) ⊗[L] Module.Dual L (⋀[L]^(D.d - 1) (CP2c.X (-1))))
      (V := (⋀[L]^E.d (CQ.X 0)) ⊗[L] Module.Dual L (⋀[L]^(E.d - 1) (CQ.X (-1))))
      detB bc eD (detCongrOfIso ηQ) det2 detAll heD hdet'
  have hdetcat : F.mapIso detBIso ≪≫ (F.mapIso bcIso).symm ≪≫ F.mapIso eIso ≪≫
      F.mapIso det2Iso = F.mapIso detAllIso := by
    have hh := tower_linear_toIso_aux (R := L)
      (X := (⋀[L]^A.d (CP.X 0)) ⊗[L] Module.Dual L (⋀[L]^(A.d - 1) (CP.X (-1))))
      (Y := (⋀[L]^D.d (((cochainComplexExtendScalars M L).obj CQmid).X 0)) ⊗[L]
        Module.Dual L (⋀[L]^(D.d - 1) (((cochainComplexExtendScalars M L).obj CQmid).X (-1))))
      (Z := L ⊗[M] N2)
      (W := (⋀[L]^D.d (CP2c.X 0)) ⊗[L] Module.Dual L (⋀[L]^(D.d - 1) (CP2c.X (-1))))
      (V := (⋀[L]^E.d (CQ.X 0)) ⊗[L] Module.Dual L (⋀[L]^(E.d - 1) (CQ.X (-1))))
      detB bc eD det2 detAll hlin
    have hh' := congrArg F.mapIso hh
    simpa only [Functor.mapIso_trans, Functor.mapIso_symm] using hh' 
  have htail : up ≪≫ PB.mapIso (FM.mapIso det1Iso) ≪≫ down.symm ≪≫
      F.mapIso det2Iso = F.mapIso detAllIso := by
    have he : eIso.symm = dIso := by
      dsimp only [eIso, dIso]
      apply Iso.ext
      rfl
    have hh := tower_tilde_tail_aux det1Iso uIso detBIso bcIso eIso det2Iso detAllIso
      hbasecat hdetcat
    simpa only [up, down, τ1, τ2, κ1, κ2, he] using hh
  rw [h1', h2', h3']
  simp only [Functor.mapIso_trans, Functor.mapIso_symm]
  change P ≪≫ (PB.mapIso α1 ≪≫ PB.mapIso (FM.mapIso det1Iso ≪≫ β1.symm)) ≪≫
      Q ≪≫ α2 ≪≫ F.mapIso det2Iso ≪≫ β2.symm = α ≪≫ F.mapIso detAllIso ≪≫ β.symm
  as_aux_lemma =>
    exact tower_functor_assembly_aux PB P (PB.mapIso α1) (FM.mapIso det1Iso) β1 α up Q α2
      down (F.mapIso det2Iso) β β2 (F.mapIso detAllIso) ha hb hβ htail
end HodgeAtoms

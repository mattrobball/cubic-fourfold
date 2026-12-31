module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
import all TauCeti.CategoryTheory.Monoidal.Closed.Functor
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism_dual_bidual_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism_dual_section_compatibility
public import Hironaka.Scheme.Modules.IdealSheafFinite
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import TauCeti.Topology.Sheaves.Presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible


public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.exists"]
theorem exists_section_preserving_isomorphism (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (L : X.Modules)
      (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L)
      (s : O ⟶ L) [Mono s]
      (I : X.IdealSheafData) (hI : I.IsEffectiveCartierIdeal)
      (τ : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ≅ I.toModules),
      let inclusion : I.toModules ⟶ O :=
        (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι
      let sigma : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ⟶ O :=
        (MonoidalClosed.pre s).app O ≫ (MonoidalClosed.unitIsoSelf (X := O)).hom
      sigma = τ.hom ≫ inclusion →
      let canonical : O ⟶ (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O :=
        MonoidalClosed.curry' inclusion
      ∃ φ : (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O ≅ L,
      canonical ≫ φ.hom = s := by
  classical
  intro mon mc O L hL s hs I hI τ inclusion sigma hσ canonical
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L := hL
  have hdouble : IsIso (TauCeti.doubleDualMap L) :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.dual_bidual_isomorphism» X L hL
  letI : IsIso (TauCeti.doubleDualMap L) := hdouble
  let φ : (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O ≅ L :=
    ((@MonoidalClosed.internalHom X.Modules (inferInstance) mon).mapIso τ.op).app O ≪≫
      (asIso (TauCeti.doubleDualMap L)).symm
  let oldInclusion : I.toModules ⟶ O :=
    (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage I.toSubmodule.ι
  have hincl : inclusion = oldInclusion :=
    I.sheafLift_ι _ _
  have hσ' :
      ((@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance) mon.toMonoidalCategoryStruct
          ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O)).inv ≫
        whiskerRight s ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O) ≫
        (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O) =
      τ.hom ≫ oldInclusion := by
    rw [← hincl, ← hσ]
    dsimp [sigma]
    rw [MonoidalClosed.unitIsoSelf_hom]
    erw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
      MonoidalClosed.id_tensor_pre_app_comp_ev]
  refine ⟨φ, ?_⟩
  dsimp only [canonical]
  rw [hincl]
  exact «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.dual_section_compatibility» X L s I hI τ hdouble hσ'

private theorem dualIdeal_hom_ext {R : Type u} [CommRing R]
    {P : Type u} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    {N : Type u} [AddCommGroup N] [Module R N] [Module.Flat R N]
    (j : P →ₗ[R] R) (hj : Function.Injective j)
    (f g : Module.Dual R P →ₗ[R] N)
    (h : f j = g j) : f = g := by
  classical
  let eP : P ≃ₗ[R] Module.Dual R (Module.Dual R P) := Module.evalEquiv R P
  let eH : TensorProduct R P N ≃ₗ[R] (Module.Dual R P →ₗ[R] N) :=
    (TensorProduct.congr eP (LinearEquiv.refl R N)) ≪≫ₗ
      dualTensorHomEquiv R (Module.Dual R P) N
  let q : TensorProduct R P N →ₗ[R] N :=
    (LinearMap.applyₗ (R := R) j).comp eH.toLinearMap
  have hq : q = (TensorProduct.lid R N).toLinearMap.comp (j.rTensor N) := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul p n => simp [q, eH, eP]
    | add x y hx hy => simp [hx, hy]
  have hqinj : Function.Injective q := by
    rw [hq]
    exact (TensorProduct.lid R N).injective.comp
      (Module.Flat.rTensor_preserves_injective_linearMap j hj)
  apply eH.symm.injective
  apply hqinj
  simpa [q] using h

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.ideal_image.affine_section_image.affine_ideal_invertible"]
theorem effectiveCartier_ideal_affine_invertible {X : Scheme.{u}} (J : X.IdealSheafData)
    (_hJ : J.IsEffectiveCartierIdeal) (U : X.affineOpens) :
    Module.Invertible Γ(X, U) (J.ideal U) := by
  letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X J.toModules :=
    HodgeAtoms.«ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf.ideal_dual_is_invertible.effective_cartier_ideal_module_is_invertible» J _hJ
  have hPullback : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Spec Γ(X, U))
      ((Scheme.Modules.pullback U.2.fromSpec).obj J.toModules) := by
    infer_instance
  have hRestrict : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Spec Γ(X, U)) (J.toModules.restrict U.2.fromSpec) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec Γ(X, U))).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback U.2.fromSpec).app J.toModules).symm hPullback
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf (Spec Γ(X, U)) :=
    ⟨J.toModules.restrict U.2.fromSpec, hRestrict⟩
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Spec Γ(X, U)) L.obj := hRestrict
  have hSections : Module.Invertible Γ(X, U)
      Γ(J.toModules.restrict U.2.fromSpec, ⊤) := by
    change Module.Invertible Γ(X, U)
      (AlgebraicGeometry.moduleSpecΓFunctor.obj L.obj)
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.invertible_moduleSpecΓ L
  letI : Module.Invertible Γ(X, U)
      Γ(J.toModules.restrict U.2.fromSpec, ⊤) := hSections
  exact Module.Invertible.congr
    ((Scheme.Modules.fromSpecSectionsEquiv (X := X) (U := U.val) J.toModules U.2).symm.trans
      (J.toModulesSectionsEquiv U))

private theorem invertible_module_affine_sections {X : Scheme.{u}} (L : X.Modules)
    (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L)
    (U : X.affineOpens) : Module.Invertible Γ(X, U) Γ(L, U) := by
  letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L := hL
  have hPullback : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Spec Γ(X, U)) ((Scheme.Modules.pullback U.2.fromSpec).obj L) := by
    infer_instance
  have hRestrict : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Spec Γ(X, U)) (L.restrict U.2.fromSpec) :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec Γ(X, U))).prop_of_iso
      ((Scheme.Modules.restrictFunctorIsoPullback U.2.fromSpec).app L).symm hPullback
  let L' : TauCeti.AlgebraicGeometry.InvertibleSheaf (Spec Γ(X, U)) :=
    ⟨L.restrict U.2.fromSpec, hRestrict⟩
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Spec Γ(X, U)) L'.obj := hRestrict
  have hSections : Module.Invertible Γ(X, U) Γ(L.restrict U.2.fromSpec, ⊤) := by
    change Module.Invertible Γ(X, U)
      (AlgebraicGeometry.moduleSpecΓFunctor.obj L'.obj)
    exact TauCeti.AlgebraicGeometry.InvertibleSheaf.invertible_moduleSpecΓ L'
  letI : Module.Invertible Γ(X, U) Γ(L.restrict U.2.fromSpec, ⊤) := hSections
  exact Module.Invertible.congr
    ((Scheme.Modules.fromSpecSectionsEquiv (X := X) (U := U.val) L U.2).symm)

-- Synchronous elaboration lets the proof reuse the definitional-equality checks already made
-- while elaborating the statement; elaborated separately they exceed the heartbeat limit.
set_option Elab.async false in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the native affine restriction comparison with restriction on sections.
This subordinate Prop proof remains explicitly unfinished. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.ideal_image.affine_section_image.affine_hom_sections.affine_internal_hom_sections_comparison"]
theorem affine_restriction_comparison_on_sections (X : Scheme.{u}) (U : X.affineOpens)
    [IsOpenImmersion U.2.fromSpec] (M : X.Modules) (s : Γ(M, U)) :
    let G : U.val.toScheme.Modules ⥤ (Spec Γ(X, U)).Modules :=
      Scheme.Modules.restrictFunctor U.2.isoSpec.inv
    let N : U.val.toScheme.Modules :=
      (Scheme.Modules.overEquiv (X := X) U.val).functor.obj (M.over U.val)
    let C : U.val.toScheme.Modules := M.restrict U.val.ι
    let A : (Spec Γ(X, U)).Modules := G.obj N
    let B : (Spec Γ(X, U)).Modules := M.restrict U.2.fromSpec
    let eOver : N ≅ C :=
      (Scheme.Modules.overFunctorEquiv (X := X) U.val).app M
    let eComp : B ≅ G.obj C :=
      (Scheme.Modules.restrictFunctorComp (X := Spec Γ(X, U)) (Y := U.val.toScheme)
        (Z := X) U.2.isoSpec.inv U.val.ι).app M
    let E : A ≅ B := G.mapIso eOver ≪≫ eComp.symm
    let r : Γ(M, U) → Γ(A, ⊤) :=
      M.presheaf.map (homOfLE (U.val.ι_image_le (U.2.isoSpec.inv ''ᵁ ⊤))).op
    Scheme.Modules.Hom.app (X := Spec Γ(X, U)) E.inv ⊤
      (Scheme.Modules.fromSpecSectionsEquiv (X := X) (U := U.val) M U.2 s) = r s := by
  intro G N C A B eOver eComp E r
  have hG {P Q : U.val.toScheme.Modules} (α : P ⟶ Q) :
      ((G.map α).app ⊤) = α.app (U.2.isoSpec.inv ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)) := by
    have h := Scheme.Modules.restrictFunctor_map_app_restrictAppIso_hom U.2.isoSpec.inv α ⊤
    simp only [Scheme.Modules.restrictAppIso, Iso.refl_hom, Category.comp_id,
      Category.id_comp] at h
    exact h
  have hE : E.inv = eComp.hom ≫ G.map eOver.inv := rfl
  rw [hE, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hG]
  erw [show Scheme.Modules.Hom.app eComp.hom ⊤ = _ from
    Scheme.Modules.restrictFunctorComp_hom_app_app (U := ⊤) U.2.isoSpec.inv U.val.ι M]
  have hO : ∀ (V : U.val.toScheme.Opens) (x : Γ(M, U.val.ι ''ᵁ V)),
      eOver.inv.app V x = (x : Γ(N, V)) := fun V x => rfl
  refine (hO _ _).trans ?_
  erw [Scheme.Modules.fromSpecSectionsEquiv_apply]
  rw [Scheme.Modules.restrictAppIso, Iso.refl_inv]
  erw [ConcreteCategory.id_apply]
  exact (ConcreteCategory.comp_apply _ _ s).symm.trans
    (ConcreteCategory.congr_hom (M.presheaf.map_comp _ _).symm s)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.ideal_image.affine_section_image.affine_hom_sections.affine_ideal_hom_sections_linear_equiv"]
theorem affine_ideal_hom_sections_linear_equiv (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (J : X.IdealSheafData) (_hJ : J.IsEffectiveCartierIdeal),
      let _inclusionJ : J.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage J.toSubmodule.ι
      ∀ U : X.affineOpens,
        ∀ f : J.ideal U →ₗ[Γ(X, U)] Γ(X, U),
          ∃! φ : J.toModules.over (U : X.Opens) ⟶ O.over U,
            ∀ x : J.ideal U,
              (φ.val.app (op (Over.mk (𝟙 (U : X.Opens)))))
                ((J.toModulesSectionsEquiv U).symm x) = f x := by
  classical
  intro mon mc O J hJ _inclusionJ U f
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  let A := J.toModules.restrict U.2.fromSpec
  let B := O.restrict U.2.fromSpec
  let G := Scheme.Modules.restrictFunctor U.2.isoSpec.inv
  have hu : ∀ M, IsIso ((Scheme.Modules.restrictAdjunction U.2.isoSpec.inv).unit.app M) := by
    intro M
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro V
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    have heq : U.2.isoSpec.inv ''ᵁ U.2.isoSpec.inv ⁻¹ᵁ V = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq]
    have : IsIso (homOfLE (U.2.isoSpec.inv.image_preimage_le V)) :=
      homOfLE_isIso_of_eq _ heq
    exact CategoryTheory.Functor.map_isIso M.presheaf _
  have hunit := NatIso.isIso_of_isIso_app
    (Scheme.Modules.restrictAdjunction U.2.isoSpec.inv).unit
  let FF := (Scheme.Modules.restrictAdjunction U.2.isoSpec.inv).fullyFaithfulLOfIsIsoUnit
  let H := (Scheme.Modules.overEquiv (U : X.Opens)).functor ⋙ G
  let FFH := (Scheme.Modules.overEquiv (U : X.Opens)).fullyFaithfulFunctor.comp FF
  let eM (M : X.Modules) : H.obj (M.over U) ≅ M.restrict U.2.fromSpec :=
    G.mapIso ((Scheme.Modules.overFunctorEquiv (U : X.Opens)).app M) ≪≫
      ((Scheme.Modules.restrictFunctorComp U.2.isoSpec.inv U.val.ι).app M).symm
  let e₁ : (J.toModules.over (U : X.Opens) ⟶ O.over U) ≃ (A ⟶ B) :=
    FFH.homEquiv.trans (Iso.homCongr (eM J.toModules) (eM O))
  have : IsIso A.fromTildeΓ := J.isIso_fromTildeΓ_toModules U.2
  let e₂ : (A ⟶ B) ≃ (moduleSpecΓFunctor.obj A ⟶ moduleSpecΓFunctor.obj B) :=
    (Iso.homCongr (asIso A.fromTildeΓ).symm (Iso.refl B)).trans
      ((tilde.adjunction (R := Γ(X, U))).homEquiv _ B)
  have he₂ (α : A ⟶ B) : e₂ α = moduleSpecΓFunctor.map α := by
    change (tilde.adjunction (R := Γ(X, U))).homEquiv _ B
      (A.fromTildeΓ ≫ α) = moduleSpecΓFunctor.map α
    rw [Adjunction.homEquiv_unit]
    erw [CategoryTheory.Functor.map_comp, ← Category.assoc]
    have ht := (tilde.adjunction (R := Γ(X, U))).right_triangle_components A
    change (tilde.adjunction (R := Γ(X, U))).unit.app (moduleSpecΓFunctor.obj A) ≫
      moduleSpecΓFunctor.map A.fromTildeΓ = 𝟙 _ at ht
    erw [ht, Category.id_comp]
  let a : J.ideal U ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj A :=
    (J.toModulesSectionsEquiv U).symm.trans (Scheme.Modules.fromSpecSectionsEquiv J.toModules U.2)
  let b : Γ(X, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj B :=
    Scheme.Modules.fromSpecSectionsEquiv O U.2
  let e := e₁.trans (e₂.trans (ModuleCat.homEquiv.trans
    (LinearEquiv.arrowCongr a.symm b.symm).toEquiv))
  let W : X.Opens := U.val.ι ''ᵁ (U.2.isoSpec.inv ''ᵁ ⊤)
  have hW : W ≤ U := U.val.ι_image_le _
  have ht (M : X.Modules) (s : Γ(M, U)) :
      (eM M).inv.app ⊤ (Scheme.Modules.fromSpecSectionsEquiv M U.2 s) =
        M.presheaf.map (homOfLE hW).op s := affine_restriction_comparison_on_sections X U M s
  have he (φ : J.toModules.over (U : X.Opens) ⟶ O.over U) (x : J.ideal U) :
      e φ x = (φ.val.app (op (Over.mk (𝟙 (U : X.Opens)))))
        ((J.toModulesSectionsEquiv U).symm x) := by
    change b.symm ((e₂ (e₁ φ)).hom (a x)) = _
    rw [he₂]
    apply b.injective
    rw [LinearEquiv.apply_symm_apply]
    change (eM O).hom.app ⊤ ((H.map φ).app ⊤ ((eM J.toModules).inv.app ⊤ (a x))) = _
    apply (ConcreteCategory.bijective_of_isIso ((eM O).inv.app ⊤)).1
    have hc (z) : (eM O).inv.app ⊤ ((eM O).hom.app ⊤ z) = z := by
      change ((eM O).hom ≫ (eM O).inv).app ⊤ z = z
      simp
    rw [hc]
    change (H.map φ).app ⊤ ((eM J.toModules).inv.app ⊤
      (Scheme.Modules.fromSpecSectionsEquiv J.toModules U.2 ((J.toModulesSectionsEquiv U).symm x))) =
        (eM O).inv.app ⊤ (Scheme.Modules.fromSpecSectionsEquiv O U.2
          ((φ.val.app (op (Over.mk (𝟙 (U : X.Opens))))) ((J.toModulesSectionsEquiv U).symm x)))
    rw [ht, ht]
    exact PresheafOfModules.naturality_apply φ.val
      (Over.homMk (homOfLE hW) : Over.mk (homOfLE hW) ⟶ Over.mk (𝟙 (U : X.Opens))).op
      ((J.toModulesSectionsEquiv U).symm x)
  refine ⟨e.symm f, ?_, ?_⟩
  · intro x
    rw [← he, Equiv.apply_symm_apply]
  · intro φ hφ
    apply e.injective
    rw [Equiv.apply_symm_apply]
    ext x
    exact (he φ x).trans (hφ x)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.ideal_image.affine_section_image.affine_hom_sections.canonical_ideal_section_restricts_to_inclusion"]
theorem canonical_ideal_section_restricts_to_inclusion (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (J : X.IdealSheafData) (_hJ : J.IsEffectiveCartierIdeal),
      let inclusionJ : J.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage J.toSubmodule.ι
      let canonicalJ : O ⟶
          (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O :=
        (@ihom.adjunction X.Modules (inferInstance) mon J.toModules
          (mc.closed J.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct J.toModules).hom ≫ inclusionJ)
      ∀ U : X.affineOpens,
        let sectionU :=
          ((@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O).presheaf.map
            (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op
            (canonicalJ.app ⊤ (1 : Γ(X, ⊤)))
        J.toModules.ihomObjEquiv O U sectionU = inclusionJ.over U := by
  have ihom_forget_comparison
      {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
      [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
      (R : Sheaf J CommRingCat.{u})
      (M N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
      (SheafOfModules.ihomCompForgetIso (R := R) M).hom.app N =
        ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).ihomComparison M).app N := by
    let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
    rw [Monoidal.Reflective.ihomComparison_app_eq_ihomComparisonUnitIso_inv adj]
    simp only [SheafOfModules.ihomCompForgetIso, NatIso.ofComponents_hom_app,
      TauCeti.SheafOfModules.ihomCompForgetIsoApp, Iso.trans_hom, Iso.symm_hom,
      Iso.app_inv, TauCeti.SheafOfModules.ihomForgetRestrictScalarsIdIso,
      Functor.mapIso_hom, asIso_hom]
    have hh (P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
        (TauCeti.SheafOfModules.forgetRestrictScalarsIdIso (R := R)).hom.app P =
          𝟙 P.val := by
      ext W z
      rfl
    have hi (P : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R)) :
        (TauCeti.SheafOfModules.forgetRestrictScalarsIdIso (R := R)).inv.app P =
          𝟙 P.val := by
      ext W z
      rfl
    simp only [Iso.symm_hom, Iso.app_hom, hh, hi]
    erw [MonoidalClosed.pre_id, NatTrans.id_app, CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Category.comp_id]
    rfl
  intro mon mc O J hJ inclusionJ canonicalJ U sectionU
  let R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u} := X.sheaf
  let F := SheafOfModules.forget X.ringCatSheaf
  let : F.LaxMonoidal := TauCeti.SheafOfModules.forgetLaxMonoidal R
  have hcomp := ihom_forget_comparison R J.toModules O
  have hunc : J.toModules ◁ canonicalJ ≫ (ihom.ev J.toModules).app O =
      (ρ_ J.toModules).hom ≫ inclusionJ := by
    rw [← MonoidalClosed.uncurry_eq]
    exact ((ihom.adjunction J.toModules).homEquiv O O).symm_apply_apply _
  have htrans : F.map canonicalJ ≫ (F.ihomComparison J.toModules).app O =
      MonoidalClosed.curry ((ρ_ (F.obj J.toModules)).hom ≫ F.map inclusionJ) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, CategoryTheory.Functor.uncurry_ihomComparison,
      CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc,
      ← F.map_comp, hunc, F.map_comp, MonoidalClosed.uncurry_curry]
    have hε : CategoryTheory.Functor.LaxMonoidal.ε F = 𝟙 _ :=
      TauCeti.SheafOfModules.forget_ε (R := R)
    have hu := CategoryTheory.Functor.LaxMonoidal.right_unitality F J.toModules
    rw [hε, MonoidalCategory.whiskerLeft_id, Category.id_comp] at hu
    exact congrArg (fun f => f ≫ F.map inclusionJ) hu.symm
  have ht : canonicalJ.val ≫
      (SheafOfModules.ihomCompForgetIso (R := R) J.toModules).hom.app O =
      MonoidalClosed.curry ((ρ_ J.toModules.val).hom ≫ inclusionJ.val) := by
    erw [hcomp]
    exact htrans
  have hsec : sectionU = canonicalJ.app U (1 : Γ(X, U)) := by
    have hn := PresheafOfModules.naturality_apply canonicalJ.val
      (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op (1 : Γ(X, ⊤))
    change canonicalJ.app U (X.presheaf.map _ (1 : Γ(X, ⊤))) = sectionU at hn
    simpa only [map_one] using hn.symm
  apply SheafOfModules.Hom.ext
  ext V m
  obtain ⟨⟨V, _, g⟩⟩ := V
  have hformula := SheafOfModules.ihomObjEquiv_apply_app
    (C := X.Opens) (R := R) J.toModules O (U : X.Opens) sectionU g m
  erw [hformula]
  let p := MonoidalClosed.curry ((ρ_ J.toModules.val).hom ≫ inclusionJ.val)
  have hp := congrArg (fun α : O.val ⟶ (ihom J.toModules.val).obj O.val =>
    α.app (op (U : X.Opens)) (1 : Γ(X, U))) ht
  change (((SheafOfModules.ihomCompForgetIso (R := R) J.toModules).hom.app O).app
    (op (U : X.Opens))) (canonicalJ.app U (1 : Γ(X, U))) =
      p.app (op (U : X.Opens)) (1 : Γ(X, U)) at hp
  erw [hsec, hp]
  have hn := PresheafOfModules.naturality_apply p g.op (1 : Γ(X, U))
  change p.app (op V) (X.presheaf.map g.op (1 : Γ(X, U))) = _ at hn
  rw [map_one] at hn
  erw [← hn]
  have he := MonoidalClosed.uncurry_curry ((ρ_ J.toModules.val).hom ≫ inclusionJ.val)
  rw [MonoidalClosed.uncurry_eq] at he
  have hev := congrArg (fun α : J.toModules.val ⊗ O.val ⟶ O.val =>
    α.app (op V) (m ⊗ₜ[Γ(X, V)] (1 : Γ(X, V)))) he
  change ((ihom.ev J.toModules.val).app O.val).app
    (op V) (m ⊗ₜ[Γ(X, V)] p.app' (op V) (1 : Γ(X, V))) = inclusionJ.val.app' (op V) m
  change ((ihom.ev J.toModules.val).app O.val).app' (op V)
    ((J.toModules.val ◁ p).app' (op V) (m ⊗ₜ[Γ(X, V)] (1 : Γ(X, V)))) =
      inclusionJ.val.app' (op V)
        ((ρ_ J.toModules.val).hom.app' (op V) (m ⊗ₜ[Γ(X, V)] (1 : Γ(X, V)))) at hev
  erw [PresheafOfModulesOfCommRing.whiskerLeft_app,
    PresheafOfModulesOfCommRing.rightUnitor_hom_app] at hev
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply] at hev
  erw [one_smul] at hev
  exact hev

/-- On an affine open `U`, the sections of `Hom(J, 𝒪_X)` are the `Γ(X, U)`-linear maps
`J(U) → Γ(X, U)`, and the restriction of the canonical section is the inclusion
`J(U) ⊆ Γ(X, U)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.ideal_image.affine_section_image.affine_hom_sections"]
theorem ihom_ideal_affine_sections_equiv (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (J : X.IdealSheafData) (_hJ : J.IsEffectiveCartierIdeal),
      let inclusionJ : J.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage J.toSubmodule.ι
      let canonicalJ : O ⟶
          (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O :=
        (@ihom.adjunction X.Modules (inferInstance) mon J.toModules
          (mc.closed J.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct J.toModules).hom ≫ inclusionJ)
      ∀ U : X.affineOpens,
        ∃ e : Γ((@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O,
            U) ≃ₗ[Γ(X, U)] (J.ideal U →ₗ[Γ(X, U)] Γ(X, U)),
          e (((@ihom X.Modules (inferInstance) mon J.toModules
              (mc.closed J.toModules)).obj O).presheaf.map
                (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op
                  (canonicalJ.app ⊤ (1 : Γ(X, ⊤)))) = (J.ideal U).subtype := by
  classical
  intro mon mc O J hJ inclusionJ canonicalJ U
  let R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u} := X.sheaf
  let H := (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O
  let q : Γ(H, U) →ₗ[Γ(X, U)] (J.ideal U →ₗ[Γ(X, U)] Γ(X, U)) :=
    { toFun := fun t =>
        { toFun := fun x => (J.toModules.ihomObjEquiv O U t).val.app
            (op (Over.mk (𝟙 (U : X.Opens)))) ((J.toModulesSectionsEquiv U).symm x)
          map_add' := fun x y => by
            erw [map_add, map_add]
            rfl
          map_smul' := fun r x => by
            rw [map_smul]
            exact ((J.toModules.ihomObjEquiv O U t).val.app
              (op (Over.mk (𝟙 (U : X.Opens))))).hom.map_smul r _ }
      map_add' := by
        intro a b
        ext x
        exact SheafOfModules.ihomObjEquiv_add_app (R := R) J.toModules O
          (U : X.Opens) a b (𝟙 _) ((J.toModulesSectionsEquiv U).symm x)
      map_smul' := by
        intro r a
        ext x
        have h := SheafOfModules.ihomObjEquiv_smul_app (R := R) J.toModules O
          (U : X.Opens) r a (𝟙 _) ((J.toModulesSectionsEquiv U).symm x)
        erw [op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at h
        exact h }
  have hq : Function.Bijective q := by
    constructor
    · intro a b hab
      apply (J.toModules.ihomObjEquiv O U).injective
      obtain ⟨φ, _, hφ⟩ := affine_ideal_hom_sections_linear_equiv X J hJ U (q a)
      apply (hφ _ (fun _ => rfl)).trans
      apply (hφ _ _).symm
      intro x
      exact (congrArg (fun f => f x) hab).symm
    · intro f
      obtain ⟨φ, hφ, _⟩ := affine_ideal_hom_sections_linear_equiv X J hJ U f
      refine ⟨(J.toModules.ihomObjEquiv O U).symm φ, ?_⟩
      ext x
      change ((J.toModules.ihomObjEquiv O U
        ((J.toModules.ihomObjEquiv O U).symm φ)).val.app
          (op (Over.mk (𝟙 (U : X.Opens))))) ((J.toModulesSectionsEquiv U).symm x) = f x
      rw [Equiv.apply_symm_apply]
      exact hφ x
  refine ⟨LinearEquiv.ofBijective q hq, ?_⟩
  ext x
  change ((J.toModules.ihomObjEquiv O U _).val.app
    (op (Over.mk (𝟙 (U : X.Opens))))) ((J.toModulesSectionsEquiv U).symm x) = x.val
  rw [canonical_ideal_section_restricts_to_inclusion X J hJ U]
  rfl

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.unique"]
theorem unique_section_preserving_morphism (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (L : X.Modules)
      (hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L)
      (s : O ⟶ L) [Mono s]
      (I : X.IdealSheafData) (hI : I.IsEffectiveCartierIdeal)
      (φ ψ : (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O ⟶ L),
      let inclusion : I.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage I.toSubmodule.ι
      let canonical : O ⟶ (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O :=
        MonoidalClosed.curry' inclusion
      (canonical ≫ φ = s) →
      (canonical ≫ ψ = s) → φ = ψ := by
  classical
  intro mon mc O L hL s hs I hI φ ψ inclusion canonical hφ hψ
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L := hL
  let H := (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O
  apply (Scheme.Modules.toPresheaf X).map_injective
  apply TopCat.Sheaf.hom_ext (B := fun U : X.affineOpens => U.1) H.presheaf
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj (show SheafOfModules X.ringCatSheaf from L))
    (by rw [Subtype.range_coe_subtype]; exact X.isBasis_affineOpens)
  intro U
  ext m
  obtain ⟨e, he⟩ := ihom_ideal_affine_sections_equiv X I hI U
  let sectionU := H.presheaf.map
    (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op
    (canonical.app ⊤ (1 : Γ(X, ⊤)))
  have hcanonU : sectionU = canonical.app U (1 : Γ(X, U)) := by
    have hn := PresheafOfModules.naturality_apply canonical.val
      (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op (1 : Γ(X, ⊤))
    change canonical.app U (X.presheaf.map _ (1 : Γ(X, ⊤))) = sectionU at hn
    simpa only [map_one] using hn.symm
  have hcanon : e (canonical.app U (1 : Γ(X, U))) = (I.ideal U).subtype := by
    rw [← hcanonU]
    exact he
  have hφsec : φ.app U (canonical.app U (1 : Γ(X, U))) = s.app U (1 : Γ(X, U)) := by
    have hh := congrArg (fun t : O ⟶ L => t.app U) hφ
    rw [Scheme.Modules.Hom.comp_app] at hh
    have hh' := congrArg (fun k => k (1 : Γ(X, U))) hh
    exact hh'
  have hψsec : ψ.app U (canonical.app U (1 : Γ(X, U))) = s.app U (1 : Γ(X, U)) := by
    have hh := congrArg (fun t : O ⟶ L => t.app U) hψ
    rw [Scheme.Modules.Hom.comp_app] at hh
    have hh' := congrArg (fun k => k (1 : Γ(X, U))) hh
    exact hh'
  let f : Module.Dual Γ(X, U) (I.ideal U) →ₗ[Γ(X, U)] Γ(L, U) :=
    (φ.val.app (op (U : X.Opens))).hom.comp e.symm.toLinearMap
  let g : Module.Dual Γ(X, U) (I.ideal U) →ₗ[Γ(X, U)] Γ(L, U) :=
    (ψ.val.app (op (U : X.Opens))).hom.comp e.symm.toLinearMap
  have hf : f (I.ideal U).subtype = s.app U (1 : Γ(X, U)) := by
    change φ.app U (e.symm (I.ideal U).subtype) = _
    rw [← hcanon, e.symm_apply_apply]
    exact hφsec
  have hg : g (I.ideal U).subtype = s.app U (1 : Γ(X, U)) := by
    change ψ.app U (e.symm (I.ideal U).subtype) = _
    rw [← hcanon, e.symm_apply_apply]
    exact hψsec
  letI : Module.Invertible Γ(X, U) (I.ideal U) :=
    effectiveCartier_ideal_affine_invertible I hI U
  letI : Module.Invertible Γ(X, U) Γ(L, U) :=
    invertible_module_affine_sections (X := X) L hL U
  have hfg : f = g :=
    dualIdeal_hom_ext (I.ideal U).subtype (I.ideal U).subtype_injective f g (hf.trans hg.symm)
  have hm : f (e m) = g (e m) := by rw [hfg]
  have h1 : f (e m) = (φ.val.app (op (U : X.Opens))).hom m :=
    congrArg (φ.val.app (op (U : X.Opens))).hom (e.symm_apply_apply m)
  have h2 : g (e m) = (ψ.val.app (op (U : X.Opens))).hom m :=
    congrArg (ψ.val.app (op (U : X.Opens))).hom (e.symm_apply_apply m)
  rw [h1, h2] at hm
  exact hm

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.ideal_image.affine_section_image"]
theorem section_preserving_ideal_affine_image (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (L : X.Modules) (s : O ⟶ L)
      (J : X.IdealSheafData) (_hJ : J.IsEffectiveCartierIdeal)
      (ψ : (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O ≅ L),
      let inclusionJ : J.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage J.toSubmodule.ι
      let canonicalJ : O ⟶
          (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O :=
        (@ihom.adjunction X.Modules (inferInstance) mon J.toModules
          (mc.closed J.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct J.toModules).hom ≫ inclusionJ)
      canonicalJ ≫ ψ.hom = s →
      ∀ U : X.affineOpens,
        Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
          φ (L.presheaf.map
            (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op
              (s.app ⊤ (1 : Γ(X, ⊤))))) = J.ideal U := by
  classical
  intro mon mc O L s J hJ ψ inclusionJ canonicalJ hs U
  obtain ⟨e, he⟩ := ihom_ideal_affine_sections_equiv X J hJ U
  have := effectiveCartier_ideal_affine_invertible J hJ U
  -- linear maps on sections over `U` induced by `ψ`
  let ψU : _ ≃ₗ[Γ(X, U)] Γ(L, U) :=
    { toFun := fun x => ψ.hom.app U x
      invFun := fun y => ψ.inv.app U y
      map_add' := fun x y => (ψ.hom.app U).hom.map_add x y
      map_smul' := fun r x => Scheme.Modules.Hom.app_smul ψ.hom r x
      left_inv := fun x => by
        change (ψ.hom ≫ ψ.inv).app U x = x
        simp
      right_inv := fun y => by
        change (ψ.inv ≫ ψ.hom).app U y = y
        simp }
  -- the restricted section `s` is the image under `ψ` of the restricted canonical section
  have hsec : L.presheaf.map (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op
      (s.app ⊤ (1 : Γ(X, ⊤))) =
        ψU (e.symm (J.ideal U).subtype) := by
    rw [← he, LinearEquiv.symm_apply_apply, ← hs]
    change (ψ.hom.mapPresheaf.app (op ⊤) ≫ L.presheaf.map _) (canonicalJ.app ⊤ (1 : Γ(X, ⊤))) =
      (((@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O).presheaf.map _ ≫ ψ.hom.mapPresheaf.app (op (U : X.Opens))) (canonicalJ.app ⊤ (1 : Γ(X, ⊤)))
    rw [ψ.hom.mapPresheaf.naturality]
  -- the set of values of dual functionals is invariant under linear equivalences
  have hrange : ∀ {M N : Type u} [AddCommGroup M] [Module Γ(X, U) M] [AddCommGroup N] [Module Γ(X, U) N]
      (f : M ≃ₗ[Γ(X, U)] N) (m : M),
      Set.range (fun φ : Module.Dual Γ(X, U) N => φ (f m)) =
        Set.range (fun φ : Module.Dual Γ(X, U) M => φ m) := by
    intro M N _ _ _ _ f m
    ext x
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨φ ∘ₗ f.toLinearMap, rfl⟩
    · rintro ⟨φ, rfl⟩
      exact ⟨φ ∘ₗ f.symm.toLinearMap, by simp⟩
  rw [hsec, hrange ψU, hrange e.symm]
  -- the commutative-algebra core: for a finite projective ideal `I`, the values at the
  -- inclusion `I → R` of all linear functionals on `Hom(I, R)` generate `I`
  set I : Ideal Γ(X, U) := J.ideal U
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨φ, rfl⟩
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' Γ(X, U) I
    obtain ⟨h, hh⟩ := Module.projective_lifting_property f LinearMap.id hf
    let a : Fin n → I := fun i => f (fun j => if i = j then 1 else 0)
    have hsub : I.subtype = ∑ i, (a i : Γ(X, U)) • (LinearMap.proj i ∘ₗ h) := by
      ext x
      have hx : f (h x) = x := LinearMap.congr_fun hh x
      conv_lhs => rw [← hx]
      rw [LinearMap.pi_apply_eq_sum_univ f (h x)]
      simp [a, mul_comm]
    show φ I.subtype ∈ I
    rw [hsub, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact I.mul_mem_right _ (a i).2
  · intro x hx
    apply Ideal.subset_span
    exact ⟨LinearMap.applyₗ ⟨x, hx⟩, rfl⟩

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.ideal_image.affine_dual_image_reference"]
theorem dual_section_affine_image_reference (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (L : X.Modules)
      (_hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L)
      (s : O ⟶ L) [Mono s]
      (I : X.IdealSheafData) (_hI : I.IsEffectiveCartierIdeal)
      (τ : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ≅ I.toModules),
      let inclusion : I.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage I.toSubmodule.ι
      let sigma : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ⟶ O := by
        simpa only [Functor.comp_obj, Functor.id_obj] using
          ((@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance) mon.toMonoidalCategoryStruct
              ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O)).inv ≫
            whiskerRight s ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O) ≫
              (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O)
      sigma = τ.hom ≫ inclusion →
      ∀ U : X.affineOpens,
        Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
          φ (L.presheaf.map
            (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op
              (s.app ⊤ (1 : Γ(X, ⊤))))) = I.ideal U := by
  intro mon mc O L hL s _ I hI τ inclusion sigma hsig U
  have hincl : (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι = inclusion :=
    I.sheafLift_ι _ _
  have hsig' :
      (MonoidalClosed.pre s).app O ≫ (MonoidalClosed.unitIsoSelf (X := O)).hom =
        τ.hom ≫ ((HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι) := by
    rw [hincl, MonoidalClosed.unitIsoSelf_hom]
    erw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
      MonoidalClosed.id_tensor_pre_app_comp_ev]
    exact hsig
  obtain ⟨φ, hφ⟩ := exists_section_preserving_isomorphism X L hL s I hI τ hsig'
  rw [hincl] at hφ
  exact section_preserving_ideal_affine_image X L s I hI φ hφ U

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism.ideal_image"]
theorem section_preserving_divisor_has_canonical_embedded_ideal (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (L : X.Modules)
      (_hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L)
      (s : O ⟶ L)
      (J : X.IdealSheafData) (_hJ : J.IsEffectiveCartierIdeal)
      (ψ : (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O ≅ L),
      let inclusionJ : J.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage J.toSubmodule.ι
      let canonicalJ : O ⟶
          (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O :=
        (@ihom.adjunction X.Modules (inferInstance) mon J.toModules
          (mc.closed J.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct J.toModules).hom ≫ inclusionJ)
      canonicalJ ≫ ψ.hom = s →
      let F : ∀ U : X.affineOpens, Ideal Γ(X, U) := fun U =>
        Ideal.span (Set.range fun φ : Module.Dual Γ(X, U) Γ(L, U) =>
          φ (L.presheaf.map
            (homOfLE (show (U : X.Opens) ≤ ⊤ from le_top)).op
              (s.app ⊤ (1 : Γ(X, ⊤)))))
      let K : X.IdealSheafData := Scheme.IdealSheafData.ofIdeals F
      J.toSubmodule = K.toSubmodule ∧ J.subscheme = K.subscheme := by
  classical
  intro mon mc O L _hL s J _hJ ψ inclusionJ canonicalJ hpres F K
  have hF : F = J.ideal := funext fun U =>
    section_preserving_ideal_affine_image X L s J _hJ ψ hpres U
  have hK : K = J := by
    dsimp [K]
    rw [hF]
    exact Scheme.IdealSheafData.ofIdeals_ideal J
  exact ⟨congrArg (fun Q : X.IdealSheafData => Q.toSubmodule) hK.symm,
    congrArg (fun Q : X.IdealSheafData => Q.subscheme) hK.symm⟩

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.section_divisor_split.regular_section_divisor.section_isomorphism"]
theorem section_isomorphism (X : Scheme.{u}) :
    let mon : MonoidalCategory X.Modules := TauCeti.SheafOfModules.monoidalCategory X.sheaf
    let mc : MonoidalClosed X.Modules := TauCeti.SheafOfModules.monoidalClosed X.sheaf
    letI : MonoidalCategory X.Modules := mon
    letI : MonoidalClosed X.Modules := mc
    let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
    ∀ (L : X.Modules)
      (_hL : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L)
      (s : O ⟶ L) [Mono s]
      (I : X.IdealSheafData) (_hI : I.IsEffectiveCartierIdeal)
      (τ : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ≅ I.toModules),
      let inclusion : I.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage I.toSubmodule.ι
      let sigma : (@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O ⟶ O := by
        simpa only [Functor.comp_obj, Functor.id_obj] using
          ((@MonoidalCategoryStruct.leftUnitor X.Modules (inferInstance) mon.toMonoidalCategoryStruct
              ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O)).inv ≫
            whiskerRight s ((@ihom X.Modules (inferInstance) mon L (mc.closed L)).obj O) ≫ (@ihom.ev X.Modules (inferInstance) mon L (mc.closed L)).app O)
      sigma = τ.hom ≫ inclusion →
      let canonical : O ⟶ (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O :=
        (@ihom.adjunction X.Modules (inferInstance) mon I.toModules
          (mc.closed I.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct I.toModules).hom ≫ inclusion)
      (∃! φ : (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O ⟶ L,
        canonical ≫ φ = s) ∧
      (∀ φ : (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O ⟶ L,
        canonical ≫ φ = s → IsIso φ) ∧
      (∀ (J : X.IdealSheafData) (_hJ : J.IsEffectiveCartierIdeal)
        (ψ : (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O ≅ L),
        let inclusionJ : J.toModules ⟶ O :=
          (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage J.toSubmodule.ι
        ((@ihom.adjunction X.Modules (inferInstance) mon J.toModules
            (mc.closed J.toModules)).homEquiv O O
              ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
                mon.toMonoidalCategoryStruct J.toModules).hom ≫
                inclusionJ)) ≫ ψ.hom = s →
          J.toSubmodule = I.toSubmodule ∧ J.subscheme = I.subscheme) := by
  intro mon mc O L _hL s hs I _hI τ inclusion sigma hτ canonical
  have hincl : (HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι = inclusion :=
    I.sheafLift_ι _ _
  have hτ' :
      (MonoidalClosed.pre s).app O ≫ (MonoidalClosed.unitIsoSelf (X := O)).hom =
        τ.hom ≫ ((HodgeAtoms.sheafToModulesIso I).inv ≫ I.sheafι) := by
    rw [hincl, MonoidalClosed.unitIsoSelf_hom]
    erw [MonoidalCategory.leftUnitor_inv_naturality_assoc,
      MonoidalClosed.id_tensor_pre_app_comp_ev]
    exact hτ
  have hexists :
      ∃ φ : (@ihom X.Modules (inferInstance) mon I.toModules (mc.closed I.toModules)).obj O ≅ L,
        canonical ≫ φ.hom = s := by
    obtain ⟨φ, hφ⟩ := exists_section_preserving_isomorphism X L _hL s I _hI τ hτ'
    rw [hincl] at hφ
    exact ⟨φ, hφ⟩
  have huniq := unique_section_preserving_morphism X L _hL s I _hI
  have himage :
    ∀ (J : X.IdealSheafData) (_hJ : J.IsEffectiveCartierIdeal)
      (ψ : (@ihom X.Modules (inferInstance) mon J.toModules (mc.closed J.toModules)).obj O ≅ L),
      let inclusionJ : J.toModules ⟶ O :=
        (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage J.toSubmodule.ι
      (((@ihom.adjunction X.Modules (inferInstance) mon J.toModules
          (mc.closed J.toModules)).homEquiv O O
            ((@MonoidalCategoryStruct.rightUnitor X.Modules (inferInstance)
              mon.toMonoidalCategoryStruct J.toModules).hom ≫ inclusionJ)) ≫ ψ.hom = s) →
        J.toSubmodule = I.toSubmodule ∧ J.subscheme = I.subscheme := by
    intro J hJ ψ inclusionJ hψ
    have hIaff := dual_section_affine_image_reference X L _hL s I _hI τ hτ
    have hJaff := section_preserving_ideal_affine_image X L s J hJ ψ hψ
    have hIdeals : J.ideal = I.ideal := funext fun U => (hJaff U).symm.trans (hIaff U)
    have hJI : J = I := Scheme.IdealSheafData.ext hIdeals
    exact ⟨congrArg (fun Q : X.IdealSheafData => Q.toSubmodule) hJI,
      congrArg (fun Q : X.IdealSheafData => Q.subscheme) hJI⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := hexists
    refine ⟨φ.hom, hφ, ?_⟩
    intro ψ hψ
    exact (huniq φ.hom ψ hφ hψ).symm
  · intro φ hφ
    obtain ⟨φ₀, hφ₀⟩ := hexists
    have heq : φ = φ₀.hom := huniq φ φ₀.hom hφ hφ₀
    rw [heq]
    infer_instance
  · exact himage

module

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_vanishing
public import Mathlib.RingTheory.Etale.Kaehler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_mem_range
import Mathlib.RingTheory.RingHom.Etale

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.EtaleDiffLF

universe u

section AffineDecomp

private lemma sectionwiseValue_spec_map_eval {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U) (r : Γ(B, U))
    (q_UV : ((sectionPairFunctor (schemeStackHom p) hB hY).obj (affineOpenEtaleObj hUaff)).obj.obj
      (op (affineOpenEtaleObj hVaff)))
    (hqφ : q_UV.1 = ObjectProperty.homMk (yoneda.map (Spec.map (p.appLE U V eVU)))) :
    let s_r : globalFunctions (yoneda.obj (Spec Γ(B, U))) :=
      (representedGlobalSectionsEvaluation (Spec Γ(B, U))).symm
        ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r)
    (sectionwiseValue (schemeStackHom p) hB hY (affineOpenEtaleObj hUaff) s_r).hom.app
      (op (affineOpenEtaleObj hVaff)) q_UV =
      etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r) := by
  intro s_r
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  let V_et := affineOpenEtaleObj hVaff
  rw [etaleOpenSectionsEquiv_apply]
  have hsv : (sectionwiseValue (schemeStackHom p) hB hY (affineOpenEtaleObj hUaff) s_r).hom.app
      (op V_et) q_UV =
      ((toSheafify JY (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app (op V_et)).hom
        (globalFunctionsMap q_UV.1.hom s_r) := rfl
  rw [hsv, hqφ]
  congr 1
  apply (representedGlobalSectionsEvaluation (Spec Γ(Y, V))).injective
  rw [RingEquiv.apply_symm_apply]
  have hspec : (Spec.map (p.appLE U V eVU)).appTop.hom ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r) =
      (Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r) :=
    congrArg (fun f : Γ(B, U) ⟶ Γ(Spec Γ(Y, V), ⊤) => f.hom r)
      (Scheme.ΓSpecIso_inv_naturality (p.appLE U V eVU)).symm
  rw [← hspec]
  have ht := s_r.2
    (j := Functor.elementsMk (yoneda.obj (Spec Γ(B, U))) (op (Spec Γ(B, U))) (𝟙 _))
    (j' := Functor.elementsMk (yoneda.obj (Spec Γ(B, U))) (op (Spec Γ(Y, V)))
      (Spec.map (p.appLE U V eVU)))
    { hom := (Spec.map (p.appLE U V eVU)).op, map_val := Category.comp_id (Spec.map (p.appLE U V eVU)) }
  change (globalFunctionsMap (yoneda.map (Spec.map (p.appLE U V eVU))) s_r).1
      (Functor.elementsMk (yoneda.obj (Spec Γ(Y, V))) (op (Spec Γ(Y, V))) (𝟙 _)) =
    (Spec.map (p.appLE U V eVU)).appTop.hom ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r)
  erw [globalFunctionsMap_apply_val]
  have h1 : s_r.1 ((NatTrans.mapElements (yoneda.map (Spec.map (p.appLE U V eVU)))).obj
        (Functor.elementsMk (yoneda.obj (Spec Γ(Y, V))) (op (Spec Γ(Y, V))) (𝟙 _))) =
      s_r.1 (Functor.elementsMk (yoneda.obj (Spec Γ(B, U))) (op (Spec Γ(Y, V)))
        (Spec.map (p.appLE U V eVU))) := by
    congr 1
  rw [h1]
  exact ht.symm.trans (congrArg (Spec.map (p.appLE U V eVU)).appTop.hom
    (RingEquiv.apply_symm_apply (representedGlobalSectionsEvaluation (Spec Γ(B, U))) _))

private def schemeSquareStrongTransIso {S₁ S₂ Y B : Scheme.{u}}
    (a : S₁ ⟶ S₂) (b : S₂ ⟶ B) (c : S₁ ⟶ Y) (p : Y ⟶ B) (h : a ≫ b = c ≫ p) :
    ((Pseudofunctor.ofPresheafMap (yoneda.map a) :
        (ofAlgSpace (AlgSpace.ofScheme.obj S₁)).toSchPseudofunctor ⟶
          (ofAlgSpace (AlgSpace.ofScheme.obj S₂)).toSchPseudofunctor) ≫
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) :
        (ofAlgSpace (AlgSpace.ofScheme.obj S₂)).toSchPseudofunctor ⟶
          (schemeStack B).toSchPseudofunctor)) ≅
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) :
        (ofAlgSpace (AlgSpace.ofScheme.obj S₁)).toSchPseudofunctor ⟶
          (schemeStack Y).toSchPseudofunctor) ≫
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p) :
        (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)) := by
  exact Pseudofunctor.ofPresheafMapCompIsoOfEq.{u + 1}
    (f := yoneda.map a) (g := yoneda.map c) (α := yoneda.map b) (β := yoneda.map p)
    (by rw [← Functor.map_comp, ← Functor.map_comp, h])

private lemma d_vanishes_on_base {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U) (r : Γ(B, U)) :
    let φ := inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY
    (sheafDifferentialPair φ.structureMap).2.d (X := op (affineOpenEtaleObj hVaff))
      (etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r)) = 0 := by
  intro φ
  let stp := schemeStackHom p
  let U_et := affineOpenEtaleObj hUaff
  let V_et := affineOpenEtaleObj hVaff
  let φ_UV : V_et.V ⟶ U_et.V := ObjectProperty.homMk (yoneda.map (Spec.map (p.appLE U V eVU)))
  let q_UV : ((sectionPairFunctor stp hB hY).obj U_et).obj.obj (op V_et) :=
    ⟨φ_UV, schemeSquareStrongTransIso (Spec.map (p.appLE U V eVU)) hUaff.fromSpec hVaff.fromSpec p
      (hUaff.SpecMap_appLE_fromSpec p hVaff eVU)⟩
  let s_r : globalFunctions (yoneda.obj (Spec Γ(B, U))) :=
    (representedGlobalSectionsEvaluation (Spec Γ(B, U))).symm
      ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r)
  let u_U := etaleOpenSectionsEquiv hB hUaff r
  obtain ⟨t, ht⟩ := HodgeAtoms.Stack.structureSheafRingMap_mem_range_structureMap stp hB hY U_et V_et u_U q_UV
  have hmap_uU : (structureSheafRingMap stp hB hY).hom.app (op U_et) u_U =
      sectionwiseValue stp hB hY U_et s_r := by
    dsimp only [u_U]
    rw [etaleOpenSectionsEquiv_apply]
    exact HodgeAtoms.Stack.structureSheafRingMap_toSheafify_app stp hB hY U_et s_r
  have hstr_t : φ.structureMap.hom.app (op V_et) t =
      etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r) := by
    refine ht.trans ?_
    refine (congrArg (fun m : (sectionPairFunctor stp hB hY).obj U_et ⟶
        (sheafCompose (etaleTopology (schemeStack Y).toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
          (structureSheafCommRing (schemeStack Y).toSchPseudofunctor) => m.hom.app (op V_et) q_UV) hmap_uU).trans ?_
    exact sectionwiseValue_spec_map_eval p hY hB hUaff hVaff eVU r q_UV rfl
  rw [← hstr_t]
  exact (sheafDifferentialPair φ.structureMap).2.d_app (X := op V_et) t

/-- Coordinate derivation `R_Y(V_et) → R_Y(V_et)` transported from `Ω[Γ(Y,V)/Γ(B,U)] ≃ Γ(Y,V)^n`. -/
def coordDerivation {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y))
    {U : B.Opens} {V : Y.Opens} (hVaff : IsAffineOpen V) (eVU : V ≤ p ⁻¹ᵁ U)
    (n : ℕ)
    (eK : @LinearEquiv Γ(Y, V) Γ(Y, V) _ _ (RingHom.id _) (RingHom.id _) _ _
      (@KaehlerDifferential Γ(B, U) Γ(Y, V) _ _ (p.appLE U V eVU).hom.toAlgebra)
      (Fin n → Γ(Y, V)) _ _ _ _)
    (k : Fin n) :
    let ρV := etaleOpenSectionsEquiv hY hVaff
    letI : Algebra Γ(B, U) ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj
        (op (affineOpenEtaleObj hVaff))) :=
      (ρV.toRingHom.comp (p.appLE U V eVU).hom).toAlgebra
    Derivation Γ(B, U)
      ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op (affineOpenEtaleObj hVaff)))
      ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op (affineOpenEtaleObj hVaff))) :=
  let ρV := etaleOpenSectionsEquiv hY hVaff
  letI : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
  letI : Algebra Γ(B, U) ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj
      (op (affineOpenEtaleObj hVaff))) :=
    (ρV.toRingHom.comp (p.appLE U V eVU).hom).toAlgebra
  { toFun := fun x => ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm x)) k)
    map_add' := fun a b => by simp
    map_smul' := fun r a => by
      have hsymm : ρV.symm (algebraMap Γ(B, U) _ r * a) =
          (p.appLE U V eVU).hom r * ρV.symm a := by
        rw [map_mul]
        congr 1
        exact ρV.symm_apply_apply ((p.appLE U V eVU).hom r)
      change ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V)
          (ρV.symm (algebraMap Γ(B, U) _ r * a))) k) =
        algebraMap Γ(B, U) _ r *
          ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm a)) k)
      rw [hsymm]
      have hsm : KaehlerDifferential.D Γ(B, U) Γ(Y, V) ((p.appLE U V eVU).hom r * ρV.symm a) =
          (p.appLE U V eVU).hom r • KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm a) := by
        have h := (KaehlerDifferential.D Γ(B, U) Γ(Y, V)).map_smul r (ρV.symm a)
        rw [Algebra.smul_def, ← algebraMap_smul Γ(Y, V) r] at h
        exact h
      rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      rfl
    map_one_eq_zero' := by simp
    leibniz' := fun a b => by
      change ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm (a * b))) k) =
        a * ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm b)) k) +
        b * ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm a)) k)
      rw [ρV.symm.map_mul, (KaehlerDifferential.D Γ(B, U) Γ(Y, V)).leibniz, map_add, map_smul,
        map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ρV.map_add, ρV.map_mul, ρV.map_mul, ρV.apply_symm_apply, ρV.apply_symm_apply] }

/-- Pointwise formula for `coordDerivation`. -/
theorem coordDerivation_apply {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y))
    {U : B.Opens} {V : Y.Opens} (hVaff : IsAffineOpen V) (eVU : V ≤ p ⁻¹ᵁ U)
    (n : ℕ)
    (eK : @LinearEquiv Γ(Y, V) Γ(Y, V) _ _ (RingHom.id _) (RingHom.id _) _ _
      (@KaehlerDifferential Γ(B, U) Γ(Y, V) _ _ (p.appLE U V eVU).hom.toAlgebra)
      (Fin n → Γ(Y, V)) _ _ _ _)
    (k : Fin n)
    (x : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj
      (op (affineOpenEtaleObj hVaff))) :
    letI : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
    coordDerivation p hY hVaff eVU n eK k x =
      etaleOpenSectionsEquiv hY hVaff
        (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) ((etaleOpenSectionsEquiv hY hVaff).symm x)) k) := by
  rfl

/-- The `Γ(B, U)`-derivation `Γ(Y, V) → Ω(V_et)` induced by the universal étale differential `d`. -/
def openEtaleDerivation {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U) :
    let φ := inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    let ρV := etaleOpenSectionsEquiv hY hVaff
    letI : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
    letI : Module Γ(Y, V) (Ω.val.obj (op (affineOpenEtaleObj hVaff))) :=
      Module.compHom (Ω.val.obj (op (affineOpenEtaleObj hVaff))) ρV.toRingHom
    letI : Module Γ(B, U) (Ω.val.obj (op (affineOpenEtaleObj hVaff))) :=
      Module.compHom (Ω.val.obj (op (affineOpenEtaleObj hVaff))) (ρV.toRingHom.comp (p.appLE U V eVU).hom)
    Derivation Γ(B, U) Γ(Y, V) (Ω.val.obj (op (affineOpenEtaleObj hVaff))) :=
  let φ := inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY
  let Ω := (sheafDifferentialPair φ.structureMap).1
  let V_et := affineOpenEtaleObj hVaff
  let ρV := etaleOpenSectionsEquiv hY hVaff
  letI : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
  letI : Module Γ(Y, V) (Ω.val.obj (op V_et)) := Module.compHom (Ω.val.obj (op V_et)) ρV.toRingHom
  letI : Module Γ(B, U) (Ω.val.obj (op V_et)) :=
    Module.compHom (Ω.val.obj (op V_et)) (ρV.toRingHom.comp (p.appLE U V eVU).hom)
  { toFun := fun a => (sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV a)
    map_add' := fun a b => by rw [map_add, map_add]
    map_smul' := fun r a => by
      change (sheafDifferentialPair φ.structureMap).2.d (X := op V_et)
          (ρV ((p.appLE U V eVU).hom r * a)) =
        ρV ((p.appLE U V eVU).hom r) •
          (sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV a)
      rw [map_mul, (sheafDifferentialPair φ.structureMap).2.d_mul,
        d_vanishes_on_base p hY hB hUaff hVaff eVU r, smul_zero, add_zero]
    map_one_eq_zero' := by
      change (sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV 1) = 0
      rw [ρV.map_one]
      exact (sheafDifferentialPair φ.structureMap).2.d_one _
    leibniz' := fun a b => by
      change (sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV (a * b)) =
        ρV a • (sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV b) +
        ρV b • (sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV a)
      rw [ρV.map_mul, (sheafDifferentialPair φ.structureMap).2.d_mul] }

/-- Pointwise formula for `openEtaleDerivation`. -/
theorem openEtaleDerivation_apply {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U) (a : Γ(Y, V)) :
    openEtaleDerivation p hY hB hUaff hVaff eVU a =
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY).structureMap).2.d
        (X := op (affineOpenEtaleObj hVaff)) (etaleOpenSectionsEquiv hY hVaff a) := by
  rfl

/-- Over any affine étale object `W` over `V_et`, the coordinate expansion `∑ D_k(x) • ω_k|_W`
agrees with the universal differential `d x` on `R_Y(W)`. -/
theorem derivation_decomp_on_affine_over {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U)
    (n : ℕ)
    (eK : @LinearEquiv Γ(Y, V) Γ(Y, V) _ _ (RingHom.id _) (RingHom.id _) _ _
      (@KaehlerDifferential Γ(B, U) Γ(Y, V) _ _ (p.appLE U V eVU).hom.toAlgebra)
      (Fin n → Γ(Y, V)) _ _ _ _)
    (D : Fin n → ∀ T : Over (affineOpenEtaleObj hVaff),
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left) →+
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left))
    (hD_leib : ∀ (k : Fin n) (T : Over (affineOpenEtaleObj hVaff))
      (a b : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left)),
      D k T (a * b) = a * D k T b + b * D k T a)
    (hD_nat : ∀ (k : Fin n) {T₁ T₂ : Over (affineOpenEtaleObj hVaff)} (f : T₁ ⟶ T₂)
      (a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T₂.left)),
      D k T₁ ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op a) =
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op (D k T₂ a))
    (hD_top : ∀ (k : Fin n)
      (a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op (affineOpenEtaleObj hVaff))),
      D k (Over.mk (𝟙 (affineOpenEtaleObj hVaff))) a =
        coordDerivation p hY hVaff eVU n eK k a)
    (hD_base : ∀ (k : Fin n) (T : Over (affineOpenEtaleObj hVaff)) (_hT : IsAffineEtaleObject T.left)
      (r : Γ(B, U)),
      D k T ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map T.hom.op
        (etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r))) = 0)
    (W : Over (affineOpenEtaleObj hVaff)) (hWaff : IsAffineEtaleObject W.left)
    (x : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op W.left)) :
    let φ := inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    let ρV := etaleOpenSectionsEquiv hY hVaff
    letI : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
    letI : Module Γ(Y, V) (Ω.val.obj (op (affineOpenEtaleObj hVaff))) :=
      Module.compHom (Ω.val.obj (op (affineOpenEtaleObj hVaff))) ρV.toRingHom
    letI : Module Γ(B, U) (Ω.val.obj (op (affineOpenEtaleObj hVaff))) :=
      Module.compHom (Ω.val.obj (op (affineOpenEtaleObj hVaff)))
        (ρV.toRingHom.comp (p.appLE U V eVU).hom)
    letI : IsScalarTower Γ(B, U) Γ(Y, V) (Ω.val.obj (op (affineOpenEtaleObj hVaff))) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    let d_V := openEtaleDerivation p hY hB hUaff hVaff eVU
    let ω (k : Fin n) : Ω.val.obj (op (affineOpenEtaleObj hVaff)) :=
      d_V.liftKaehlerDifferential (eK.symm (Pi.single k 1))
    ∑ k : Fin n, D k W x • Ω.val.map W.hom.op (ω k) =
      (sheafDifferentialPair φ.structureMap).2.d (X := op W.left) x := by
  intro φ Ω ρV d_V ω
  let V_et := affineOpenEtaleObj hVaff
  let R_Y := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  have hV_et_aff : IsAffineEtaleObject V_et := ⟨Spec Γ(Y, V), inferInstance, ⟨Iso.refl _⟩⟩
  let _ : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
  let _ : Module Γ(Y, V) (Ω.val.obj (op V_et)) :=
    Module.compHom (Ω.val.obj (op V_et)) ρV.toRingHom
  let _ : Module Γ(B, U) (Ω.val.obj (op V_et)) :=
    Module.compHom (Ω.val.obj (op V_et)) (ρV.toRingHom.comp (p.appLE U V eVU).hom)
  have _ : IsScalarTower Γ(B, U) Γ(Y, V) (Ω.val.obj (op V_et)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ : Algebra Γ(B, U) (R_Y.obj.obj (op V_et)) :=
    (ρV.toRingHom.comp (p.appLE U V eVU).hom).toAlgebra
  let _ : Algebra (R_Y.obj.obj (op V_et)) (R_Y.obj.obj (op W.left)) :=
    (R_Y.obj.map W.hom.op).hom.toAlgebra
  let _ : Algebra Γ(B, U) (R_Y.obj.obj (op W.left)) :=
    ((R_Y.obj.map W.hom.op).hom.comp (algebraMap Γ(B, U) (R_Y.obj.obj (op V_et)))).toAlgebra
  have _ : IsScalarTower Γ(B, U) (R_Y.obj.obj (op V_et)) (R_Y.obj.obj (op W.left)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hEt : RingHom.Etale (R_Y.obj.map W.hom.op).hom :=
    structureSheafCommRing_map_etale (schemeStack Y) hY hV_et_aff hWaff W.hom
  have _ : Algebra.FormallyEtale (R_Y.obj.obj (op V_et)) (R_Y.obj.obj (op W.left)) :=
    RingHom.formallyEtale_algebraMap.mp hEt.formallyEtale
  let _ : Module (R_Y.obj.obj (op V_et)) (Ω.val.obj (op W.left)) :=
    Module.compHom (Ω.val.obj (op W.left)) (R_Y.obj.map W.hom.op).hom
  let _ : Module Γ(B, U) (Ω.val.obj (op W.left)) :=
    Module.compHom (Ω.val.obj (op W.left)) (algebraMap Γ(B, U) (R_Y.obj.obj (op W.left)))
  have _ : IsScalarTower Γ(B, U) (R_Y.obj.obj (op V_et)) (Ω.val.obj (op W.left)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsScalarTower (R_Y.obj.obj (op V_et)) (R_Y.obj.obj (op W.left)) (Ω.val.obj (op W.left)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsScalarTower Γ(B, U) (R_Y.obj.obj (op W.left)) (Ω.val.obj (op W.left)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let δ₁ : Derivation Γ(B, U) (R_Y.obj.obj (op W.left)) (Ω.val.obj (op W.left)) :=
    { toFun := fun z => ∑ k : Fin n, D k W z • Ω.val.map W.hom.op (ω k)
      map_add' := fun z₁ z₂ => by
        calc ∑ k : Fin n, D k W (z₁ + z₂) • Ω.val.map W.hom.op (ω k)
            = ∑ k : Fin n, (D k W z₁ • Ω.val.map W.hom.op (ω k) +
                D k W z₂ • Ω.val.map W.hom.op (ω k)) :=
              Finset.sum_congr rfl fun k _ => by
                rw [map_add]
                exact add_smul (D k W z₁) (D k W z₂) (Ω.val.map W.hom.op (ω k))
          _ = (∑ k : Fin n, D k W z₁ • Ω.val.map W.hom.op (ω k)) +
                (∑ k : Fin n, D k W z₂ • Ω.val.map W.hom.op (ω k)) :=
              Finset.sum_add_distrib
      map_smul' := fun r z => by
        change ∑ k : Fin n, D k W (algebraMap Γ(B, U) (R_Y.obj.obj (op W.left)) r * z) •
            Ω.val.map W.hom.op (ω k) =
          algebraMap Γ(B, U) (R_Y.obj.obj (op W.left)) r •
            ∑ k : Fin n, D k W z • Ω.val.map W.hom.op (ω k)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hb : D k W (algebraMap Γ(B, U) (R_Y.obj.obj (op W.left)) r) = 0 :=
          hD_base k W hWaff r
        rw [hD_leib k W, hb, mul_zero, add_zero, mul_smul]
      map_one_eq_zero' := by
        change ∑ k : Fin n, D k W 1 • Ω.val.map W.hom.op (ω k) = 0
        refine Finset.sum_eq_zero fun k _ => ?_
        have h1 := hD_leib k W 1 1
        simp only [mul_one, one_mul] at h1
        have h2 : D k W 1 + 0 = D k W 1 + D k W 1 := by simpa using h1
        rw [← add_left_cancel h2]
        exact zero_smul _ _
      leibniz' := fun z₁ z₂ => by
        change ∑ k : Fin n, D k W (z₁ * z₂) • Ω.val.map W.hom.op (ω k) =
          z₁ • ∑ k : Fin n, D k W z₂ • Ω.val.map W.hom.op (ω k) +
          z₂ • ∑ k : Fin n, D k W z₁ • Ω.val.map W.hom.op (ω k)
        have hL : ∀ k, D k W (z₁ * z₂) = z₁ * D k W z₂ + z₂ * D k W z₁ := fun k => hD_leib k W z₁ z₂
        simp only [hL, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul] }
  let δ₂ : Derivation Γ(B, U) (R_Y.obj.obj (op W.left)) (Ω.val.obj (op W.left)) :=
    { toFun := fun z => (sheafDifferentialPair φ.structureMap).2.d (X := op W.left) z
      map_add' := fun z₁ z₂ => map_add _ z₁ z₂
      map_smul' := fun r z => by
        change (sheafDifferentialPair φ.structureMap).2.d (X := op W.left)
            (algebraMap Γ(B, U) (R_Y.obj.obj (op W.left)) r * z) =
          algebraMap Γ(B, U) (R_Y.obj.obj (op W.left)) r •
            (sheafDifferentialPair φ.structureMap).2.d (X := op W.left) z
        rw [(sheafDifferentialPair φ.structureMap).2.d_mul]
        have hv : (sheafDifferentialPair φ.structureMap).2.d (X := op W.left)
            (algebraMap Γ(B, U) (R_Y.obj.obj (op W.left)) r) = 0 := by
          have hdm := (sheafDifferentialPair φ.structureMap).2.d_map W.hom.op
            (ρV ((p.appLE U V eVU).hom r))
          exact hdm.trans (by rw [d_vanishes_on_base p hY hB hUaff hVaff eVU r, map_zero]; rfl)
        rw [hv, smul_zero, add_zero]
      map_one_eq_zero' := (sheafDifferentialPair φ.structureMap).2.d_one _
      leibniz' := fun z₁ z₂ => (sheafDifferentialPair φ.structureMap).2.d_mul z₁ z₂ }
  have hδ : δ₁ = δ₂ := by
    apply derivation_ext_of_formallyEtale (R := Γ(B, U)) (A := R_Y.obj.obj (op V_et))
    intro c
    let b : Γ(Y, V) := ρV.symm c
    have hc : c = ρV b := (ρV.apply_symm_apply c).symm
    rw [hc]
    change ∑ k : Fin n, D k W (R_Y.obj.map W.hom.op (ρV b)) • Ω.val.map W.hom.op (ω k) =
      (sheafDifferentialPair φ.structureMap).2.d (X := op W.left) (R_Y.obj.map W.hom.op (ρV b))
    have hdm := (sheafDifferentialPair φ.structureMap).2.d_map W.hom.op (ρV b)
    refine Eq.trans ?_ hdm.symm
    have hLHS' : ∑ k : Fin n, D k W (R_Y.obj.map W.hom.op (ρV b)) • Ω.val.map W.hom.op (ω k) =
        Ω.val.map W.hom.op (∑ k : Fin n, (coordDerivation p hY hVaff eVU n eK k (ρV b)) • ω k) := by
      have hmsW : (Ω.val.map W.hom.op).hom
          (∑ k : Fin n, (coordDerivation p hY hVaff eVU n eK k (ρV b)) • ω k) =
          ∑ k : Fin n, (Ω.val.map W.hom.op).hom
            ((coordDerivation p hY hVaff eVU n eK k (ρV b)) • ω k) :=
        map_sum (Ω.val.map W.hom.op).hom _ _
      change _ = (Ω.val.map W.hom.op).hom _
      rw [hmsW]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsm := Ω.val.map_smul W.hom.op (coordDerivation p hY hVaff eVU n eK k (ρV b)) (ω k)
      refine Eq.trans ?_ hsm.symm
      let fW : W ⟶ Over.mk (𝟙 V_et) := Over.homMk W.hom (Category.comp_id W.hom)
      have hD := hD_nat k fW (ρV b)
      have hD0 := hD_top k (ρV b)
      rw [hD0] at hD
      change D k W (R_Y.obj.map W.hom.op (ρV b)) • Ω.val.map W.hom.op (ω k) =
        R_Y.obj.map W.hom.op (coordDerivation p hY hVaff eVU n eK k (ρV b)) • Ω.val.map W.hom.op (ω k)
      exact congrArg (· • Ω.val.map W.hom.op (ω k)) hD
    rw [hLHS']
    congr 1
    have hdecomp : KaehlerDifferential.D Γ(B, U) Γ(Y, V) b =
        ∑ k : Fin n, (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) b) k) • eK.symm (Pi.single k 1) := by
      apply eK.injective
      ext j
      simp [map_sum, map_smul, Finset.sum_apply, Pi.single_apply]
    have hlift := congrArg d_V.liftKaehlerDifferential hdecomp
    rw [Derivation.liftKaehlerDifferential_comp_D, map_sum] at hlift
    refine Eq.trans ?_ hlift.symm
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    change ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm (ρV b))) k) • ω k =
      ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) b) k) • ω k
    rw [ρV.symm_apply_apply]
  exact congrArg (fun δ : Derivation Γ(B, U) (R_Y.obj.obj (op W.left)) (Ω.val.obj (op W.left)) =>
    δ x) hδ

end AffineDecomp

end HodgeAtoms.Stack.EtaleDiffLF

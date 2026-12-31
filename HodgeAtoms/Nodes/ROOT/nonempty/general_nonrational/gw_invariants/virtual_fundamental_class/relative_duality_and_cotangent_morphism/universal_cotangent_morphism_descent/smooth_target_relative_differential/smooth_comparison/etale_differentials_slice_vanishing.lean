module

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.RingTheory.RingHom.Etale
import StacksFrontier.RingTheory.Derivation.LeibnizHom
import TauCeti.RingTheory.Derivation.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.EtaleDiffLF

universe u

section SliceVanishing


/-- The small-étale-site object representing an affine open `V ⊆ Y` via `hVaff.fromSpec`.
An `abbrev` because it is a pure renaming of `HodgeAtoms.Stack.schemeEtaleObj`. -/
abbrev affineOpenEtaleObj {Y : Scheme.{u}} {V : Y.Opens} (hVaff : IsAffineOpen V) :
    AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor :=
  let _ : IsOpenImmersion hVaff.fromSpec := hVaff.isOpenImmersion_fromSpec
  HodgeAtoms.Stack.schemeEtaleObj Y hVaff.fromSpec

/-- The ring isomorphism `Γ(Y, V) ≃+* R_Y(affineOpenEtaleObj hVaff)`: the inverse of the
`ΓSpec` isomorphism, followed by `HodgeAtoms.Stack.schemeEtaleRingEquiv` for the open immersion
`hVaff.fromSpec`. -/
def etaleOpenSectionsEquiv {Y : Scheme.{u}} (_hY : IsDeligneMumford (schemeStack Y))
    {V : Y.Opens} (hVaff : IsAffineOpen V) :
    Γ(Y, V) ≃+* (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj
      (op (affineOpenEtaleObj hVaff)) :=
  let _ : IsOpenImmersion hVaff.fromSpec := hVaff.isOpenImmersion_fromSpec
  (Scheme.ΓSpecIso Γ(Y, V)).symm.commRingCatIsoToRingEquiv.trans
    (HodgeAtoms.Stack.schemeEtaleRingEquiv Y hVaff.fromSpec)

theorem etaleOpenSectionsEquiv_apply {Y : Scheme.{u}} (hY : IsDeligneMumford (schemeStack Y))
    {V : Y.Opens} (hVaff : IsAffineOpen V) (x : Γ(Y, V)) :
    etaleOpenSectionsEquiv hY hVaff x =
      (toSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
        (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app (op (affineOpenEtaleObj hVaff))
          ((representedGlobalSectionsEvaluation (Spec Γ(Y, V))).symm
            ((Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom x)) := by
  simp only [etaleOpenSectionsEquiv, RingEquiv.trans_apply,
    HodgeAtoms.Stack.schemeEtaleRingEquiv_apply]
  rfl
/-- The stack morphism induced by a scheme morphism `p : Y ⟶ B`. An `abbrev` because it is
a pure renaming of `HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)`. -/
abbrev schemeStackHom {Y B : Scheme.{u}} (p : Y ⟶ B) :
    StackInGroupoids.Hom (schemeStack Y) (schemeStack B) :=
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)


private def mkSelfDerivation {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (d : S →+ S) (hleib : ∀ a b, d (a * b) = a * d b + b * d a)
    (hvan : ∀ r, d (algebraMap R S r) = 0) :
    Derivation R S S :=
  (Stacks.DerivationExtension.ofLeibnizHom d hleib).ofMapAlgebraMap
    (fun r => by rw [Stacks.DerivationExtension.ofLeibnizHom_apply]; exact hvan r)

private lemma formallyUnramified_of_etale_to_spec {R : CommRingCat.{u}} {A : Scheme.{u}}
    [IsAffine A] (e : A ⟶ Spec R) [he : Etale e] :
    @Algebra.FormallyUnramified R Γ(A, ⊤) _ _
      (e.appTop.hom.comp (Scheme.ΓSpecIso R).symm.hom.hom).toAlgebra := by
  let _ : Algebra R Γ(A, ⊤) := (e.appTop.hom.comp (Scheme.ΓSpecIso R).symm.hom.hom).toAlgebra
  have h1 : RingHom.Etale (Scheme.ΓSpecIso R).symm.hom.hom :=
    RingHom.Etale.of_bijective
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso R).symm.hom).1 inferInstance)
  have h2 : RingHom.Etale e.appTop.hom := HasRingHomProperty.appTop (P := @Etale) e he
  have h12 : (e.appTop.hom.comp (Scheme.ΓSpecIso R).symm.hom.hom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ h1 h2
  exact RingHom.formallyUnramified_algebraMap.mp h12.formallyUnramified

/-- Abstract affine-chart core of `sectionwiseValue_derivation_zero`: when a section pair `q_Q`
on an affine étale object `Q_et` factors through an affine scheme `A'_sch` étale over `Spec Γ(B, U)`,
any slice derivation `D` vanishing on `Γ(B, U)` annihilates `sectionwiseValue ... q_Q`. -/
private lemma derivation_zero_of_etale_factor {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (_hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U)
    (D : ∀ T : Over (affineOpenEtaleObj hVaff),
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left) →+
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left))
    (hLeib : ∀ (T : Over (affineOpenEtaleObj hVaff))
      (a b : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left)),
      D T (a * b) = a * D T b + b * D T a)
    (_hD_one : ∀ T : Over (affineOpenEtaleObj hVaff), D T 1 = 0)
    (hVanishBase : ∀ (T : Over (affineOpenEtaleObj hVaff)) (_hT : IsAffineEtaleObject T.left)
      (r : Γ(B, U)),
      D T ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map T.hom.op
        (etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r))) = 0)
    (W_B : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor)
    (s : globalFunctions W_B.V.obj)
    (Q_sch A'_sch : Scheme.{u}) [IsAffine Q_sch] [IsAffine A'_sch]
    (Q_v : (ofAlgSpace (AlgSpace.ofScheme.obj Q_sch)).toSchPseudofunctor ⟶
      (schemeStack Y).toSchPseudofunctor)
    (Q_et_isEt : IsRepresentableWith (HoldsViaSome @Etale) Q_v)
    (fQ : (⟨AlgSpace.ofScheme.obj Q_sch, Q_v, Q_et_isEt⟩ :
      AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) ⟶ affineOpenEtaleObj hVaff)
    (e_i : A'_sch ⟶ Spec Γ(B, U)) [Etale e_i]
    (q_to_A' : Q_sch ⟶ A'_sch) (q_to_V : Q_sch ⟶ Spec Γ(Y, V))
    (hsch : q_to_A' ≫ e_i = q_to_V ≫ Spec.map (p.appLE U V eVU))
    (hQ_yon : yoneda.map q_to_V = (fQ.φ.hom : yoneda.obj Q_sch ⟶ yoneda.obj (Spec Γ(Y, V))))
    (g_A' : yoneda.obj A'_sch ⟶ W_B.V.obj) :
    let Q_et : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj Q_sch, Q_v, Q_et_isEt⟩
    ∀ (q_Q : ((sectionPairFunctor (schemeStackHom p) hB hY).obj W_B).obj.obj (op Q_et)),
      (q_Q.1.hom : yoneda.obj Q_sch ⟶ W_B.V.obj) = yoneda.map q_to_A' ≫ g_A' →
      D (Over.mk fQ) ((sectionwiseValue (schemeStackHom p) hB hY W_B s).hom.app (op Q_et) q_Q) = 0 := by
  intro Q_et q_Q hq_Q
  let stp := schemeStackHom p
  let V_et := affineOpenEtaleObj hVaff
  let R_Y := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  let Q_over : Over V_et := Over.mk fQ
  have hQaff : IsAffineEtaleObject Q_et := ⟨Q_sch, inferInstance, ⟨Iso.refl _⟩⟩
  let baseMap : Γ(B, U) →+* R_Y.obj.obj (op Q_et) :=
    (R_Y.obj.map Q_over.hom.op).hom.comp
      ((etaleOpenSectionsEquiv hY hVaff).toRingHom.comp (p.appLE U V eVU).hom)
  let _ : Algebra Γ(B, U) (R_Y.obj.obj (op Q_et)) := baseMap.toAlgebra
  let DQ : Derivation Γ(B, U) (R_Y.obj.obj (op Q_et)) (R_Y.obj.obj (op Q_et)) :=
    mkSelfDerivation (D Q_over) (hLeib Q_over) (hVanishBase Q_over hQaff)
  let _ : Algebra Γ(B, U) Γ(A'_sch, ⊤) :=
    (e_i.appTop.hom.comp (Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom).toAlgebra
  have _ : Algebra.FormallyUnramified Γ(B, U) Γ(A'_sch, ⊤) :=
    formallyUnramified_of_etale_to_spec e_i
  let ηY : structurePresheaf (schemeStack Y).toSchPseudofunctor ⟶ R_Y.obj :=
    toSheafify JY (structurePresheaf (schemeStack Y).toSchPseudofunctor)
  let toRY : Γ(Q_sch, ⊤) →+* R_Y.obj.obj (op Q_et) :=
    (ηY.app (op Q_et)).hom.comp (representedGlobalSectionsEvaluation Q_sch).symm.toRingHom
  have hcomm_alg : ∀ r : Γ(B, U),
      toRY (q_to_A'.appTop.hom (e_i.appTop.hom ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r))) =
        R_Y.obj.map Q_over.hom.op (etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r)) := by
    intro r
    have hring : q_to_A'.appTop.hom (e_i.appTop.hom ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r)) =
        q_to_V.appTop.hom ((Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r)) := by
      have h1 : (q_to_A' ≫ e_i).appTop.hom ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r) =
          (q_to_V ≫ Spec.map (p.appLE U V eVU)).appTop.hom
            ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r) := by rw [hsch]
      have hspec : (Spec.map (p.appLE U V eVU)).appTop.hom ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r) =
          (Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r) := by
        have := (Scheme.ΓSpecIso_inv_naturality (p.appLE U V eVU))
        exact congrArg (fun f : Γ(B, U) ⟶ Γ(Spec Γ(Y, V), ⊤) => f.hom r) this.symm
      have hL : (q_to_A' ≫ e_i).appTop.hom ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r) =
          q_to_A'.appTop.hom (e_i.appTop.hom ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r)) := by
        rw [Scheme.Hom.comp_appTop]; rfl
      have hR : (q_to_V ≫ Spec.map (p.appLE U V eVU)).appTop.hom
          ((Scheme.ΓSpecIso Γ(B, U)).symm.hom.hom r) =
          q_to_V.appTop.hom ((Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r)) := by
        rw [Scheme.Hom.comp_appTop]
        change q_to_V.appTop.hom ((Spec.map (p.appLE U V eVU)).appTop.hom _) = _
        rw [hspec]
      exact hL.symm.trans (h1.trans hR)
    rw [hring]
    have hpre_eq : ((structurePresheaf (schemeStack Y).toSchPseudofunctor).map Q_over.hom.op).hom
        ((representedGlobalSectionsEvaluation (Spec Γ(Y, V))).symm
          ((Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r))) =
        (representedGlobalSectionsEvaluation Q_sch).symm
          (q_to_V.appTop.hom ((Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r))) := by
      let xV : Γ(Spec Γ(Y, V), ⊤) :=
        (Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r)
      have hmap : globalFunctionsMap (V' := yoneda.obj Q_sch) (V := yoneda.obj (Spec Γ(Y, V)))
          (yoneda.map q_to_V) ((representedGlobalSectionsEvaluation (Spec Γ(Y, V))).symm xV) =
        (representedGlobalSectionsEvaluation Q_sch).symm (q_to_V.appTop.hom xV) := by
        apply Subtype.ext; funext j
        rw [globalFunctionsMap_apply_val]
        let f_j : j.1.unop ⟶ Q_sch := j.2
        change Scheme.Γ.map (f_j ≫ q_to_V).op xV = Scheme.Γ.map f_j.op (q_to_V.appTop.hom xV)
        rw [op_comp, Functor.map_comp]; rfl
      have hphi : globalFunctionsMap (V' := yoneda.obj Q_sch) (V := yoneda.obj (Spec Γ(Y, V)))
          (fQ.φ.hom : yoneda.obj Q_sch ⟶ yoneda.obj (Spec Γ(Y, V)))
          ((representedGlobalSectionsEvaluation (Spec Γ(Y, V))).symm xV) =
        (representedGlobalSectionsEvaluation Q_sch).symm (q_to_V.appTop.hom xV) := by
        rw [← hQ_yon]
        exact hmap
      exact hphi
    have hnatη := congrArg (fun f : (structurePresheaf (schemeStack Y).toSchPseudofunctor).obj (op V_et) ⟶
        R_Y.obj.obj (op Q_et) => f.hom
          ((representedGlobalSectionsEvaluation (Spec Γ(Y, V))).symm
            ((Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r))))
      (ηY.naturality Q_over.hom.op)
    change (ηY.app (op Q_et)).hom
        ((representedGlobalSectionsEvaluation Q_sch).symm
          (q_to_V.appTop.hom ((Scheme.ΓSpecIso Γ(Y, V)).symm.hom.hom ((p.appLE U V eVU).hom r)))) =
      R_Y.obj.map Q_over.hom.op (etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r))
    rw [etaleOpenSectionsEquiv_apply, ← hpre_eq]
    exact hnatη
  let algMap : Γ(A'_sch, ⊤) →ₐ[Γ(B, U)] R_Y.obj.obj (op Q_et) :=
    { toRingHom := toRY.comp q_to_A'.appTop.hom
      commutes' := hcomm_alg }
  let tA' : globalFunctions (yoneda.obj A'_sch) := globalFunctionsMap g_A' s
  let a' : Γ(A'_sch, ⊤) := representedGlobalSectionsEvaluation A'_sch tA'
  have hgf_eq : globalFunctionsMap q_Q.1.hom s =
      (representedGlobalSectionsEvaluation Q_sch).symm (q_to_A'.appTop.hom a') := by
    apply (representedGlobalSectionsEvaluation Q_sch).injective
    rw [RingEquiv.apply_symm_apply]
    have hgf1 : globalFunctionsMap q_Q.1.hom s =
        globalFunctionsMap (yoneda.map q_to_A') tA' := by
      rw [hq_Q]
      exact (globalFunctionsMap_comp_apply (yoneda.map q_to_A') g_A' s).symm
    rw [hgf1]
    have ht := tA'.2 (j := Functor.elementsMk (yoneda.obj A'_sch) (op A'_sch) (𝟙 A'_sch))
      (j' := Functor.elementsMk (yoneda.obj A'_sch) (op Q_sch) q_to_A')
      { hom := q_to_A'.op, map_val := Category.comp_id q_to_A' }
    change (globalFunctionsMap (yoneda.map q_to_A') tA').1
        (Functor.elementsMk (yoneda.obj Q_sch) (op Q_sch) (𝟙 Q_sch)) =
      q_to_A'.appTop.hom a'
    erw [globalFunctionsMap_apply_val]
    have h1 : tA'.1 ((NatTrans.mapElements (yoneda.map q_to_A')).obj
          (Functor.elementsMk (yoneda.obj Q_sch) (op Q_sch) (𝟙 Q_sch))) =
        tA'.1 (Functor.elementsMk (yoneda.obj A'_sch) (op Q_sch) q_to_A') := by
      congr 1
    rw [h1]
    exact ht.symm
  have hsec_eq : (sectionwiseValue stp hB hY W_B s).hom.app (op Q_et) q_Q = algMap a' := by
    change (ηY.app (op Q_et)).hom (globalFunctionsMap q_Q.1.hom s) =
      (ηY.app (op Q_et)).hom ((representedGlobalSectionsEvaluation Q_sch).symm (q_to_A'.appTop.hom a'))
    rw [hgf_eq]
  rw [hsec_eq]
  have hDQ : DQ (algMap a') = D Q_over (algMap a') := by
    simp only [DQ, mkSelfDerivation, Derivation.coe_ofMapAlgebraMap,
      Stacks.DerivationExtension.ofLeibnizHom_apply]
  exact hDQ.symm.trans (derivation_comp_eq_zero_of_formallyUnramified algMap DQ a')

private lemma pullback_derivation_zero {Y : Scheme.{u}}
    {V_et : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
    (D : ∀ T : Over V_et,
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left) →+
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left))
    (hNat : ∀ {T₁ T₂ : Over V_et} (f : T₁ ⟶ T₂)
      (a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T₂.left)),
      D T₁ ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op a) =
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op (D T₂ a))
    {Z₀ : Over V_et} {Q_obj : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
    (hQ : Q_obj ⟶ Z₀.left)
    (a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op Z₀.left))
    (b : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op Q_obj))
    (hab : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map hQ.op a = b)
    (hb : D (Over.mk (hQ ≫ Z₀.hom)) b = 0) :
    (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map hQ.op (D Z₀ a) = 0 := by
  let Q_over : Over V_et := Over.mk (hQ ≫ Z₀.hom)
  let Q_over_hom : Q_over ⟶ Z₀ := Over.homMk hQ rfl
  refine (hNat Q_over_hom a).symm.trans ?_
  change D Q_over ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map hQ.op a) = 0
  rw [hab, hb]

/-- For `V_et = affineOpenEtaleObj hVaff` with `V ≤ p ⁻¹ᵁ U`, any slice derivation `D`
on `Over V_et` vanishing on `Γ(B, U)` on affines annihilates every section coming from
`sectionwiseValue` on `(schemeStack B)_et`. -/
private theorem sectionwiseValue_derivation_zero {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U)
    (D : ∀ T : Over (affineOpenEtaleObj hVaff),
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left) →+
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left))
    (hLeib : ∀ (T : Over (affineOpenEtaleObj hVaff))
      (a b : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left)),
      D T (a * b) = a * D T b + b * D T a)
    (hNat : ∀ {T₁ T₂ : Over (affineOpenEtaleObj hVaff)} (f : T₁ ⟶ T₂)
      (a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T₂.left)),
      D T₁ ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op a) =
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op (D T₂ a))
    (hVanishBase : ∀ (T : Over (affineOpenEtaleObj hVaff)) (_hT : IsAffineEtaleObject T.left)
      (r : Γ(B, U)),
      D T ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map T.hom.op
        (etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r))) = 0)
    (W_B : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor)
    (s : globalFunctions W_B.V.obj)
    (Z : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :
    ∀ (q : ((sectionPairFunctor (schemeStackHom p) hB hY).obj W_B).obj.obj (op Z))
      (Z' : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
      (g : Z' ⟶ Z) (f : Z' ⟶ affineOpenEtaleObj hVaff),
      D (Over.mk f) ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map g.op
        ((sectionwiseValue (schemeStackHom p) hB hY W_B s).hom.app (op Z) q)) = 0 := by
  intro q Z' g f
  let stp := schemeStackHom p
  let _ : IsOpenImmersion hVaff.fromSpec := hVaff.isOpenImmersion_fromSpec
  let _ : IsOpenImmersion hUaff.fromSpec := hUaff.isOpenImmersion_fromSpec
  let V_et := affineOpenEtaleObj hVaff
  let R_Y := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  have hD_one : ∀ T : Over V_et, D T 1 = 0 := fun T => by
    have h1 := hLeib T 1 1
    simp only [mul_one, one_mul] at h1
    have h2 : D T 1 + 0 = D T 1 + D T 1 := by simpa using h1
    exact (add_left_cancel h2).symm
  have hRYtype : Presieve.IsSheaf JY (R_Y.obj ⋙ forget CommRingCat.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose JY (forget CommRingCat.{u + 1})).obj R_Y).property
  -- Pull back q along g : Z' ⟶ Z using sectionwiseNaturality
  let q' := ((sectionPairFunctor stp hB hY).obj W_B).obj.map g.op q
  have hnat_q : R_Y.obj.map g.op ((sectionwiseValue stp hB hY W_B s).hom.app (op Z) q) =
      (sectionwiseValue stp hB hY W_B s).hom.app (op Z') q' :=
    sectionwiseNaturality stp hB hY W_B g s q
  rw [hnat_q]
  -- Reduce to affine Z₀ over Z' by separatedness of R_Y on Over V_et
  let Ftype : (Over V_et)ᵒᵖ ⥤ Type (u + 1) :=
    (Over.forget V_et).op ⋙ R_Y.obj ⋙ forget CommRingCat.{u + 1}
  have hFsheaf : Presieve.IsSheaf (JY.over V_et) Ftype := by
    have hO : Presheaf.IsSheaf (JY.over V_et) Ftype :=
      (JY.overPullback (Type (u + 1)) V_et |>.obj
        ((sheafCompose JY (forget CommRingCat.{u + 1})).obj R_Y)).property
    exact (isSheaf_iff_isSheaf_of_type _ _).mp hO
  have hcovAff := affineOver_generate_mem (schemeStack Y).toSchPseudofunctor V_et (Over.mk f)
  refine (hFsheaf.isSheafFor (fun W' (_ : W' ⟶ Over.mk f) => IsAffineEtaleObject W'.left)
    hcovAff).isSeparatedFor.ext fun Z₀ h₀ hZ₀Aff => ?_
  change R_Y.obj.map h₀.left.op (D (Over.mk f)
    ((sectionwiseValue stp hB hY W_B s).hom.app (op Z') q')) = R_Y.obj.map h₀.left.op 0
  rw [map_zero, ← hNat h₀]
  let q₀ := ((sectionPairFunctor stp hB hY).obj W_B).obj.map h₀.left.op q'
  have hnat_q0 : R_Y.obj.map h₀.left.op ((sectionwiseValue stp hB hY W_B s).hom.app (op Z') q') =
      (sectionwiseValue stp hB hY W_B s).hom.app (op Z₀.left) q₀ :=
    sectionwiseNaturality stp hB hY W_B h₀.left s q'
  rw [hnat_q0]
  -- Now Z₀.left is affine: Z₀.left.V ≅ AlgSpace.ofScheme.obj A₀
  obtain ⟨A₀, hA₀aff, ⟨eZ₀⟩⟩ := hZ₀Aff
  have _ : IsAffine A₀ := hA₀aff
  let a₀ : A₀ ⟶ Spec Γ(Y, V) :=
    yoneda.preimage (eZ₀.inv.hom ≫ Z₀.hom.φ.hom)
  have ha₀_yon : yoneda.map a₀ = eZ₀.inv.hom ≫ Z₀.hom.φ.hom := yoneda.map_preimage _
  -- Take an étale atlas α_B : yoneda.obj S_B ⟶ W_B.V.obj of W_B.V
  obtain ⟨S_B, α_B, hα_B⟩ := W_B.V.property.exists_etaleAtlas
  let φ_B : AlgSpace.ofScheme.obj S_B ⟶ W_B.V := ObjectProperty.homMk α_B
  have hφ_B : IsEtaleSpaceHom φ_B :=
    (isEtaleSpaceHom_iff φ_B).2 (isRepresentableEtale_of_presheaf _ hα_B.etale)
  let v_B : (ofAlgSpace (AlgSpace.ofScheme.obj S_B)).toSchPseudofunctor ⟶
      (schemeStack B).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap φ_B.hom ≫ W_B.v
  obtain ⟨w_B, hw_B_et, hw_B_pt⟩ :=
    scheme_from_stack_object_etale hB v_B
      (compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff φ_B).1 hφ_B) W_B.isEtale)
  have _ : Etale w_B := hw_B_et
  -- Pull back α_B along ψ₀ : yoneda.obj A₀ ⟶ W_B.V.obj
  let ψ₀ : yoneda.obj A₀ ⟶ W_B.V.obj := eZ₀.inv.hom ≫ q₀.1.hom
  let hr := hα_B.relativelyRepresentable
  let P : Scheme.{u} := hr.pullback ψ₀
  let π₁ : P ⟶ A₀ := hr.snd ψ₀
  let π₂ : P ⟶ S_B := hr.fst' ψ₀
  have hπ₁_et : Etale π₁ := hα_B.etale_snd ψ₀
  have hπ₁_surj : Surjective π₁ := hα_B.surjective_snd ψ₀
  have hPcomm : yoneda.map π₂ ≫ α_B = yoneda.map π₁ ≫ ψ₀ := (hr.isPullback' ψ₀).w
  -- Show π₂ ≫ w_B = (π₁ ≫ a₀ ≫ Spec.map (p.appLE U V eVU)) ≫ hUaff.fromSpec
  have hsqPB : π₂ ≫ w_B = (π₁ ≫ a₀ ≫ Spec.map (p.appLE U V eVU)) ≫ hUaff.fromSpec := by
    have hcommUV : hVaff.fromSpec ≫ p = Spec.map (p.appLE U V eVU) ≫ hUaff.fromSpec :=
      (hUaff.SpecMap_appLE_fromSpec p hVaff eVU).symm
    calc π₂ ≫ w_B
        = pt (yoneda.obj B) (T := P) ((v_B.app ⟨op P⟩).toFunctor.obj ⟨⟨π₂⟩⟩) :=
          (hw_B_pt P π₂).symm
      _ = pt (yoneda.obj B) (T := P) ((W_B.v.app ⟨op P⟩).toFunctor.obj
            ⟨⟨α_B.app (op P) π₂⟩⟩) := rfl
      _ = pt (yoneda.obj B) (T := P) ((W_B.v.app ⟨op P⟩).toFunctor.obj
            ⟨⟨q₀.1.hom.app (op P) (eZ₀.inv.hom.app (op P) π₁)⟩⟩) := by
          have h1 : α_B.app (op P) π₂ = q₀.1.hom.app (op P) (eZ₀.inv.hom.app (op P) π₁) := by
            have h2 := congrArg (fun t : yoneda.obj P ⟶ W_B.V.obj => t.app (op P) (𝟙 P)) hPcomm
            change α_B.app (op P) (𝟙 P ≫ π₂) = q₀.1.hom.app (op P) (eZ₀.inv.hom.app (op P) (𝟙 P ≫ π₁)) at h2
            simpa only [Category.id_comp] using h2
          rw [h1]
      _ = pt (yoneda.obj B) (T := P) (((stp.app ⟨op P⟩).toFunctor.obj
            ((Z₀.left.v.app ⟨op P⟩).toFunctor.obj ⟨⟨eZ₀.inv.hom.app (op P) π₁⟩⟩))) := by
          exact hom_eq (yoneda.obj B) (T := P)
            ((q₀.2.hom.as.app ⟨op P⟩).toNatTrans.app ⟨⟨eZ₀.inv.hom.app (op P) π₁⟩⟩)
      _ = pt (yoneda.obj Y) (T := P)
            ((Z₀.left.v.app ⟨op P⟩).toFunctor.obj ⟨⟨eZ₀.inv.hom.app (op P) π₁⟩⟩) ≫ p := rfl
      _ = pt (yoneda.obj Y) (T := P)
            ((V_et.v.app ⟨op P⟩).toFunctor.obj
              ⟨⟨Z₀.hom.φ.hom.app (op P) (eZ₀.inv.hom.app (op P) π₁)⟩⟩) ≫ p := by
          congr 1
          exact hom_eq (yoneda.obj Y) (T := P)
            ((Z₀.hom.α (op P) (eZ₀.inv.hom.app (op P) π₁)).hom)
      _ = ((π₁ ≫ a₀) ≫ hVaff.fromSpec) ≫ p := by
          have h1 : Z₀.hom.φ.hom.app (op P) (eZ₀.inv.hom.app (op P) π₁) = π₁ ≫ a₀ := by
            have h2 := congrArg (fun t : yoneda.obj A₀ ⟶ V_et.V.obj => t.app (op P) π₁) ha₀_yon
            exact h2.symm
          rw [h1]; rfl
      _ = (π₁ ≫ a₀ ≫ Spec.map (p.appLE U V eVU)) ≫ hUaff.fromSpec := by
          simp only [Category.assoc, hcommUV]
  -- Factor through S_B_U := pullback w_B hUaff.fromSpec
  let S_B_U : Scheme.{u} := pullback w_B hUaff.fromSpec
  have _ : Etale (pullback.snd w_B hUaff.fromSpec) := inferInstance
  let τ : P ⟶ S_B_U := pullback.lift π₂ (π₁ ≫ a₀ ≫ Spec.map (p.appLE U V eVU)) hsqPB
  -- Cover P by affine schemes Q_{i,j} mapping to affine opens A'_i of S_B_U
  let Idx := Σ i : S_B_U.affineCover.I₀, (pullback τ (S_B_U.affineCover.f i)).affineCover.I₀
  let Q (ij : Idx) : Scheme.{u} :=
    (pullback τ (S_B_U.affineCover.f ij.1)).affineCover.X ij.2
  let q_to_P (ij : Idx) : Q ij ⟶ P :=
    (pullback τ (S_B_U.affineCover.f ij.1)).affineCover.f ij.2 ≫
      pullback.fst τ (S_B_U.affineCover.f ij.1)
  let q_to_A' (ij : Idx) : Q ij ⟶ S_B_U.affineCover.X ij.1 :=
    (pullback τ (S_B_U.affineCover.f ij.1)).affineCover.f ij.2 ≫
      pullback.snd τ (S_B_U.affineCover.f ij.1)
  let q_to_A₀ (ij : Idx) : Q ij ⟶ A₀ := q_to_P ij ≫ π₁
  have hq_et : ∀ ij : Idx, Etale (q_to_A₀ ij) := fun ij => by
    have _ : IsOpenImmersion (pullback.fst τ (S_B_U.affineCover.f ij.1)) := inferInstance
    have _ : Etale (q_to_P ij) := inferInstance
    infer_instance
  let Q_φ (ij : Idx) : AlgSpace.ofScheme.obj (Q ij) ⟶ Z₀.left.V :=
    ObjectProperty.homMk (yoneda.map (q_to_A₀ ij) ≫ eZ₀.inv.hom)
  have hQ_φ_et : ∀ ij, IsEtaleSpaceHom (Q_φ ij) := fun ij => by
    have h1 : MorphismProperty.presheaf @Etale (yoneda.map (q_to_A₀ ij) ≫ eZ₀.inv.hom) := by
      have hcomp_iso : MorphismProperty.presheaf @Etale (yoneda.map (q_to_A₀ ij)) :=
        MorphismProperty.relative_map (P := @Etale) (F := yoneda) (hq_et ij)
      have heIso : IsIso eZ₀.inv.hom :=
        ⟨eZ₀.hom.hom, congrArg InducedCategory.Hom.hom eZ₀.inv_hom_id,
          congrArg InducedCategory.Hom.hom eZ₀.hom_inv_id⟩
      have _ : MorphismProperty.RespectsIso @Etale.{u} :=
        MorphismProperty.IsStableUnderBaseChange.respectsIso
      exact (MorphismProperty.relative_respectsIso _).postcomp _ eZ₀.inv.hom _ hcomp_iso
    exact (isEtaleSpaceHom_iff (Q_φ ij)).2 (isRepresentableEtale_of_presheaf _ h1)
  let Q_et (ij : Idx) : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (Q ij),
      Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.ofPresheafMap (Q_φ ij).hom) Z₀.left.v,
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff (Q_φ ij)).1 (hQ_φ_et ij))
        Z₀.left.isEtale⟩
  let Q_hom (ij : Idx) : Q_et ij ⟶ Z₀.left := ⟨Q_φ ij, Iso.refl _⟩
  have hQcov : Presieve.ofArrows Q_et Q_hom ∈
      (etalePrecoverage (schemeStack Y).toSchPseudofunctor) Z₀.left := by
    refine ⟨?_, fun x => ?_⟩
    · rintro _ _ ⟨ij⟩; exact hQ_φ_et ij
    · have hπ₁_atlas : EtaleAtlas (yoneda.map π₁ ≫ eZ₀.inv.hom) := by
        let heIso : yoneda.obj A₀ ≅ Z₀.left.V.obj := (ObjectProperty.ι _).mapIso eZ₀.symm
        exact ((etaleAtlas_yoneda_map_iff π₁).2 ⟨hπ₁_et, hπ₁_surj⟩).comp_iso heIso
      have hopen : ∀ ij : Idx, IsOpenImmersion (q_to_P ij) := fun ij => by
        have _ : IsOpenImmersion (pullback.fst τ (S_B_U.affineCover.f ij.1)) := inferInstance
        infer_instance
      have hcovP : ∀ yP : P, ∃ (ij : Idx) (w : Q ij), q_to_P ij w = yP := fun yP => by
        obtain ⟨i, y', hy'⟩ := S_B_U.affineCover.exists_eq (τ yP)
        obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback yP y' hy'.symm
        obtain ⟨j, w, hw⟩ := (pullback τ (S_B_U.affineCover.f i)).affineCover.exists_eq z
        refine ⟨⟨i, j⟩, w, ?_⟩
        change (pullback.fst τ (S_B_U.affineCover.f i))
          ((pullback τ (S_B_U.affineCover.f i)).affineCover.f j w) = yP
        rw [hw, hz1]
      obtain ⟨ij, y, hy⟩ := exists_openFamily_point_lift hπ₁_atlas Q q_to_P hopen hcovP x
      refine ⟨Q_et ij, Q_hom ij, ⟨ij⟩, y, ?_⟩
      have hmap_eq : (Q_hom ij).φ.hom = yoneda.map (q_to_P ij) ≫ (yoneda.map π₁ ≫ eZ₀.inv.hom) := by
        change yoneda.map (q_to_P ij ≫ π₁) ≫ (eZ₀.inv.hom : yoneda.obj A₀ ⟶ Z₀.left.V.obj) = _
        rw [Functor.map_comp]
        exact Category.assoc _ _ _
      rwa [hmap_eq]
  refine (hRYtype.isSheafFor _ (Precoverage.generate_mem_toGrothendieck hQcov)).isSeparatedFor.ext
    fun W h hh => ?_
  cases hh with
  | mk ij =>
    change R_Y.obj.map (Q_hom ij).op
      (D Z₀ ((sectionwiseValue stp hB hY W_B s).hom.app (op Z₀.left) q₀)) =
      R_Y.obj.map (Q_hom ij).op 0
    rw [map_zero]
    let A'_i : Scheme.{u} := S_B_U.affineCover.X ij.1
    let e_i : A'_i ⟶ Spec Γ(B, U) := S_B_U.affineCover.f ij.1 ≫ pullback.snd w_B hUaff.fromSpec
    have _ : Etale (S_B_U.affineCover.f ij.1) := inferInstance
    have _ : Etale e_i := inferInstance
    have hsch : q_to_A' ij ≫ e_i = (q_to_A₀ ij ≫ a₀) ≫ Spec.map (p.appLE U V eVU) := by
      calc q_to_A' ij ≫ e_i
          = (pullback τ (S_B_U.affineCover.f ij.1)).affineCover.f ij.2 ≫
              (pullback.snd τ (S_B_U.affineCover.f ij.1) ≫ S_B_U.affineCover.f ij.1) ≫
              pullback.snd w_B hUaff.fromSpec := by
            simp only [q_to_A', e_i, Category.assoc]
        _ = (pullback τ (S_B_U.affineCover.f ij.1)).affineCover.f ij.2 ≫
              (pullback.fst τ (S_B_U.affineCover.f ij.1) ≫ τ) ≫
              pullback.snd w_B hUaff.fromSpec := by
            rw [pullback.condition]
        _ = q_to_P ij ≫ (τ ≫ pullback.snd w_B hUaff.fromSpec) := by
            simp only [q_to_P, Category.assoc]
        _ = (q_to_A₀ ij ≫ a₀) ≫ Spec.map (p.appLE U V eVU) := by
            rw [pullback.lift_snd]
            simp only [q_to_A₀, Category.assoc]
    have hQover_yon : yoneda.map (q_to_A₀ ij ≫ a₀) =
        ((Q_hom ij ≫ Z₀.hom).φ.hom : yoneda.obj (Q ij) ⟶ yoneda.obj (Spec Γ(Y, V))) := by
      rw [Functor.map_comp, ha₀_yon]
      exact (Category.assoc (yoneda.map (q_to_A₀ ij))
        (eZ₀.inv.hom : yoneda.obj A₀ ⟶ Z₀.left.V.obj) Z₀.hom.φ.hom).symm
    let g_A' : yoneda.obj A'_i ⟶ W_B.V.obj :=
      yoneda.map (S_B_U.affineCover.f ij.1 ≫ pullback.fst w_B hUaff.fromSpec) ≫ α_B
    have hcomp_W : (((((sectionPairFunctor stp hB hY).obj W_B).obj.map (Q_hom ij).op q₀).1.hom) :
        yoneda.obj (Q ij) ⟶ W_B.V.obj) = yoneda.map (q_to_A' ij) ≫ g_A' := by
      have h2 : q_to_P ij ≫ π₂ = q_to_A' ij ≫ S_B_U.affineCover.f ij.1 ≫ pullback.fst w_B hUaff.fromSpec := by
        calc q_to_P ij ≫ π₂
            = (pullback τ (S_B_U.affineCover.f ij.1)).affineCover.f ij.2 ≫
                pullback.fst τ (S_B_U.affineCover.f ij.1) ≫ (τ ≫ pullback.fst w_B hUaff.fromSpec) := by
              rw [pullback.lift_fst]
              simp only [q_to_P, Category.assoc]
          _ = (pullback τ (S_B_U.affineCover.f ij.1)).affineCover.f ij.2 ≫
                (pullback.fst τ (S_B_U.affineCover.f ij.1) ≫ τ) ≫ pullback.fst w_B hUaff.fromSpec := by
              simp only [Category.assoc]
          _ = (pullback τ (S_B_U.affineCover.f ij.1)).affineCover.f ij.2 ≫
                (pullback.snd τ (S_B_U.affineCover.f ij.1) ≫ S_B_U.affineCover.f ij.1) ≫
                pullback.fst w_B hUaff.fromSpec := by
              rw [pullback.condition]
          _ = q_to_A' ij ≫ S_B_U.affineCover.f ij.1 ≫ pullback.fst w_B hUaff.fromSpec := by
              simp only [q_to_A', Category.assoc]
      have h1 : ((Q_hom ij).φ.hom : yoneda.obj (Q ij) ⟶ Z₀.left.V.obj) ≫ q₀.1.hom =
          yoneda.map (q_to_P ij) ≫ (yoneda.map π₁ ≫ ψ₀) := by
        let eZ₀_inv : yoneda.obj A₀ ⟶ Z₀.left.V.obj := eZ₀.inv.hom
        change (yoneda.map (q_to_P ij ≫ π₁) ≫ eZ₀_inv) ≫ q₀.1.hom = _
        rw [Functor.map_comp, Category.assoc, Category.assoc]
      change ((Q_hom ij).φ.hom : yoneda.obj (Q ij) ⟶ Z₀.left.V.obj) ≫ q₀.1.hom = _
      rw [h1, ← hPcomm, ← Category.assoc, ← Functor.map_comp, h2, Functor.map_comp, Category.assoc]
    exact pullback_derivation_zero D hNat (Q_hom ij) _ _
      (sectionwiseNaturality stp hB hY W_B (Q_hom ij) s q₀)
      (derivation_zero_of_etale_factor p hY hB hUaff hVaff eVU D hLeib hD_one hVanishBase
        W_B s (Q ij) A'_i (Q_et ij).v (Q_et ij).isEtale (Q_hom ij ≫ Z₀.hom) e_i (q_to_A' ij)
        (q_to_A₀ ij ≫ a₀) hsch hQover_yon g_A'
        (((sectionPairFunctor stp hB hY).obj W_B).obj.map (Q_hom ij).op q₀) hcomp_W)

private lemma adj_factor_of_right {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C} {K Y : D} (ι : K ⟶ Y)
    (gK : X ⟶ R.obj K) (gY : X ⟶ R.obj Y) (h : gK ≫ R.map ι = gY) :
    (adj.homEquiv X K).symm gK ≫ ι = (adj.homEquiv X Y).symm gY := by
  rw [← Adjunction.homEquiv_naturality_right_symm, h]

/-- Abstract factorization lemma: if `ι : K ⟶ O_{X'}` is a sectionwise-injective morphism of
ring sheaves on `X'_et` through which every `sectionwiseValue g W s` factors, then the structure
map of `inducedEtaleRingedToposMorphism g` factors through `ι`. -/
lemma factor_inducedEtale_structureMap_of_sectionwise
    {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (K : Sheaf (etaleTopology X'.toSchPseudofunctor) CommRingCat.{u + 1})
    (ι : K ⟶ structureSheafCommRing X'.toSchPseudofunctor)
    (hι_inj : ∀ Z, Function.Injective (ι.hom.app Z).hom)
    (hLift : ∀ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : globalFunctions W.V.obj),
      ∃ v : (sectionPairFunctor g hX hX').obj W ⟶
        (sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj K,
        v ≫ (sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).map ι =
          sectionwiseValue g hX hX' W s) :
    let φ := inducedEtaleRingedToposMorphism g hX hX'
    ∀ (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (s : ((Sheaf.ringedInverseImage φ.geometric).obj
        (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op Z)),
      ∃ k : K.obj.obj (op Z), (ι.hom.app (op Z)).hom k = φ.structureMap.hom.app (op Z) s := by
  intro φ Z s
  let gm := inducedEtaleGeometricMorphism g hX hX'
  let JX := etaleTopology X.toSchPseudofunctor
  let JX' := etaleTopology X'.toSchPseudofunctor
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RX' := structureSheafCommRing X'.toSchPseudofunctor
  let TK := (Sheaf.ringedDirectImage gm).obj K
  let TY := (Sheaf.ringedDirectImage gm).obj RX'
  let ιK_dir : TK ⟶ TY := (Sheaf.ringedDirectImage gm).map ι
  let valK (W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (s : globalFunctions W.unop.V.obj) : TK.obj.obj W :=
    (hLift W.unop s).choose
  have hιK_dir_inj : ∀ (W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ),
      Function.Injective (ιK_dir.hom.app W).hom := by
    intro W u₁ u₂ hu
    let u₁' : (sectionPairFunctor g hX hX').obj W.unop ⟶
        (sheafCompose JX' (forget CommRingCat.{u + 1})).obj K := u₁
    let u₂' : (sectionPairFunctor g hX hX').obj W.unop ⟶
        (sheafCompose JX' (forget CommRingCat.{u + 1})).obj K := u₂
    show u₁' = u₂'
    ext Z q
    apply hι_inj Z
    exact congrArg (fun t : (sectionPairFunctor g hX hX').obj W.unop ⟶
      (sheafCompose JX' (forget CommRingCat.{u + 1})).obj RX' => t.hom.app Z q) hu
  have hιK_valK : ∀ (W : (AlgebraicSpaceEtaleObject X.toSchPseudofunctor)ᵒᵖ)
      (s : globalFunctions W.unop.V.obj),
      (ιK_dir.hom.app W).hom (valK W s) =
        (sectionwiseValue g hX hX' W.unop s : TY.obj.obj W) :=
    fun W s => (hLift W.unop s).choose_spec
  have hLaws := sectionwiseRingLaws g hX hX'
  let ηK : structurePresheaf X.toSchPseudofunctor ⟶ TK.obj :=
    { app := fun W =>
        let _ : CommRing (TK.obj.obj W) := (TK.obj.obj W).commRing
        let _ : CommRing (TY.obj.obj W) := (TY.obj.obj W).commRing
        @CommRingCat.ofHom ((structurePresheaf X.toSchPseudofunctor).obj W)
          (TK.obj.obj W) _ _
          { toFun := valK W
            map_zero' := hιK_dir_inj W ((hιK_valK W 0).trans
              (((hLaws.1 W.unop).1).trans
                ((ιK_dir.hom.app W).hom.map_zero).symm))
            map_one' := hιK_dir_inj W ((hιK_valK W 1).trans
              (((hLaws.1 W.unop).2.1).trans
                ((ιK_dir.hom.app W).hom.map_one).symm))
            map_add' := fun a b => hιK_dir_inj W (by
              have h1 := hιK_valK W (a + b)
              have h2 := (hLaws.1 W.unop).2.2.1 a b
              have h3 : (ιK_dir.hom.app W).hom (valK W a + valK W b) =
                  @Add.add (TY.obj.obj W) _ (sectionwiseValue g hX hX' W.unop a)
                    (sectionwiseValue g hX hX' W.unop b) := by
                rw [(ιK_dir.hom.app W).hom.map_add, hιK_valK W a, hιK_valK W b]; rfl
              exact h1.trans (h2.trans h3.symm))
            map_mul' := fun a b => hιK_dir_inj W (by
              have h1 := hιK_valK W (a * b)
              have h2 := (hLaws.1 W.unop).2.2.2 a b
              have h3 : (ιK_dir.hom.app W).hom (valK W a * valK W b) =
                  @Mul.mul (TY.obj.obj W) _ (sectionwiseValue g hX hX' W.unop a)
                    (sectionwiseValue g hX hX' W.unop b) := by
                rw [(ιK_dir.hom.app W).hom.map_mul, hιK_valK W a, hιK_valK W b]; rfl
              exact h1.trans (h2.trans h3.symm)) }
      naturality := fun W₁ W₂ f => by
        ext s
        let s' : globalFunctions W₁.unop.V.obj := s
        apply hιK_dir_inj W₂
        symm
        change (TK.obj.map f ≫ ιK_dir.hom.app W₂).hom (valK W₁ s') =
          (ιK_dir.hom.app W₂).hom (valK W₂ (globalFunctionsMap f.unop.φ.hom s'))
        rw [hιK_valK W₂, ιK_dir.hom.naturality f]
        change TY.obj.map f ((ιK_dir.hom.app W₁).hom (valK W₁ s')) = _
        rw [hιK_valK W₁ s']
        exact hLaws.2 W₁.unop W₂.unop f.unop s' }
  let gK : RX ⟶ TK :=
    ((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv
      (structurePresheaf X.toSchPseudofunctor) TK).symm ηK
  have hgK : gK ≫ ιK_dir = structureSheafRingMap g hX hX' := by
    change (gK ≫ ιK_dir : (presheafToSheaf JX CommRingCat.{u + 1}).obj
      (structurePresheaf X.toSchPseudofunctor) ⟶ TY) =
      structureSheafRingMap g hX hX'
    apply ((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
    have hRHS : ((sheafificationAdjunction JX CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor) TY) (structureSheafRingMap g hX hX') =
        { app := fun V =>
            @CommRingCat.ofHom ((structurePresheaf X.toSchPseudofunctor).obj V) (TY.obj.obj V)
              ((structurePresheaf X.toSchPseudofunctor).obj V).commRing (TY.obj.obj V).commRing
              { toFun := sectionwiseValue g hX hX' V.unop
                map_one' := (hLaws.1 V.unop).2.1
                map_mul' := (hLaws.1 V.unop).2.2.2
                map_zero' := (hLaws.1 V.unop).1
                map_add' := (hLaws.1 V.unop).2.2.1 }
          naturality := fun V V' f => by
            ext s; exact (hLaws.2 V.unop V'.unop f.unop s).symm } :=
      Equiv.apply_symm_apply _ _
    rw [hRHS]
    ext W s
    exact hιK_valK W s
  let hK := ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).homEquiv RX K).symm gK
  have hhK : hK ≫ ι = φ.structureMap :=
    adj_factor_of_right (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm)
      ι gK (structureSheafRingMap g hX hX') hgK
  exact ⟨(hK.hom.app (op Z)).hom s,
    congrArg (fun f : (Sheaf.ringedInverseImage gm).obj RX ⟶ RX' => (f.hom.app (op Z)).hom s) hhK⟩

/-- A presheaf of subrings of a `CommRingCat`-sheaf `R` is itself a sheaf whenever membership is
stable under restriction and local for the topology `J`. -/
lemma isSheaf_subring_presheaf {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u + 1})
    (Ksub : ∀ Z : C, Subring (R.obj.obj (op Z)))
    (hres : ∀ {Z₁ Z₂ : C} (h : Z₂ ⟶ Z₁) {a : R.obj.obj (op Z₁)},
      a ∈ Ksub Z₁ → R.obj.map h.op a ∈ Ksub Z₂)
    (hloc : ∀ (Z : C) (S : Sieve Z), S ∈ J Z → ∀ a : R.obj.obj (op Z),
      (∀ (W : C) (h : W ⟶ Z), S.arrows h → R.obj.map h.op a ∈ Ksub W) → a ∈ Ksub Z) :
    Presheaf.IsSheaf J
      ({ obj := fun Z => CommRingCat.of (Ksub Z.unop)
         map := fun {Z₁ Z₂} h => CommRingCat.ofHom
           { toFun := fun ⟨a, ha⟩ => ⟨R.obj.map h a, hres h.unop ha⟩
             map_zero' := Subtype.ext (map_zero _)
             map_one' := Subtype.ext (map_one _)
             map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
             map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
         map_id := fun Z => by
           ext ⟨a, _⟩
           change R.obj.map (𝟙 Z) a = a
           rw [R.obj.map_id]; rfl
         map_comp := fun h₁ h₂ => by
           ext ⟨a, _⟩
           change R.obj.map (h₁ ≫ h₂) a = R.obj.map h₂ (R.obj.map h₁ a)
           rw [R.obj.map_comp]; rfl } : Cᵒᵖ ⥤ CommRingCat.{u + 1}) := by
  have hRtype : Presieve.IsSheaf J (R.obj ⋙ forget CommRingCat.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose J (forget CommRingCat.{u + 1})).obj R).property
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget CommRingCat.{u + 1}),
    isSheaf_iff_isSheaf_of_type]
  intro Z S hS fam hcompat
  let famR : Presieve.FamilyOfElements (R.obj ⋙ forget CommRingCat.{u + 1}) S.arrows :=
    fun W h hh => (fam h hh).1
  have hcompatR : famR.Compatible := fun W₁ W₂ Z₀ g₁ g₂ f₁ f₂ hf₁ hf₂ hEq =>
    congrArg Subtype.val (hcompat g₁ g₂ hf₁ hf₂ hEq)
  have hS' : Sieve.generate S.arrows ∈ J Z := by rwa [Sieve.generate_sieve]
  obtain ⟨a, ha, haUniq⟩ := hRtype.isSheafFor S.arrows hS' famR hcompatR
  have haK : a ∈ Ksub Z := hloc Z S hS a fun W h hh => by
    have hEq : R.obj.map h.op a = (fam h hh).1 := ha h hh
    rw [hEq]; exact (fam h hh).2
  refine ⟨⟨a, haK⟩, fun W h hh => Subtype.ext (ha h hh), fun b hb => Subtype.ext ?_⟩
  exact haUniq b.1 fun W h hh => congrArg Subtype.val (hb h hh)

/-- For any slice derivation `D` on `Over V_et`, the subrings of sections whose pullbacks to
every object over `V_et` are annihilated by `D` form a subsheaf of rings of `O_Y`. -/
private def derivationKernelSubring {Y : Scheme.{u}}
    (V_et : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (D : ∀ T : Over V_et,
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left) →+
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left))
    (hLeib : ∀ (T : Over V_et)
      (a b : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left)),
      D T (a * b) = a * D T b + b * D T a)
    (Z : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :
    Subring ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op Z)) where
  carrier := { a | ∀ (Z' : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (g : Z' ⟶ Z) (f : Z' ⟶ V_et),
    D (Over.mk f) ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map g.op a) = 0 }
  zero_mem' Z' g f := by rw [map_zero, map_zero]
  one_mem' Z' g f := by
    rw [map_one]
    have h1 := hLeib (Over.mk f) 1 1
    simp only [mul_one, one_mul] at h1
    have h2 : D (Over.mk f) 1 + 0 = D (Over.mk f) 1 + D (Over.mk f) 1 := by simpa using h1
    exact (add_left_cancel h2).symm
  add_mem' ha hb Z' g f := by rw [map_add, map_add, ha Z' g f, hb Z' g f, add_zero]
  neg_mem' ha Z' g f := by rw [map_neg, map_neg, ha Z' g f, neg_zero]
  mul_mem' ha hb Z' g f := by
    rw [map_mul, hLeib, ha Z' g f, hb Z' g f, mul_zero, mul_zero, add_zero]

private lemma derivationKernelSubring_res {Y : Scheme.{u}}
    (V_et : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (D : ∀ T : Over V_et,
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left) →+
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left))
    (hLeib : ∀ (T : Over V_et)
      (a b : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left)),
      D T (a * b) = a * D T b + b * D T a)
    {Z₁ Z₂ : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
    (h : Z₂ ⟶ Z₁)
    {a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op Z₁)}
    (ha : a ∈ derivationKernelSubring V_et D hLeib Z₁) :
    (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map h.op a ∈
      derivationKernelSubring V_et D hLeib Z₂ := by
  intro Z' g f
  let R_Y := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  have hcomp : R_Y.obj.map g.op (R_Y.obj.map h.op a) = R_Y.obj.map (g ≫ h).op a := by
    change (R_Y.obj.map h.op ≫ R_Y.obj.map g.op) a = _
    rw [← R_Y.obj.map_comp, ← op_comp]
  change D (Over.mk f) (R_Y.obj.map g.op (R_Y.obj.map h.op a)) = 0
  rw [hcomp]
  exact ha Z' (g ≫ h) f

private lemma derivationKernelSubring_local {Y : Scheme.{u}}
    (V_et : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (D : ∀ T : Over V_et,
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left) →+
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left))
    (hLeib : ∀ (T : Over V_et)
      (a b : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left)),
      D T (a * b) = a * D T b + b * D T a)
    (hNat : ∀ {T₁ T₂ : Over V_et} (f : T₁ ⟶ T₂)
      (a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T₂.left)),
      D T₁ ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op a) =
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op (D T₂ a))
    (Z : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
    (S : Sieve Z) (hS : S ∈ etaleTopology (schemeStack Y).toSchPseudofunctor Z)
    (a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op Z))
    (hcov : ∀ (W : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) (h : W ⟶ Z),
      S.arrows h →
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map h.op a ∈
          derivationKernelSubring V_et D hLeib W) :
    a ∈ derivationKernelSubring V_et D hLeib Z := by
  let R_Y := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  have hRYtype : Presieve.IsSheaf JY (R_Y.obj ⋙ forget CommRingCat.{u + 1}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose JY (forget CommRingCat.{u + 1})).obj R_Y).property
  intro Z' g f
  have hS'cov : S.pullback g ∈ JY Z' := JY.pullback_stable g hS
  refine (hRYtype.isSeparated (S.pullback g) hS'cov).ext fun W h hh => ?_
  change R_Y.obj.map h.op (D (Over.mk f) (R_Y.obj.map g.op a)) = R_Y.obj.map h.op 0
  rw [map_zero]
  have hcomp : R_Y.obj.map h.op (R_Y.obj.map g.op a) = R_Y.obj.map (h ≫ g).op a := by
    change (R_Y.obj.map g.op ≫ R_Y.obj.map h.op) a = _
    rw [← R_Y.obj.map_comp, ← op_comp]
  have hmem := hcov W (h ≫ g) hh W (𝟙 W) (h ≫ f)
  have hid : R_Y.obj.map (𝟙 W).op (R_Y.obj.map (h ≫ g).op a) = R_Y.obj.map (h ≫ g).op a := by
    rw [op_id, R_Y.obj.map_id]; rfl
  rw [hid] at hmem
  exact pullback_derivation_zero D hNat (Z₀ := Over.mk f) h (R_Y.obj.map g.op a)
    (R_Y.obj.map (h ≫ g).op a) hcomp hmem

/-- For `V_et = affineOpenEtaleObj hVaff` with `V ≤ p ⁻¹ᵁ U`, any slice derivation `D`
on `Over V_et` constructed from a `Γ(B, U)`-derivation `d0` on `R_Y(V_et)` vanishes on the image
of `φ.structureMap` over every `T : Over V_et`. -/
theorem slice_derivation_vanishes_on_structureMap {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U)
    (D : ∀ T : Over (affineOpenEtaleObj hVaff),
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left) →+
      (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left))
    (hLeib : ∀ (T : Over (affineOpenEtaleObj hVaff))
      (a b : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T.left)),
      D T (a * b) = a * D T b + b * D T a)
    (hNat : ∀ {T₁ T₂ : Over (affineOpenEtaleObj hVaff)} (f : T₁ ⟶ T₂)
      (a : (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.obj (op T₂.left)),
      D T₁ ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op a) =
        (structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map f.left.op (D T₂ a))
    (hVanishBase : ∀ (T : Over (affineOpenEtaleObj hVaff)) (_hT : IsAffineEtaleObject T.left)
      (r : Γ(B, U)),
      D T ((structureSheafCommRing (schemeStack Y).toSchPseudofunctor).obj.map T.hom.op
        (etaleOpenSectionsEquiv hY hVaff ((p.appLE U V eVU).hom r))) = 0) :
    let φ := inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY
    ∀ (T : Over (affineOpenEtaleObj hVaff))
      (s : ((Sheaf.ringedInverseImage φ.geometric).obj
        (structureSheafCommRing (schemeStack B).toSchPseudofunctor)).obj.obj (op T.left)),
      D T (φ.structureMap.hom.app (op T.left) s) = 0 := by
  intro φ T s
  rcases T with ⟨T_left, ⟨⟩, T_hom⟩
  let stp := schemeStackHom p
  let V_et := affineOpenEtaleObj hVaff
  let R_Y := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  let Ksub := derivationKernelSubring V_et D hLeib
  let K_sheaf : Sheaf JY CommRingCat.{u + 1} :=
    ⟨_, isSheaf_subring_presheaf R_Y Ksub
      (derivationKernelSubring_res V_et D hLeib)
      (derivationKernelSubring_local V_et D hLeib hNat)⟩
  let ι_K : K_sheaf ⟶ R_Y :=
    ⟨{ app := fun Z => CommRingCat.ofHom (Ksub Z.unop).subtype
       naturality := fun _ _ _ => by ext ⟨_, _⟩; rfl }⟩
  have hSecMem : ∀ (W_B : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor)
      (s : globalFunctions W_B.V.obj)
      (Z : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
      (q : ((sectionPairFunctor stp hB hY).obj W_B).obj.obj (op Z)),
      ((sectionwiseValue stp hB hY W_B s).hom.app (op Z) q) ∈ Ksub Z :=
    fun W_B s Z q Z' g f =>
      sectionwiseValue_derivation_zero p hY hB hUaff hVaff eVU D hLeib hNat hVanishBase W_B s Z q Z' g f
  obtain ⟨k, hk⟩ := factor_inducedEtale_structureMap_of_sectionwise stp hB hY K_sheaf ι_K
    (fun _ => Subtype.val_injective) (fun W_B s =>
      ⟨⟨{ app := fun Z => TypeCat.ofHom fun q =>
            ⟨(sectionwiseValue stp hB hY W_B s).hom.app Z q, hSecMem W_B s Z.unop q⟩
          naturality := fun Z₁ Z₂ f => by
            ext q
            apply Subtype.ext
            exact (sectionwiseNaturality stp hB hY W_B f.unop s q).symm }⟩,
        by ext Z q; rfl⟩) T_left s
  have hmem_zero : ∀ a : R_Y.obj.obj (op T_left), a ∈ Ksub T_left →
      D (Over.mk T_hom) a = 0 := fun a ha => by
    have h1 := ha T_left (𝟙 T_left) T_hom
    have hid : R_Y.obj.map (𝟙 T_left).op a = a := by rw [op_id, R_Y.obj.map_id]; rfl
    rwa [hid] at h1
  change D (Over.mk T_hom) (φ.structureMap.hom.app (op T_left) s) = 0
  rw [← hk]
  exact hmem_zero k.1 k.2


end SliceVanishing

end HodgeAtoms.Stack.EtaleDiffLF

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_pullback_covering
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_whiskered_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_morphism_naturality

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition with an étale chart of a Deligne–Mumford stack is cocontinuous: a covering
sieve of the image of a scheme-charted object pulls back to a covering sieve, by transporting
the covering family to the chart's site and refining by scheme-charted arrows, each of which
maps under postcomposition through an arrow of the original family. -/
@[blueprint "stack_relative_differential_chart_site_cocontinuous"]
theorem relativeChartSiteFunctor_isCocontinuous {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (relativeChartSiteFunctor V).IsCocontinuous
      (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) := by
  refine ⟨?_⟩
  intro U S hS
  let F := relativeChartSiteFunctor V
  let F₀ := inducedFunctor
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)
  have hI₁ := etalePrecoverage_hasIsos X.toSchPseudofunctor
  have hI₂ := etalePrecoverage_stableBaseChange X.toSchPseudofunctor
  have hI₃ := etalePrecoverage_stableComposition X.toSchPseudofunctor
  have hI₄ := etalePrecoverage_hasPullbacks X.toSchPseudofunctor
  rw [etaleTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨R, hR, hRS⟩ := hS
  have hRet : ∀ ⦃W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄
      (r : W ⟶ F.obj U), R r → IsEtaleSpaceHom (EtaleSiteHom.φ r) :=
    by intro W r hr; exact ((etalePrecoverage_mem_iff R).mp hR).1 r hr
  have hRep := fun {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      (r : W ⟶ F.obj U) (hr : R r) =>
    (isEtaleSpaceHom_iff (EtaleSiteHom.φ r)).mp (hRet r hr)
  -- The transported covering presieve on `U.object` in the chart's étale site.
  let R' : Presieve U.object := fun {W'} r' =>
    ∃ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (r : W ⟶ F.obj U) (hrR : R r),
      ∃ (_ : W' = ⟨W.V, (Pseudofunctor.ofPresheafMap r.φ.hom).vcomp U.object.v,
          compositionRepresentableEtale _ _ (hRep r hrR) U.object.isEtale⟩),
        HEq r' (⟨r.φ, Iso.refl _⟩ :
          (⟨W.V, (Pseudofunctor.ofPresheafMap r.φ.hom).vcomp U.object.v,
            compositionRepresentableEtale _ _ (hRep r hrR) U.object.isEtale⟩ :
            AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor) ⟶ U.object)
  have hR' : R' ∈ etalePrecoverage (ofAlgSpace V.V).toSchPseudofunctor U.object := by
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · intro W' r' hr'
      obtain ⟨W, r, hrR, hW', hr'eq⟩ := hr'
      subst hW'
      obtain rfl : r' = ⟨r.φ, Iso.refl _⟩ := eq_of_heq hr'eq
      exact hRet r hrR
    · intro x
      obtain ⟨W, r, hrR, y, hy⟩ := ((etalePrecoverage_mem_iff R).mp hR).2 x
      exact ⟨⟨W.V, (Pseudofunctor.ofPresheafMap r.φ.hom).vcomp U.object.v,
          compositionRepresentableEtale _ _ (hRep r hrR) U.object.isEtale⟩,
        ⟨r.φ, Iso.refl _⟩, ⟨W, r, hrR, rfl, HEq.rfl⟩, y, hy⟩
  obtain ⟨Q, hQcover, hQS⟩ := schemeChart_pullbackCovering _ hR'
  refine (schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor).superset_covering
    (S := Sieve.generate Q) ?_ ?_
  · rw [Sieve.generate_le_iff]
    intro B g hgQ
    have hg0 : (Q.map F₀) g.hom := Presieve.map.of hgQ
    have hgen := hQS B.object g.hom hg0
    obtain ⟨W', u', r', hr'R', hu'⟩ := hgen
    obtain ⟨W, r, hrR, hW', hr'eq⟩ := hr'R'
    subst hW'
    obtain rfl : r' = ⟨r.φ, Iso.refl _⟩ := eq_of_heq hr'eq
    obtain ⟨g₀, rfl⟩ : ∃ g₀ : B.object ⟶ U.object, InducedCategory.homMk g₀ = g :=
      ⟨g.hom, by apply InducedCategory.hom_ext; rfl⟩
    change u' ≫ ⟨r.φ, Iso.refl _⟩ = g₀ at hu'
    subst hu'
    let W'Of : AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor :=
      ⟨W.V, (Pseudofunctor.ofPresheafMap r.φ.hom).vcomp U.object.v,
        compositionRepresentableEtale _ _ (hRep r hrR) U.object.isEtale⟩
    let r'Of : W'Of ⟶ U.object := ⟨r.φ, Iso.refl _⟩
    let e : sliceChartObj V W'Of ⟶ W :=
      EtaleSiteHom.ofComponents (𝟙 W.V)
        (fun T x => (r.α T x).symm)
        (fun {T T'} i x => by
          have h := EtaleSiteHom.α_naturality r i x
          have hnat := sliceChartMorphismNaturality hX V r'Of i x
          have hA : (((sliceChartObj V W'Of).v).naturality i.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk x)) =
              ((((relativeChartSiteFunctor V).obj U).v).app ⟨T'⟩).toFunctor.map
                (⟨by exact NatTrans.naturality_apply (EtaleSiteHom.φ r).hom i x⟩ :
                  (ULift.up (Discrete.mk ((EtaleSiteHom.φ r).hom.app T'
                    (((sliceChartObj V W'Of).V).obj.map i x)))) ⟶
                  (ULift.up (Discrete.mk ((((relativeChartSiteFunctor V).obj U).V).obj.map i
                    ((EtaleSiteHom.φ r).hom.app T x))))) ≫
              ((((relativeChartSiteFunctor V).obj U).v).naturality i.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((EtaleSiteHom.φ r).hom.app T x))) := by
            have hrα : ∀ (T : Scheme.{u}ᵒᵖ) (y : W'Of.V.obj.obj T), (r'Of.α T y).hom = 𝟙 _ :=
              fun T y => rfl
            simp only [hrα, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_id,
              CategoryTheory.Category.id_comp] at hnat
            have ee : (X.toSchPseudofunctor.map i.toLoc).toFunctor.map
                  (𝟙 (((V.v.app ⟨T⟩).toFunctor.obj
                    (((W'Of.v).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))))) = 𝟙 _ :=
              CategoryTheory.Functor.map_id _ _
            rw [ee] at hnat
            exact (Category.comp_id _).symm.trans hnat
          have hB : ((W.v).app ⟨T'⟩).toFunctor.map
                (⟨rfl⟩ :
                  (ULift.up (Discrete.mk (((sliceChartObj V W'Of).V).obj.map i x))) ⟶
                  (ULift.up (Discrete.mk (((sliceChartObj V W'Of).V).obj.map i x)))) = 𝟙 _ :=
              CategoryTheory.Functor.map_id _ _
          rw [hA, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, hB]
          refine Eq.trans ?_ (Category.id_comp _).symm
          rw [← Category.assoc, ← Category.assoc]
          have h2 := congrArg (· ≫ (X.toSchPseudofunctor.map i.toLoc).toFunctor.map
            (EtaleSiteHom.α r T x).inv) h
          simp only [← Category.assoc] at h2
          exact h2.symm.trans (by
            simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id]
            exact Category.comp_id _))
    let t : (relativeChartSiteFunctor V).obj B ⟶ W := sliceChartMorphism hX V u' ≫ e
    have ht : t ≫ r = F.map (InducedCategory.homMk (u' ≫ ⟨r.φ, Iso.refl _⟩)) := by
      refine EtaleSiteHom.ext_α rfl ?_
      intro T x
      apply heq_of_eq
      have e1 : ((t ≫ r).α T x).hom =
          ((V.v.app ⟨T⟩).toFunctor.mapIso (u'.α T x)).hom := by
        change (((sliceChartMorphism hX V u' ≫ e) ≫ r).α T x).hom = _
        simp only [sliceChartMorphism, e]
        rw [etaleSiteHom_α_comp, etaleSiteHom_α_comp, etaleSiteHom_α_ofComponents,
          etaleSiteHom_α_ofComponents]
        change ((((V.v.app ⟨T⟩).toFunctor.mapIso (u'.α T x)).hom ≫
            (r.α T (u'.φ.hom.app T x)).inv) ≫ (r.α T (u'.φ.hom.app T x)).hom) = _
        simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id,
          CategoryTheory.Category.comp_id]
      have e2 : ((F.map (InducedCategory.homMk (u' ≫ ⟨r.φ, Iso.refl _⟩))).α T x).hom =
          ((V.v.app ⟨T⟩).toFunctor.mapIso ((u' ≫ ⟨r.φ, Iso.refl _⟩).α T x)).hom :=
        congrArg Iso.hom (etaleSiteHom_α_ofComponents _ _ _ T x)
      have hrα' : ((⟨r.φ, Iso.refl _⟩ :
            (⟨W.V, (Pseudofunctor.ofPresheafMap r.φ.hom).vcomp U.object.v,
              compositionRepresentableEtale _ _ (hRep r hrR) U.object.isEtale⟩ :
              AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor) ⟶ U.object).α T
          (u'.φ.hom.app T x)).hom = 𝟙 _ := rfl
      rw [e1, e2]
      simp only [CategoryTheory.Functor.mapIso_hom, etaleSiteHom_α_comp, Iso.trans_hom, hrα',
        CategoryTheory.Category.comp_id]
    show S.arrows (F.map (InducedCategory.homMk (u' ≫ ⟨r.φ, Iso.refl _⟩)))
    rw [← ht]
    exact S.downward_closed (hRS W r hrR) t
  · rw [schemeObjectSite]
    exact Precoverage.generate_mem_toGrothendieck (Precoverage.mem_comap_iff.mpr hQcover)

end HodgeAtoms.Stack

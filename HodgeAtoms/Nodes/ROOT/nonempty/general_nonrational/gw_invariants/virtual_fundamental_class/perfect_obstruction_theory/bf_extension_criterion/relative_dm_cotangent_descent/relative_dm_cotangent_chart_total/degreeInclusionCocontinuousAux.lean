module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactCocontinuous
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The degree-`n` inclusion into the total simplicial étale site is cocontinuous. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialPullbackChartRestrictionIso.0.HodgeAtoms.Stack.simplicial_degreeInclusion_isCocontinuous_aux"]
theorem simplicial_degreeInclusion_isCocontinuous_aux
    (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (n : SemiSimplexCategoryᵒᵖ) :
    (SimplicialSpaceEtaleSite.degreeInclusion D n).IsCocontinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology D) := by
  classical
  set F := SimplicialSpaceEtaleSite.degreeInclusion D n with hFdef
  have hcanon : ∀ {S : AlgSpace.{u}} (φ : S ⟶ D.obj n) (hφ : IsEtaleSpaceHom φ),
      ((F.obj ⟨S, ofPresheafHom φ.hom, (isEtaleSpaceHom_iff φ).1 hφ⟩).obj.hom) = φ := by
    intro S φ hφ
    apply InducedCategory.hom_ext
    ext T x
    rfl
  have hφOf : ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (φ0 : W.V ⟶ D.obj n) (hφ0 : IsEtaleSpaceHom φ0)
      (e : W ≅ (⟨W.V, ofPresheafHom φ0.hom, (isEtaleSpaceHom_iff φ0).1 hφ0⟩ :
        AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor))
      (he : EtaleSiteHom.φ e.hom = 𝟙 W.V),
      φ0 = ((F.obj W).obj.hom) := by
    intro W φ0 hφ0 e he
    apply InducedCategory.hom_ext
    ext T x
    have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
      ((e.hom.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))
    rw [he] at h
    exact h.symm
  have key : ∀ (X : SimplicialSpaceEtaleSite D) (S : Sieve X),
      Precoverage.Saturate (SimplicialSpaceEtaleSite.precoverage D) X S →
      ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (f0 : F.obj W ⟶ X),
        (S.pullback f0).functorPullback F ∈
          etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor W := by
    intro X S hS
    induction hS with
    | of X R0 hR0 =>
      intro W f0
      rw [SimplicialSpaceEtaleSite.precoverage_mem_iff] at hR0
      obtain ⟨hR0iso, hR0surj⟩ := hR0
      let P : Presieve W := fun {Z} (g : Z ⟶ W) =>
        IsEtaleSpaceHom (EtaleSiteHom.φ g) ∧ Sieve.generate R0 (F.map g ≫ f0)
      have hPcov : Sieve.generate P ∈
          etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor W := by
        have hPpre : P ∈ etalePrecoverage (ofAlgSpace (D.obj n)).toSchPseudofunctor W := by
          rw [etalePrecoverage_mem_iff]
          refine ⟨fun {Z} g hg => hg.1, ?_⟩
          intro xw
          obtain ⟨Y, h, hhR, y, hy⟩ := hR0surj
            (Points.map (SimplicialSpaceEtaleSite.source.map f0).hom xw)
          obtain ⟨hhiso, hhet⟩ := hR0iso h hhR
          haveI : IsIso h.hom.right := hhiso
          let sh := SimplicialSpaceEtaleSite.source.map h
          let sf := SimplicialSpaceEtaleSite.source.map f0
          let Pspace : AlgSpace.{u} := ⟨_, isAlgebraicSpace_pullback sh.hom sf.hom
            (SimplicialSpaceEtaleSite.source.obj Y).property W.V.property
            (SimplicialSpaceEtaleSite.source.obj X).property⟩
          let p1 : Pspace ⟶ SimplicialSpaceEtaleSite.source.obj Y :=
            ⟨CategoryTheory.Limits.pullback.fst _ _⟩
          let p2 : Pspace ⟶ W.V := ⟨CategoryTheory.Limits.pullback.snd _ _⟩
          have hpb : IsPullback p1.hom p2.hom sh.hom sf.hom :=
            IsPullback.of_hasPullback _ _
          have hp2et : IsEtaleSpaceHom p2 :=
            isEtaleSpaceHom_of_isPullback_fst p2 p1 sf sh hpb.flip hhet
          obtain ⟨zpt, hzpt⟩ := points_lift_of_presheaf_isPullback hpb.flip xw y hy.symm
          obtain ⟨φW, hφWet, eW, heW⟩ :=
            (algebraicSpace_etaleSite_comparison (D.obj n)).1 W
          have hφW : φW = ((F.obj W).obj.hom) := hφOf W φW hφWet eW heW
          let φZ : Pspace ⟶ D.obj n := p2 ≫ φW
          have hφZet : IsEtaleSpaceHom φZ := isEtaleSpaceHom_comp p2 φW hp2et hφWet
          let Zobj : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
            ⟨Pspace, ofPresheafHom φZ.hom, (isEtaleSpaceHom_iff φZ).1 hφZet⟩
          let stdW : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
            ⟨W.V, ofPresheafHom φW.hom, (isEtaleSpaceHom_iff φW).1 hφWet⟩
          obtain ⟨g0, hg0, -⟩ := ((algebraicSpace_etaleSite_comparison (D.obj n)).2
            Zobj stdW φZ φW rfl rfl).2 p2 rfl
          have hinvW : EtaleSiteHom.φ eW.inv = 𝟙 W.V := by
            have hh := congrArg EtaleSiteHom.φ eW.inv_hom_id
            change EtaleSiteHom.φ eW.inv ≫ EtaleSiteHom.φ eW.hom = 𝟙 W.V at hh
            simpa [heW] using hh
          let g : Zobj ⟶ W := g0 ≫ eW.inv
          have hgφ : EtaleSiteHom.φ g = p2 := by
            rw [EtaleSiteHom.comp_φ, hg0, hinvW, Category.comp_id]
          let rs : n ⟶ Y.obj.right := f0.hom.right ≫ CategoryTheory.inv h.hom.right
          have hφZcanon : ((F.obj Zobj).obj.hom) = φZ := hcanon φZ hφZet
          have hf0w : sf ≫ X.obj.hom = φW ≫ D.map f0.hom.right := by
            have hw0 := f0.hom.w
            rw [hφW]
            exact hw0
          have hhw : sh ≫ X.obj.hom = Y.obj.hom ≫ D.map h.hom.right := h.hom.w
          have hpbw : p1 ≫ sh = p2 ≫ sf := by
            apply InducedCategory.hom_ext
            exact hpb.w
          have hrs : rs ≫ h.hom.right = f0.hom.right := by
            show (f0.hom.right ≫ CategoryTheory.inv h.hom.right) ≫ h.hom.right =
              f0.hom.right
            exact (Category.assoc _ _ _).trans
              ((congrArg (f0.hom.right ≫ ·) (IsIso.inv_hom_id h.hom.right)).trans
                (Category.comp_id _))
          have hw : p1 ≫ Y.obj.hom = φZ ≫ D.map rs := by
            haveI : IsIso (D.map h.hom.right) := Functor.map_isIso D h.hom.right
            apply (cancel_mono (D.map h.hom.right)).mp
            calc (p1 ≫ Y.obj.hom) ≫ D.map h.hom.right
                = p1 ≫ (sh ≫ X.obj.hom) :=
                  (Category.assoc _ _ _).trans (congrArg (p1 ≫ ·) hhw.symm)
              _ = p2 ≫ (sf ≫ X.obj.hom) :=
                  (Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ X.obj.hom) hpbw).trans (Category.assoc _ _ _))
              _ = (p2 ≫ φW) ≫ D.map f0.hom.right :=
                  (congrArg (p2 ≫ ·) hf0w).trans (Category.assoc _ _ _).symm
              _ = (φZ ≫ D.map rs) ≫ D.map h.hom.right := by
                  change (p2 ≫ φW) ≫ D.map f0.hom.right =
                    ((p2 ≫ φW) ≫ D.map rs) ≫ D.map h.hom.right
                  rw [Category.assoc (p2 ≫ φW) (D.map rs) (D.map h.hom.right),
                    ← Functor.map_comp D rs h.hom.right, hrs]
          let s : F.obj Zobj ⟶ Y := ObjectProperty.homMk
            { left := p1
              right := rs
              w := by
                change p1 ≫ Y.obj.hom = ((F.obj Zobj).obj.hom) ≫ D.map rs
                rw [hφZcanon]
                exact hw }
          have hcomp : F.map g ≫ f0 = s ≫ h := by
            apply ObjectProperty.hom_ext
            apply CommaMorphism.ext
            · change EtaleSiteHom.φ g ≫ sf = p1 ≫ sh
              rw [hgφ]
              exact hpbw.symm
            · change 𝟙 n ≫ f0.hom.right = rs ≫ h.hom.right
              exact (Category.id_comp f0.hom.right).trans hrs.symm
          refine ⟨Zobj, g, ⟨?_, ?_⟩, zpt, ?_⟩
          · rw [hgφ]
            exact hp2et
          · rw [hcomp]
            exact (Sieve.generate R0).downward_closed (Sieve.le_generate R0 Y h hhR) s
          · rw [hgφ]
            exact hzpt
        exact Precoverage.generate_mem_toGrothendieck hPpre
      refine GrothendieckTopology.superset_covering _ ?_ hPcov
      rw [Sieve.generate_le_iff]
      intro Z g hg
      exact hg.2
    | top X =>
      intro W f0
      rw [Sieve.pullback_top, Sieve.functorPullback_top]
      exact (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).top_mem W
    | pullback X S hS Y f ih =>
      intro W f0
      rw [← Sieve.pullback_comp]
      exact ih W (f0 ≫ f)
    | transitive X S R hS hR ihS ihR =>
      intro W f0
      refine (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).transitive
        (ihS W f0) _ ?_
      intro Z g hgZ
      have hgS : S (F.map g ≫ f0) := hgZ
      have h1 := ihR hgS Z (𝟙 (F.obj Z))
      rw [Sieve.pullback_id] at h1
      rw [← Sieve.functorPullback_pullback, ← Sieve.pullback_comp]
      exact h1
  constructor
  intro W S hS
  rw [SimplicialSpaceEtaleSite.topology_eq] at hS
  have hS' : Precoverage.Saturate (SimplicialSpaceEtaleSite.precoverage D) (F.obj W) S := hS
  have hmain := key (F.obj W) S hS' W (𝟙 (F.obj W))
  rwa [Sieve.pullback_id] at hmain


end HodgeAtoms.Stack

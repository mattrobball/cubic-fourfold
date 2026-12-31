module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.Concepts.etale_pullback_comparison_coherence
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.terminal
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.rank_one_of_isInvertible
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.push_unit
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_unit
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import TauCeti.AlgebraicGeometry.Sites.Big.FullyFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

/-! # A section of a line on the small étale site as a section of a line bundle -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
/-- The global sections of a bundle on a stack. -/
local notation "Γ(" E ")" => Functor.sections (PresheafOfModules.presheaf (SheafOfModules.val
  (StackFiniteLocallyFreeModule.carrier E)) ⋙ CategoryTheory.forget AddCommGrpCat)

/-- Pointwise extraction at a test point of a map from the unit bundle, evaluated
at the canonical section, agrees with the conjugated carrier morphism. -/
theorem pullbackHom_unit_arrowApp {X : StackInGroupoids.{0}}
    {E : StackFiniteLocallyFreeModule X}
    (δ : (stackFiniteLocallyFree_unit X).carrier ⟶ E.carrier)
    (e1 : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_unit X).carrier.val.obj (op y))
    (y0 : X.toSchPseudofunctor.CoGrothendieck) :
    ((Scheme.Modules.pullback (𝟙 y0.base)).map
      (stackFiniteLocallyFree_pullbackHom δ y0).hom).app ⊤
      (((stackFiniteLocallyFree_unit X).pullbackIso y0).hom.app
        (op (Over.mk (𝟙 y0))) (e1 y0)) =
    ((E.pullbackIso y0).hom.app (op (Over.mk (𝟙 y0)))).hom
      ((δ.val.app (op y0)).hom (e1 y0)) := by
  have h := stackFiniteLocallyFree_pullbackHom_arrowApp δ (𝟙 y0)
    (((stackFiniteLocallyFree_unit X).pullbackIso y0).hom.app
      (op (Over.mk (𝟙 y0))) (e1 y0))
  have hidUE : ((stackFiniteLocallyFree_unit X).pullbackIso y0).inv.app
        (op (Over.mk (𝟙 y0)))
        (((stackFiniteLocallyFree_unit X).pullbackIso y0).hom.app
          (op (Over.mk (𝟙 y0))) (e1 y0)) = e1 y0 := by
    have key : ((stackFiniteLocallyFree_unit X).pullbackIso y0).hom.app
          (op (Over.mk (𝟙 y0))) ≫
        ((stackFiniteLocallyFree_unit X).pullbackIso y0).inv.app
          (op (Over.mk (𝟙 y0))) = 𝟙 _ :=
      (PresheafOfModules.comp_app _ _ _).symm.trans
        ((congrArg (fun θ => θ.app (op (Over.mk (𝟙 y0))))
          ((stackFiniteLocallyFree_unit X).pullbackIso y0).hom_inv_id).trans
          (PresheafOfModules.id_app _ _))
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) (e1 y0)
  rw [hidUE] at h
  exact h

/-- If a map from a Cartesian bundle sends every scalar multiple of a given
section to the corresponding scalar multiple of its value at every test point
over a given test point, and vanishes on that section at all of them, its
pointwise extraction there is zero. -/
theorem pullbackHom_eq_zero_of_forall_app {X : StackInGroupoids.{0}}
    {M₀ M₁ : StackFiniteLocallyFreeModule X}
    (δ : M₀.carrier ⟶ M₁.carrier)
    (e1 : ∀ y : X.toSchPseudofunctor.CoGrothendieck, M₀.carrier.val.obj (op y))
    (rr : ∀ (y : X.toSchPseudofunctor.CoGrothendieck), M₀.carrier.val.obj (op y) →
        (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
          X.isGroupoid)).obj.obj (op y))
    (hδapp : ∀ (y : X.toSchPseudofunctor.CoGrothendieck)
      (a : M₀.carrier.val.obj (op y)),
      (δ.val.app (op y)).hom a = (rr y a) • ((δ.val.app (op y)).hom (e1 y)))
    {y0 : X.toSchPseudofunctor.CoGrothendieck}
    (h : ∀ {z : X.toSchPseudofunctor.CoGrothendieck} (q : z ⟶ y0),
      (δ.val.app (op z)).hom (e1 z) = 0) :
    stackFiniteLocallyFree_pullbackHom δ y0 = 0 := by
  apply ObjectProperty.hom_ext
  apply Functor.Faithful.map_injective (F := Scheme.bigPresheafFunctor y0.base)
  apply PresheafOfModules.hom_ext
  intro Top
  obtain ⟨T₀⟩ := Top
  ext s
  change (ConcreteCategory.hom (((Scheme.bigPresheafFunctor y0.base).map
      (stackFiniteLocallyFree_pullbackHom δ y0).hom).app (op T₀))) s =
    (ConcreteCategory.hom (((Scheme.bigPresheafFunctor y0.base).map
      ((0 : M₀.pullback y0 ⟶ M₁.pullback y0).hom)).app (op T₀))) s
  refine (Scheme.bigPresheafFunctor_map_app_apply
    (stackFiniteLocallyFree_pullbackHom δ y0).hom T₀ s).trans ?_
  refine (stackFiniteLocallyFree_pullbackHom_arrowApp δ
    (Pseudofunctor.CoGrothendieck.cartesianLift y0.fiber T₀.hom) s).trans ?_
  refine (congrArg _ (hδapp _ _)).trans ?_
  rw [h (Pseudofunctor.CoGrothendieck.cartesianLift y0.fiber T₀.hom)]
  simp only [smul_zero, ObjectProperty.zero_hom, Functor.map_zero,
    PresheafOfModules.zero_app, LinearMap.zero_apply]
  exact map_zero _

/-- **A section of a line on the small étale site is a section of a line bundle.** A map from the structure sheaf to an
invertible module on the small étale site of a stack comes from a section of a line bundle on the stack. The section
vanishes at a test object exactly when the pull-back of the map to the test scheme is zero. -/
theorem exists_bundle_section_of_etale_map {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    [TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N]
    (f : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⟶ N) :
    ∃ (E : StackFiniteLocallyFreeModule X) (s : Γ(E)),
      (∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = 1) ∧
      Nonempty (stackFiniteLocallyFree_toEtale E ≅
        (SheafOfModules.restrictScalars.{1} (structureSheafComparison X).inv).obj N) ∧
      ∀ (T : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
        s.1 (op ⟨T, x⟩) = (0 : E.carrier.val.obj (op ⟨T, x⟩)) ↔
          (dmModulePullback (projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck)) hX
            (schemeStack_isDeligneMumford T)).map f = 0 := by
  classical
  haveI : TauCeti.SheafOfModules.IsInvertible
      ((SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj N) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv N
  have hRankG : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj N) 1 :=
    etaleModuleHasRank_one_of_isInvertible _
  obtain ⟨E, hE_rank, ⟨eToEtale⟩⟩ :=
    stackFiniteLocallyFree_ofEtale_hasRank hX _ 1 hRankG
  obtain ⟨unitIsoS⟩ := stackFiniteLocallyFree_toEtale_unit_iso (Y := X)
  obtain ⟨iso2⟩ := restrictScalars_unit_of_iso (structureSheafComparison X).symm
  obtain ⟨unitCarrierIso⟩ := stackFiniteLocallyFree_unit_carrierIso X
  set φ : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_unit X) ⟶
      stackFiniteLocallyFree_toEtale E :=
    unitIsoS.hom ≫ iso2.symm.hom ≫
      (SheafOfModules.restrictScalars (structureSheafComparison X).inv).map f ≫
        eToEtale.inv with hφdef
  have hbij := stackFiniteLocallyFree_toEtaleMap_bijective
    (⟨X, toTerminalSchemeStack⟩ : StackOver (Spec (.of (ULift.{0} ℤ)))) hX
    (stackFiniteLocallyFree_unit X) E
    (fun x t => stackFiniteLocallyFree_unit_rank X x t) hE_rank
  obtain ⟨δ, hδ⟩ := hbij.2 φ
  set R1 := ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
    X.isGroupoid) with hR1
  let oneU := fun j => (1 : R1.obj.obj j)
  let e1 : ∀ y : X.toSchPseudofunctor.CoGrothendieck,
      (stackFiniteLocallyFree_unit X).carrier.val.obj (op y) :=
    fun y => (unitCarrierIso.inv.val.app (op y)).hom (oneU (op y))
  have he1nat : ∀ {j j' : X.toSchPseudofunctor.CoGrothendieckᵒᵖ} (fm : j ⟶ j'),
      ((stackFiniteLocallyFree_unit X).carrier.val.map fm).hom (e1 j.unop) = e1 j'.unop := by
    intro j j' fm
    have hnatU := PresheafOfModules.naturality_apply
      unitCarrierIso.inv.val fm (oneU j)
    have hmap1 : ((SheafOfModules.unit R1).val.map fm) (oneU j) = oneU j' := by
      show (R1.obj.map fm).hom (1 : R1.obj.obj j) = 1
      exact map_one _
    rw [hmap1] at hnatU
    exact hnatU.symm
  let s : Γ(E) :=
    { val := fun y => (δ.val.app y).hom (e1 y.unop)
      property := by
        intro j j' fm
        show (E.carrier.val.map fm).hom ((δ.val.app j).hom (e1 j.unop)) =
          (δ.val.app j').hom (e1 j'.unop)
        rw [← he1nat fm]
        exact (PresheafOfModules.naturality_apply δ.val fm (e1 j.unop)).symm }
  refine ⟨E, s, hE_rank, ⟨eToEtale⟩, fun T x => ?_⟩
  set pT := projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck) with hpT
  set δp := stackFiniteLocallyFree_pullbackMap pT δ with hδpdef
  have hsT : s.1 (op ⟨T, x⟩) = (δ.val.app (op ⟨T, x⟩)).hom (e1 ⟨T, x⟩) := rfl
  have hziso : ∀ {C : Type 2} [Category C] [CategoryTheory.Limits.HasZeroMorphisms C]
      {A B F G : C} (i : A ⟶ B) (j : F ⟶ G) [IsIso i] [IsIso j] (y : B ⟶ F),
      (i ≫ y ≫ j = 0) ↔ y = 0 := by
    intro C _ _ A B F G i j _ _ y
    constructor
    · intro h
      have hy : y = inv i ≫ (i ≫ y ≫ j) ≫ inv j := by simp [Category.assoc]
      rw [hy, h]; simp
    · intro h; rw [h]; simp
  have hA : s.1 (op ⟨T, x⟩) = 0 ↔ δp = 0 := by
    let rr : ∀ (y : X.toSchPseudofunctor.CoGrothendieck),
        (stackFiniteLocallyFree_unit X).carrier.val.obj (op y) → R1.obj.obj (op y) :=
      fun y a => (unitCarrierIso.hom.val.app (op y)).hom a
    have hδapp : ∀ (y : X.toSchPseudofunctor.CoGrothendieck)
        (a : (stackFiniteLocallyFree_unit X).carrier.val.obj (op y)),
        (δ.val.app (op y)).hom a =
          (rr y a) • ((δ.val.app (op y)).hom (e1 y)) := by
      intro y a
      have h1 : (rr y a) • (oneU (op y)) = rr y a := by
        show (rr y a) • (1 : R1.obj.obj (op y)) = _
        rw [smul_eq_mul, mul_one]
      have key : (unitCarrierIso.hom.val.app (op y)) ≫
          (unitCarrierIso.inv.val.app (op y)) = 𝟙 _ :=
        (PresheafOfModules.comp_app _ _ _).symm.trans
          ((congrArg (fun θ => θ.val.app (op y)) unitCarrierIso.hom_inv_id).trans
            (PresheafOfModules.id_app _ _))
      have ha : a = (unitCarrierIso.inv.val.app (op y)).hom
          ((rr y a) • (oneU (op y))) := by
        rw [h1]
        exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) a).symm
      exact (congrArg ((δ.val.app (op y)).hom) ha).trans
        ((congrArg ((δ.val.app (op y)).hom)
          (map_smul ((unitCarrierIso.inv.val.app (op y)).hom) (rr y a) (oneU (op y)))).trans
          (map_smul ((δ.val.app (op y)).hom) (rr y a)
            ((unitCarrierIso.inv.val.app (op y)).hom (oneU (op y)))))
    have hδnatgen : ∀ {z : X.toSchPseudofunctor.CoGrothendieck} (q : z ⟶ ⟨T, x⟩),
        (δ.val.app (op z)).hom (e1 z) =
          (E.carrier.val.map (op q)).hom ((δ.val.app (op ⟨T, x⟩)).hom (e1 ⟨T, x⟩)) := by
      intro z q
      have h1 := PresheafOfModules.naturality_apply δ.val (op q) (e1 ⟨T, x⟩)
      have h2 : (δ.val.app (op z)).hom
          (((stackFiniteLocallyFree_unit X).carrier.val.map (op q)).hom (e1 ⟨T, x⟩)) =
          (E.carrier.val.map (op q)).hom ((δ.val.app (op ⟨T, x⟩)).hom (e1 ⟨T, x⟩)) := h1
      rwa [he1nat] at h2
    have hmapobj : ∀ y : (schemeStack T).toSchPseudofunctor.CoGrothendieck,
        (Pseudofunctor.CoGrothendieck.map pT).obj y =
          Pseudofunctor.CoGrothendieck.domainCartesianLift x
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv _ y.fiber) := fun y => by
          cases y with
          | mk Y a =>
            simp only [hpT, projectiveBundlePoint, Pseudofunctor.CoGrothendieck.map,
              Pseudofunctor.yonedaPullbackObj_app,
              Pseudofunctor.yonedaPullbackApp_toFunctor_obj]; rfl
    constructor
    · -- Forward: s(T,x) = 0 → δp = 0, via pullbackHom at ⟨T,x⟩ and transport.
      intro hs
      have hs0 : (δ.val.app (op ⟨T, x⟩)).hom (e1 ⟨T, x⟩) = 0 := hsT.symm.trans hs
      have hPT : stackFiniteLocallyFree_pullbackHom δ ⟨T, x⟩ = 0 :=
        pullbackHom_eq_zero_of_forall_app δ e1 rr hδapp (fun {z} q => by
          rw [hδnatgen q, hs0, map_zero]; rfl)
      have hPD : ∀ (U : Scheme.{0}) (u : U ⟶ T),
          stackFiniteLocallyFree_pullbackHom δ
            (Pseudofunctor.CoGrothendieck.domainCartesianLift x u) = 0 := by
        intro U u
        have htr := stackFiniteLocallyFree_pullbackHom_trans δ
          (Pseudofunctor.CoGrothendieck.cartesianLift x u)
        rw [hPT] at htr
        simpa using htr.symm
      have hδp0 : δp = 0 := by
        apply stackFiniteLocallyFree_pullbackHom_ext (f := δp) (g := 0)
        intro y
        have key : ∀ {z : X.toSchPseudofunctor.CoGrothendieck},
            z = Pseudofunctor.CoGrothendieck.domainCartesianLift x
              (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv _ y.fiber) →
            stackFiniteLocallyFree_pullbackHom δ z = 0 := by
          rintro z rfl
          exact hPD _ _
        rw [hδpdef]
        refine (stackFiniteLocallyFree_pullbackHom_pullbackMap pT δ y).trans ?_
        rw [key (hmapobj y), stackFiniteLocallyFree_pullbackHom_zero]; rfl
      exact hδp0
    · -- Backward: δp = 0 → s(T,x) = 0, via pullbackHom at the identity point.
      intro hδp0
      have h1 : stackFiniteLocallyFree_pullbackHom δ
          (Pseudofunctor.CoGrothendieck.map pT |>.obj ⟨T, ⟨⟨𝟙 T⟩⟩⟩) = 0 := by
        have h2 := stackFiniteLocallyFree_pullbackHom_pullbackMap pT δ ⟨T, ⟨⟨𝟙 T⟩⟩⟩
        rw [← hδpdef, hδp0, stackFiniteLocallyFree_pullbackHom_zero] at h2
        exact h2.symm
      rw [hmapobj] at h1
      have hid1 : CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv _
          (⟨⟨𝟙 T⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) = 𝟙 T := rfl
      rw [hid1] at h1
      have htr := stackFiniteLocallyFree_pullbackHom_trans δ
        (Pseudofunctor.CoGrothendieck.cartesianLift x (𝟙 T))
      rw [h1] at htr
      simp only [CategoryTheory.Limits.HasZeroMorphisms.comp_zero] at htr
      have hmap0 : (FiniteLocallyFreeSheaf.pullback (𝟙 T)).map
          (stackFiniteLocallyFree_pullbackHom δ ⟨T, x⟩) = 0 := by
        simpa using htr
      have hPT : stackFiniteLocallyFree_pullbackHom δ ⟨T, x⟩ = 0 := by
        have hθ : (FiniteLocallyFreeSheaf.pullbackId T).inv.app _ ≫
            (FiniteLocallyFreeSheaf.pullback (𝟙 T)).map
              (stackFiniteLocallyFree_pullbackHom δ ⟨T, x⟩) ≫
            (FiniteLocallyFreeSheaf.pullbackId T).hom.app _ =
          stackFiniteLocallyFree_pullbackHom δ ⟨T, x⟩ := by
          rw [(FiniteLocallyFreeSheaf.pullbackId T).hom.naturality]
          simp only [Functor.id_map, ← CategoryTheory.Category.assoc,
            ← NatTrans.comp_app, (FiniteLocallyFreeSheaf.pullbackId T).inv_hom_id,
            NatTrans.id_app, CategoryTheory.Category.id_comp]
        rw [← hθ, hmap0]
        simp
      have hf := pullbackHom_unit_arrowApp δ e1 ⟨T, x⟩
      rw [hPT] at hf
      simp only [ObjectProperty.zero_hom, Functor.map_zero, PresheafOfModules.zero_app,
        LinearMap.zero_apply] at hf
      have hf' : ((E.pullbackIso ⟨T, x⟩).hom.app (op (Over.mk (𝟙 (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))))).hom
          ((δ.val.app (op ⟨T, x⟩)).hom (e1 ⟨T, x⟩)) = 0 := hf.symm
      have hidE : ∀ t : E.carrier.val.obj (op ⟨T, x⟩),
          ((E.pullbackIso ⟨T, x⟩).inv.app (op (Over.mk (𝟙 (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))))).hom
            (((E.pullbackIso ⟨T, x⟩).hom.app (op (Over.mk (𝟙 (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))))).hom t) = t := by
        intro t
        have key : (E.pullbackIso ⟨T, x⟩).hom.app (op (Over.mk (𝟙 (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck)))) ≫
            (E.pullbackIso ⟨T, x⟩).inv.app (op (Over.mk (𝟙 (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck)))) = 𝟙 _ :=
          (PresheafOfModules.comp_app _ _ _).symm.trans
            ((congrArg (fun θ => θ.app (op (Over.mk (𝟙 (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck)))))
              (E.pullbackIso ⟨T, x⟩).hom_inv_id).trans
              (PresheafOfModules.id_app _ _))
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) t
      have hf2 := congrArg (((E.pullbackIso ⟨T, x⟩).inv.app
        (op (Over.mk (𝟙 (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck))))).hom) hf'
      rw [hidE] at hf2
      exact hsT.trans (hf2.trans (map_zero _))
  have hB : δp = 0 ↔
      (dmModulePullback pT hX (schemeStack_isDeligneMumford T)).map f = 0 := by
    haveI := stackFiniteLocallyFree_etalePullbackComparison_iso pT hX
      (schemeStack_isDeligneMumford T) (stackFiniteLocallyFree_unit X)
    haveI := stackFiniteLocallyFree_etalePullbackComparison_iso pT hX
      (schemeStack_isDeligneMumford T) E
    have hnat := stackFiniteLocallyFree_etalePullbackComparison_naturality pT hX
      (schemeStack_isDeligneMumford T) δ
    rw [hδ] at hnat
    have hcounit : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          ((SheafOfModules.restrictScalars (structureSheafComparison X).inv).map f) =
        (sheafRestrictEquiv (structureSheafComparison X)).counitIso.hom.app _ ≫ f ≫
          (sheafRestrictEquiv (structureSheafComparison X)).counitIso.inv.app _ := by
      have hn := (sheafRestrictEquiv (structureSheafComparison X)).counitIso.hom.naturality f
      rw [Functor.comp_map] at hn
      exact (Iso.eq_comp_inv _).mpr hn
    have hRhφ : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map φ =
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map unitIsoS.hom ≫
          (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map iso2.symm.hom ≫
            (sheafRestrictEquiv (structureSheafComparison X)).counitIso.hom.app
              (SheafOfModules.unit
                (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) ≫ f ≫
          ((sheafRestrictEquiv (structureSheafComparison X)).counitIso.inv.app N ≫
            (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
              eToEtale.inv) := by
      rw [hφdef]
      simp only [Functor.map_comp, hcounit, CategoryTheory.Category.assoc]; rfl
    haveI : IsIso ((sheafRestrictEquiv (structureSheafComparison X)).counitIso.hom.app
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :=
      inferInstanceAs (IsIso (((sheafRestrictEquiv
        (structureSheafComparison X)).counitIso.app
        (SheafOfModules.unit
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))).hom))
    haveI : IsIso ((sheafRestrictEquiv (structureSheafComparison X)).counitIso.inv.app N) :=
      inferInstanceAs (IsIso (((sheafRestrictEquiv
        (structureSheafComparison X)).counitIso.app N).inv))
    have hzero1 : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism pT hX (schemeStack_isDeligneMumford T))).map
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map φ) = 0 ↔
        (dmModulePullback pT hX (schemeStack_isDeligneMumford T)).map f = 0 := by
      haveI : IsIso (((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism pT hX
              (schemeStack_isDeligneMumford T))).map
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
            unitIsoS.hom)) ≫
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism pT hX
              (schemeStack_isDeligneMumford T))).map
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
              iso2.symm.hom ≫
            (sheafRestrictEquiv (structureSheafComparison X)).counitIso.hom.app
              (SheafOfModules.unit
                (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))))) := by
        apply IsIso.comp_isIso'
        · exact Functor.map_isIso _ _
        · haveI : IsIso ((SheafOfModules.restrictScalars
                (structureSheafComparison X).hom).map iso2.symm.hom ≫
              (sheafRestrictEquiv (structureSheafComparison X)).counitIso.hom.app
                (SheafOfModules.unit
                  (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :=
            IsIso.comp_isIso' (Functor.map_isIso _ _)
              (inferInstanceAs (IsIso (((sheafRestrictEquiv
                (structureSheafComparison X)).counitIso.app
                (SheafOfModules.unit
                  (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))).hom)))
          exact Functor.map_isIso _ _
      haveI : IsIso ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism pT hX
              (schemeStack_isDeligneMumford T))).map
          ((sheafRestrictEquiv (structureSheafComparison X)).counitIso.inv.app N ≫
            (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
              eToEtale.inv)) := by
        haveI : IsIso eToEtale.inv :=
          inferInstanceAs (IsIso eToEtale.symm.hom)
        haveI : IsIso ((sheafRestrictEquiv (structureSheafComparison X)).counitIso.inv.app N ≫
            (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
              eToEtale.inv) :=
          IsIso.comp_isIso'
            (inferInstanceAs (IsIso (((sheafRestrictEquiv
              (structureSheafComparison X)).counitIso.app N).inv)))
            (inferInstanceAs (IsIso
              (((SheafOfModules.restrictScalars
                (structureSheafComparison X).hom).mapIso eToEtale.symm).hom)))
        exact Functor.map_isIso _ _
      rw [dmModulePullback_def, hRhφ]
      simp only [Functor.map_comp]
      exact hziso _ _ _
    have hzero2 : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism pT hX (schemeStack_isDeligneMumford T))).map
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map φ) = 0 ↔
        (SheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack T)).hom).map
          (stackFiniteLocallyFree_toEtaleMap δp) = 0 := by
      constructor
      · intro h
        rw [h] at hnat
        simp only [CategoryTheory.Limits.HasZeroMorphisms.zero_comp] at hnat
        rw [← hδpdef] at hnat
        exact (hziso _ (𝟙 _) _).mp (by rw [Category.comp_id]; exact hnat.symm)
      · intro h
        rw [h] at hnat
        simp at hnat
        exact hnat
    have hfaith : (SheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack T)).hom).map
          (stackFiniteLocallyFree_toEtaleMap δp) = 0 ↔
        stackFiniteLocallyFree_toEtaleMap δp = 0 := by
      constructor
      · intro h
        exact Functor.Faithful.map_injective
          (F := (sheafRestrictEquiv (structureSheafComparison (schemeStack T))).functor)
          (by
            show (SheafOfModules.restrictScalars
                (structureSheafComparison (schemeStack T)).hom).map
                (stackFiniteLocallyFree_toEtaleMap δp) =
              (SheafOfModules.restrictScalars
                (structureSheafComparison (schemeStack T)).hom).map 0
            rw [h, Functor.map_zero])
      · intro h; rw [h, Functor.map_zero]
    have hbijT := stackFiniteLocallyFree_toEtaleMap_bijective
      (⟨schemeStack T, Pseudofunctor.StrongTrans.id _⟩ : StackOver T)
      (schemeStack_isDeligneMumford T)
      (stackFiniteLocallyFree_pullback pT (stackFiniteLocallyFree_unit X))
      (stackFiniteLocallyFree_pullback pT E)
      (stackFiniteLocallyFree_pullback_rank pT _ 1
        (fun x t => stackFiniteLocallyFree_unit_rank X x t))
      (stackFiniteLocallyFree_pullback_rank pT _ 1 hE_rank)
    have hzero3 : stackFiniteLocallyFree_toEtaleMap δp = 0 ↔ δp = 0 := by
      constructor
      · intro h
        exact hbijT.1 (by rw [h, stackFiniteLocallyFree_toEtaleMap_zero])
      · intro h; rw [h, stackFiniteLocallyFree_toEtaleMap_zero]
    exact hzero3.symm.trans (hfaith.symm.trans (hzero2.symm.trans hzero1))
  exact hA.trans hB

end HodgeAtoms.Stack

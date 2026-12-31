module
public import Mathlib.Algebra.Category.Grp.AB
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.nativeZariskiDerivedLift_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.exists_etaleModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.slice_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.qc_of_chart_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.global_twist_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
public noncomputable section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "Qstd" => (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
set_option quotPrecheck false in
local notation "Perfect[" X "]" => (etaleLocallyPerfect (StackInGroupoids.toSchPseudofunctor X)).FullSubcategory


open scoped Bicategory Pseudofunctor.StrongTrans

/-- Perfect realizations on a pointwise étale refinement of an atlas suffice. -/
theorem etalePerfect_of_atlasRefinement
    {S : StackInGroupoids.{0}} (hS : IsDeligneMumford S)
    {W : Scheme.{0}} (p : StackInGroupoids.Hom (schemeStack W) S)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (K : Db[S])
    (hloc : ∀ x : W, ∃ (T : Scheme.{0}) (r : T ⟶ W)
      (g : StackInGroupoids.Hom (schemeStack T) S)
      (N : DerivedCategory T.Modules),
      IsRepresentableWith (HoldsViaSome @Etale) g ∧
      (∃ y : T, r y = x) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack T).toSchPseudofunctor) (G := S.toSchPseudofunctor))
        ((schemeStackMap r).vcomp p) g) ∧
      Nodes.Concepts.schemeDerivedIsPerfect N ∧
      Nonempty ((L(E[g,hS,DM[T]])).obj K ≅ (J[T]).obj N)) :
    ∃ K' : Perfect[S],
      Nonempty (K ≅ (etaleDerivedModuleEquivalence S hS).functor.obj K'.obj.obj) := by
  classical
  let e := etaleDerivedModuleEquivalence S hS
  let P0 := e.inverse.obj K
  choose T r g Knat het hhit hcell hPerf hIso using hloc
  choose y hy using hhit
  choose L hLiso hmodel using fun x =>
    (Nodes.Concepts.schemeDerivedIsPerfect_iff (Knat x)).mp (hPerf x)
  choose U hUmem a b E hEbnd hEfree hEiso using fun x => hmodel x (y x)
  have shrink : ∀ x : W, ∃ V : (T x).Opens, V ≤ U x ∧ y x ∈ V ∧ IsAffineOpen V :=
    fun x => exists_isAffineOpen_subset (U x) (hUmem x)
  choose V hVle hVmem hVaff using shrink
  have hetV : ∀ x : W, IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.schemeStackMap (V x).ι).vcomp (g x)) := by
    intro x
    rw [HodgeAtoms.schemeStackMap_def]
    exact isRepresentableWith_etale_ofPresheafHom_vcomp (V x).ι (g x) (het x)
  let Zx : W → AlgebraicSpaceEtaleObject S.toSchPseudofunctor := fun x =>
    ⟨AlgSpace.ofScheme.obj (V x).toScheme,
      (HodgeAtoms.schemeStackMap (V x).ι).vcomp (g x), hetV x⟩
  have haff : ∀ x, IsAffineEtaleObject (Zx x) := by
    intro x
    exact ⟨(V x).toScheme, hVaff x, ⟨Iso.refl _⟩⟩
  let incl : ∀ x : W, (V x).toScheme ⟶ (U x).toScheme :=
    fun x => (T x).homOfLE (hVle x)
  have hincl : ∀ x : W, incl x ≫ (U x).ι = (V x).ι := by
    intro x
    exact Scheme.homOfLE_ι (T x) (hVle x)
  let EV : ∀ x : W, CochainComplex (V x).toScheme.Modules ℤ := fun x =>
    ((Scheme.Modules.pullback (incl x)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (E x)
  have hEV := fun x : W =>
    pullback_bounded_isFiniteLocallyFree (incl x) (E x) (a x) (b x) (hEbnd x) (hEfree x)
  let KnatV : ∀ x : W, DerivedCategory (V x).toScheme.Modules := fun x =>
    ((Scheme.Modules.pullback (V x).ι).mapDerivedCategory).obj (Knat x)
  have hmodelV : ∀ x, Nonempty (KnatV x ≅ DerivedCategory.Q.obj (EV x)) := by
    intro x
    obtain ⟨hiso⟩ := hEiso x
    have hfac : ((Scheme.Modules.pullback (V x).ι).mapDerivedCategory).obj (Knat x) ≅
        DerivedCategory.Q.obj
          (((Scheme.Modules.pullback (V x).ι).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (L x)) :=
      (Scheme.Modules.pullback (V x).ι).mapDerivedCategory.mapIso (hLiso x).some.symm |>.trans
        ((Scheme.Modules.pullback (V x).ι).mapDerivedCategoryFactors.app (L x))
    have hcomp : (((Scheme.Modules.pullback (V x).ι).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (L x)) ≅
        ((Scheme.Modules.pullback (incl x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((Scheme.Modules.pullback (U x).ι).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj (L x)) := by
      rw [← hincl x]
      exact ((Functor.mapHomologicalComplexCompIso
        (Scheme.Modules.pullbackComp (incl x) (U x).ι)
        (ComplexShape.up ℤ)).app (L x)).symm
    exact ⟨hfac.trans ((DerivedCategory.Q.mapIso hcomp).trans
      (((Scheme.Modules.pullback (incl x)).mapDerivedCategoryFactors.app
        (((Scheme.Modules.pullback (U x).ι).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (L x))).symm.trans
       (((Scheme.Modules.pullback (incl x)).mapDerivedCategory.mapIso hiso).trans
        ((Scheme.Modules.pullback (incl x)).mapDerivedCategoryFactors.app (E x)))))⟩
  have hJmodelData : ∀ x : W, ∃ E' : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack (V x).toScheme).toSchPseudofunctor))) ℤ,
      (∀ n, n < a x ∨ b x < n → Limits.IsZero (E'.X n)) ∧
      (∀ n, a x ≤ n → n ≤ b x → SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing (schemeStack (V x).toScheme).toSchPseudofunctor)) (E'.X n)) ∧
      Nonempty ((J[(V x).toScheme]).obj (DerivedCategory.Q.obj (EV x)) ≅ DerivedCategory.Q.obj E') :=
    fun x => exists_etaleModel (EV x) (a x) (b x) (hEV x).1 (hEV x).2
  choose E' hE'bnd hE'free hJmodel0 using hJmodelData
  have hJmodel : ∀ x, Nonempty
      ((J[(V x).toScheme]).obj (KnatV x) ≅ DerivedCategory.Q.obj (E' x)) :=
    fun x => ⟨(J[(V x).toScheme]).mapIso (hmodelV x).some ≪≫ (hJmodel0 x).some⟩
  have hJ : ∀ x, Nonempty
      ((L(E[(HodgeAtoms.schemeStackMap (V x).ι).vcomp (g x), hS,
        DM[(V x).toScheme]])).obj K ≅ (J[(V x).toScheme]).obj (KnatV x)) :=
    fun x => nativeZariskiDerivedLift_etale_pullback hS (g x) (V x).ι K (Knat x) (hIso x)
  -- Chart slice models: transport E' across the slice equivalence and the
  -- structure-sheaf comparison.
  have hEfinData : ∀ x : W, ∃ (Efin : CochainComplex (SheafOfModules.{1}
        ((structureSheaf S.toSchPseudofunctor).over (Zx x))) ℤ),
      (∀ n, n < a x ∨ b x < n → Limits.IsZero (Efin.X n)) ∧
      (∀ n, a x ≤ n → n ≤ b x →
        SheafOfModules.isFiniteLocallyFree ((structureSheaf S.toSchPseudofunctor).over (Zx x)) (Efin.X n)) ∧
      Nonempty ((Localization.lift
          (((SheafOfModules.overFunctor.{1} (structureSheaf S.toSchPseudofunctor) (Zx x)).mapHomologicalComplex
            (ComplexShape.up ℤ)) ⋙ Qstd)
          (sliceRestriction_inverts_quasiIso S.toSchPseudofunctor (Zx x)) Qstd).obj P0 ≅
        (Qstd).obj Efin) := by
    intro x
    obtain ⟨hJx⟩ := hJ x
    obtain ⟨hJmx⟩ := hJmodel x
    exact slice_model hS (hVaff x) ((HodgeAtoms.schemeStackMap (V x).ι).vcomp (g x)) (hetV x) K
      (a x) (b x) (E' x) (hE'bnd x) (hE'free x) ⟨hJx.trans hJmx⟩
  choose Efin hEfinBnd hEfinFree hslice using hEfinData


  let A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj W, p, hp⟩
  let B : W → AlgebraicSpaceEtaleObject S.toSchPseudofunctor := fun x =>
    ⟨AlgSpace.ofScheme.obj (T x), g x, het x⟩
  let m : ∀ x, B x ⟶ A := fun x =>
    { φ := AlgSpace.ofScheme.map (r x)
      iso := by
        have c := (hcell x).some.symm
        rw [schemeStackMap_def] at c
        exact c }
  let j : ∀ x, Zx x ⟶ B x := fun x =>
    { φ := AlgSpace.ofScheme.map (V x).ι
      iso := by
        dsimp only [Zx, B]
        rw [schemeStackMap_def]
        exact Iso.refl _ }
  let J₀ := etaleTopology S.toSchPseudofunctor
  have hA : Sieve.ofObjects Zx A ∈ J₀ A := by
    apply etaleTopology_sieve_mem_of_pointSurj
    · exact fun _ f _ => etaleSiteHom_isEtale S hS f
    · intro z
      obtain ⟨x, hx⟩ := exists_schemePoint_eq W z
      let w : (V x).toScheme := ⟨y x, hVmem x⟩
      refine ⟨Zx x, j x ≫ m x, ⟨x, ⟨𝟙 _⟩⟩, schemePoint _ w, ?_⟩
      change Points.map (yoneda.map (V x).ι ≫ yoneda.map (r x)) (schemePoint _ w) = z
      rw [← yoneda.map_comp, schemePoint_map]
      exact (congrArg (schemePoint W) (hy x)).trans hx
  have hcover : J₀.CoversTop Zx := by
    intro Q
    refine J₀.transitive (coversTop_of_etale_surjective_schemeChart hS W p hp hsurj Q) _ ?_
    rintro Y f ⟨_, ⟨k⟩⟩
    exact J₀.pullback_stable k hA

  have hcoverTransport : ∀ {I : Type 2} (e : I ≃ W),
      (etaleTopology S.toSchPseudofunctor).CoversTop (fun i => Zx (e i)) := by
    intro I e Q
    rw [show Sieve.ofObjects (fun i => Zx (e i)) Q = Sieve.ofObjects Zx Q from ?_]
    · exact hcover Q
    · ext ⟨W, f⟩
      simp only [Sieve.mem_ofObjects_iff]
      constructor
      · rintro ⟨i, ⟨g⟩⟩
        exact ⟨e i, ⟨g⟩⟩
      · rintro ⟨x, ⟨g⟩⟩
        exact ⟨e.symm x, ⟨by rw [e.apply_symm_apply]; exact g⟩⟩

  -- QC:
  have hqcP0 : qcDerivedSubcategory S.toSchPseudofunctor P0 :=
    qc_of_chart_models hS Zx haff hcover K a b Efin hEfinBnd hEfinFree hslice

  -- ASSEMBLY
  refine ⟨⟨⟨P0, hqcP0⟩, ?_⟩, ⟨(e.counitIso.app K).symm⟩⟩
  change ∃ (I : Type 2) (U : I → AlgebraicSpaceEtaleObject S.toSchPseudofunctor),
    (etaleTopology S.toSchPseudofunctor).CoversTop U ∧
    ∀ i, IsAffineEtaleObject (U i) ∧
      ∃ (a b : ℤ) (E : CochainComplex (SheafOfModules.{1} ((structureSheaf S.toSchPseudofunctor).over (U i))) ℤ),
        (∀ n : ℤ, (n < a ∨ b < n) → Limits.IsZero (E.X n)) ∧
        (∀ n : ℤ, a ≤ n → n ≤ b →
          SheafOfModules.isFiniteLocallyFree ((structureSheaf S.toSchPseudofunctor).over (U i)) (E.X n)) ∧
        Nonempty ((Localization.lift
            (((SheafOfModules.overFunctor.{1} (structureSheaf S.toSchPseudofunctor) (U i)).mapHomologicalComplex
              (ComplexShape.up ℤ)) ⋙ Qstd)
            (sliceRestriction_inverts_quasiIso S.toSchPseudofunctor (U i)) Qstd).obj P0 ≅
          (Qstd).obj E)
  refine ⟨ULift.{2} W, fun x => Zx x.down,
    hcoverTransport Equiv.ulift, fun x => ?_⟩
  exact ⟨haff x.down, a x.down, b x.down, Efin x.down,
    hEfinBnd x.down, fun n ha hb => hEfinFree x.down n ha hb, hslice x.down⟩


end HodgeAtoms

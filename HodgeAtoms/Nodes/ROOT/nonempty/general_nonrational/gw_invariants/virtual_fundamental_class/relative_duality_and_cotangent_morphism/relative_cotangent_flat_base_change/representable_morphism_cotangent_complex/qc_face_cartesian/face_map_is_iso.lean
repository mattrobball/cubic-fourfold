module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_mate_iso_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.presentation_local_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.inverse_image_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_section_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_ring_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_module_face_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice

import TauCeti.LinearAlgebra.Finsupp.LinearCombination

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation:max "Top" D:arg =>
  (SimplicialSpaceEtaleSite.topology D : GrothendieckTopology (SimplicialSpaceEtaleSite D))
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)

/-- Membership in a span descends along an additive equivalence which is semilinear over an
isomorphism of rings. -/
private theorem mem_span_of_semilinear {A B X Y I : Type*} [Semiring A] [Semiring B]
    [AddCommMonoid X] [Module A X] [AddCommMonoid Y] [Module B Y] (σ : A ≃+* B)
    (e : X ≃+ Y) (he : ∀ r x, e (r • x) = σ r • e x) (v : I → X) (x : X)
    (hx : e x ∈ Submodule.span B (Set.range fun i => e (v i))) :
    x ∈ Submodule.span A (Set.range v) := by
  let f : X →ₛₗ[σ.toRingHom] Y := ⟨⟨e, map_add e⟩, he⟩
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  have h : e x ∈ (Submodule.span A (Set.range v)).map f := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact hx
  obtain ⟨y, hy, hxy⟩ := h
  exact e.injective hxy ▸ hy

/-- A semilinear map sends a vanishing combination to a vanishing combination. -/
private theorem semilinear_map_eq_zero {A B X Y I : Type*} [Semiring A] [Semiring B]
    [AddCommMonoid X] [Module A X] [AddCommMonoid Y] [Module B Y] (σ : A →+* B)
    (e : X →+ Y) (he : ∀ r x, e (r • x) = σ r • e x) (v : I → X) (c : I →₀ A)
    (h : Finsupp.linearCombination A v c = 0) :
    Finsupp.linearCombination B (fun i => e (v i)) (Finsupp.mapRange σ (map_zero σ) c) = 0 := by
  have h1 := Finsupp.apply_linearCombinationₛₗ (⟨⟨e, map_add e⟩, he⟩ : X →ₛₗ[σ] Y) v c
  rw [h, map_zero] at h1
  exact h1.symm

/-- A combination vanishes when an injective semilinear map sends it to a vanishing one. -/
private theorem semilinear_eq_zero_of_injective {A B X Y I : Type*} [Semiring A] [Semiring B]
    [AddCommMonoid X] [Module A X] [AddCommMonoid Y] [Module B Y] (σ : A →+* B)
    (e : X →+ Y) (inj : Function.Injective e) (he : ∀ r x, e (r • x) = σ r • e x)
    (v : I → X) (c : I →₀ A)
    (h : Finsupp.linearCombination B (fun i => e (v i))
      (Finsupp.mapRange σ (map_zero σ) c) = 0) :
    Finsupp.linearCombination A v c = 0 := by
  apply inj
  rw [map_zero]
  exact (Finsupp.apply_linearCombinationₛₗ (⟨⟨e, map_add e⟩, he⟩ : X →ₛₗ[σ] Y) v c).trans h

/-- A linear relation among coefficients which holds on generators holds on their span. -/
private theorem linearCombination_mapRange_eq_zero_of_mem_span {A B Y I : Type*} [Semiring A]
    [Semiring B] [AddCommMonoid Y] [Module B Y] (τ : A →+* B) (v : I → Y) (G : Set (I →₀ A))
    (hG : ∀ d ∈ G, Finsupp.linearCombination B v (Finsupp.mapRange τ (map_zero τ) d) = 0)
    (d : I →₀ A) (hd : d ∈ Submodule.span A G) :
    Finsupp.linearCombination B v (Finsupp.mapRange τ (map_zero τ) d) = 0 := by
  induction hd using Submodule.span_induction with
  | mem d hd => exact hG d hd
  | zero => rw [Finsupp.mapRange_zero, map_zero]
  | add x y _ _ hx hy =>
    rw [Finsupp.mapRange_add (map_add τ), map_add, hx, hy, add_zero]
  | smul r x _ hx =>
    have e : Finsupp.mapRange τ (map_zero τ) (r • x) =
        τ r • Finsupp.mapRange τ (map_zero τ) x := by
      ext i
      exact map_mul τ r (x i)
    rw [e, map_smul, hx, smul_zero]

section PointValues

universe w

variable {C E : Type w} [SmallCategory C] [SmallCategory E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology E}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- A relation among sections over an object gives a relation among their point values. -/
private theorem modulePullbackPointValue_relation (φ : RingedToposMorphism R S)
    (N : SheafOfModules.{w} (ringCatSheaf R)) {V0 W' : C} (v0 : V0 ⟶ W') {U : E}
    (pa : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V0))).obj.obj (op U))
    (p3 : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj W'))).obj.obj (op U))
    (hpa : (φ.geometric.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v0))).hom.app
      (op U) pa = p3)
    (ρ : (ringCatSheaf R).obj.obj (op V0) →+* (ringCatSheaf S).obj.obj (op U))
    (hρ : ∀ b, ρ b = (show (ringCatSheaf S).obj.obj (op U) from
      cotangentPulledBackRingSections φ.geometric φ.structureMap pa b))
    {I : Type w} (s' : I → N.val.obj (op W')) (d : I →₀ (ringCatSheaf R).obj.obj (op V0))
    (hrel : Finsupp.linearCombination ((ringCatSheaf R).obj.obj (op V0))
      (fun i => show N.val.obj (op V0) from N.val.map v0.op (s' i)) d = 0) :
    Finsupp.linearCombination ((ringCatSheaf S).obj.obj (op U))
      (fun i => modulePullbackPointValue φ N p3 (s' i))
      (Finsupp.mapRange ρ (map_zero ρ) d) = 0 := by
  let Ev : N.val.obj (op V0) →+ ((modulePullback R S φ).obj N).val.obj (op U) :=
    AddMonoidHom.mk' (modulePullbackPointValue φ N pa) (modulePullbackPointValue_linear φ N pa).1
  have h5 := semilinear_map_eq_zero ρ Ev
    (fun b x => by rw [hρ]; exact (modulePullbackPointValue_linear φ N pa).2 b x) _ d hrel
  have e5 : (fun i => Ev (show N.val.obj (op V0) from N.val.map v0.op (s' i))) =
      fun i => modulePullbackPointValue φ N p3 (s' i) := by
    funext i
    exact (modulePullbackPointValue_map φ N v0 pa (s' i)).trans
      (congrArg (fun t => modulePullbackPointValue φ N t (s' i)) hpa)
  rw [e5] at h5
  exact h5

end PointValues

/-- The identification of the degree-`n` structure sheaf with the total structure sheaf on a
degree-`n` chart. -/
private noncomputable def degreeRingEquiv (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ) (W : Chart (D.obj n)) :
    (ringCatSheaf (Ring (D.obj n))).obj.obj (op W) ≃+*
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)).obj.obj
        (op ((Incl D n).obj W)) :=
  ((simplicialDegreeStructureSheafIso (X := D) n).app (op W)).commRingCatIsoToRingEquiv

set_option backward.isDefEq.respectTransparency false in
/-- Sections of the degree restriction of a total module are its sections on degree charts. -/
private noncomputable def degreeSections (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (W : Chart (D.obj n)) :
    ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.obj (op W) ≃+
      M.val.obj (op ((Incl D n).obj W)) :=
  let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
  { toFun := fun x => en.hom.val.app (op W) x
    invFun := fun y => en.inv.val.app (op W) y
    left_inv := fun x => congrArg (fun m => m.val.app (op W) x) en.hom_inv_id
    right_inv := fun y => congrArg (fun m => m.val.app (op W) y) en.inv_hom_id
    map_add' := fun x y => map_add (en.hom.val.app (op W)).hom x y }

set_option backward.isDefEq.respectTransparency false in
/-- The identification of sections of a degree restriction commutes with restriction. -/
private theorem degreeSections_map (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    {W W' : Chart (D.obj n)} (h : W' ⟶ W)
    (x : ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.obj (op W)) :
    degreeSections D n M W'
        (((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.map h.op x) =
      M.val.map ((Incl D n).map h).op (degreeSections D n M W x) :=
  PresheafOfModules.naturality_apply
    ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M).hom.val h.op x

set_option backward.isDefEq.respectTransparency false in
/-- The identification of sections of a degree restriction is semilinear. -/
private theorem degreeSections_smul (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (n : SemiSimplexCategoryᵒᵖ)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (W : Chart (D.obj n)) (r : (ringCatSheaf (Ring (D.obj n))).obj.obj (op W))
    (x : ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.obj (op W)) :
    degreeSections D n M W (r • x) = degreeRingEquiv D n W r • degreeSections D n M W x :=
  map_smul (((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M).hom.val.app
    (op W)).hom r x

/-- A covering sieve of the total site pulls back to a covering sieve of a degree. -/
private theorem degree_pull (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (m : SemiSimplexCategoryᵒᵖ) (V : Chart (D.obj m)) (T : Sieve ((Incl D m).obj V))
    (hT : T ∈ Top D ((Incl D m).obj V)) :
    T.functorPullback (Incl D m) ∈ etaleTopology (Level (D.obj m)) V := by
  have := degreeInclusion_isCocontinuous D m
  exact (Incl D m).cover_lift (etaleTopology (Level (D.obj m)))
    (SimplicialSpaceEtaleSite.topology D) hT

/-- The arrows coming from a degree generate covering sieves of its objects. -/
private theorem degree_arrows_covering (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (m : SemiSimplexCategoryᵒᵖ) (W : Chart (D.obj m)) (S : Sieve ((Incl D m).obj W))
    (hS : S ∈ Top D ((Incl D m).obj W)) :
    Sieve.generate (fun V (w : V ⟶ (Incl D m).obj W) => S w ∧
      ∃ (V0 : Chart (D.obj m)) (h : V = (Incl D m).obj V0) (v0 : V0 ⟶ W),
        w = eqToHom h ≫ (Incl D m).map v0) ∈ Top D ((Incl D m).obj W) := by
  have hcont : (Incl D m).IsContinuous (etaleTopology (Level (D.obj m)))
      (SimplicialSpaceEtaleSite.topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D m H)⟩
  refine (SimplicialSpaceEtaleSite.topology D).superset_covering ?_
    ((CoverPreserving.of_isContinuous (Incl D m) (etaleTopology (Level (D.obj m)))
      (SimplicialSpaceEtaleSite.topology D)).cover_preserve (degree_pull D m W S hS))
  rintro V w ⟨Z, g0, t, hg0, rfl⟩
  exact ⟨(Incl D m).obj Z, t, (Incl D m).map g0,
    ⟨hg0, Z, rfl, g0, (Category.id_comp _).symm⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Local generation of the total module gives local generation of a degree restriction. -/
private theorem degree_local_span (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (m : SemiSimplexCategoryᵒᵖ)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (V : Chart (D.obj m)) {I : Type (u + 1)} (t0 : I → M.val.obj (op ((Incl D m).obj V)))
    (t : I → ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M).val.obj (op V))
    (ht : ∀ i, degreeSections D m M V (t i) = t0 i)
    (x : ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M).val.obj (op V))
    (gen : ∀ y : M.val.obj (op ((Incl D m).obj V)), ∃ S ∈ Top D ((Incl D m).obj V),
      ∀ ⦃Z : SimplicialSpaceEtaleSite D⦄ (h : Z ⟶ (Incl D m).obj V), S h →
        (M.val.map h.op y : M.val.obj (op Z)) ∈ Submodule.span
          ((ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)).obj.obj (op Z))
          (Set.range fun i => (M.val.map h.op (t0 i) : M.val.obj (op Z)))) :
    ∃ S ∈ etaleTopology (Level (D.obj m)) V, ∀ ⦃V' : Chart (D.obj m)⦄ (h : V' ⟶ V), S h →
      (show ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M).val.obj (op V') from
        ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M).val.map h.op x) ∈
        Submodule.span ((ringCatSheaf (Ring (D.obj m))).obj.obj (op V'))
          (Set.range fun i => show
            ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M).val.obj (op V') from
            ((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M).val.map h.op (t i)) := by
  obtain ⟨S, hS, h⟩ := gen (degreeSections D m M V x)
  refine ⟨S.functorPullback (Incl D m), degree_pull D m V S hS, fun V' h' hh => ?_⟩
  have h1 := h ((Incl D m).map h') hh
  refine mem_span_of_semilinear (degreeRingEquiv D m V') (degreeSections D m M V')
    (degreeSections_smul D m M V') _ _ ?_
  have e1 : (fun i => degreeSections D m M V'
      (((SimplicialSpaceEtaleSite.degreeModuleRestriction D m).obj M).val.map h'.op (t i))) =
      fun i => M.val.map ((Incl D m).map h').op (t0 i) := by
    funext i
    rw [degreeSections_map, ht]
  rw [e1, degreeSections_map]
  exact h1

/-- An arrow which composes to an arrow over `φ` through degree-`n` and degree-`k` arrows
lies over `φ`. -/
private theorem faceArrow_right (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {W' V0 : Chart (D.obj n)} (v0 : V0 ⟶ W') {U' U₃ : Chart (D.obj k)} (j : U₃ ⟶ U')
    (f0 : (Incl D k).obj U' ⟶ (Incl D n).obj W') (hf0 : f0.hom.right = φ)
    (a1 : (Incl D k).obj U₃ ⟶ (Incl D n).obj V0)
    (hav : a1 ≫ (Incl D n).map v0 = (Incl D k).map j ≫ f0) : a1.hom.right = φ := by
  have h2 := congrArg (fun t => t.hom.right) hav
  change a1.hom.right ≫ ((Incl D n).map v0).hom.right =
    ((Incl D k).map j).hom.right ≫ f0.hom.right at h2
  have e1 : ((Incl D n).map v0).hom.right = 𝟙 n :=
    eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree (Y := D) n v0)
  have e2 : ((Incl D k).map j).hom.right = 𝟙 k :=
    eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_degree (Y := D) k j)
  refine Eq.trans ?_ (h2.trans (Eq.trans ?_ hf0))
  · exact ((congrArg (a1.hom.right ≫ ·) e1).trans (Category.comp_id _)).symm
  · exact (congrArg (· ≫ f0.hom.right) e2).trans (Category.id_comp _)

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the map from section pairs in the chart, on sections. -/
private theorem sectionPairsToEtaleInverseImage_natural_apply {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (v : V ⟶ V')
    {U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (z : ((sectionPairFunctor g hX hY).obj V).obj.obj (op U)) :
    ((inducedEtaleRingedToposMorphism g hX hY).geometric.L.map
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
        (yoneda.map v))).hom.app (op U)
      ((sectionPairsToEtaleInverseImage hX hY g V).hom.app (op U) z) =
    (sectionPairsToEtaleInverseImage hX hY g V').hom.app (op U)
      (((sectionPairFunctor g hX hY).map v).hom.app (op U) z) :=
  (congrArg (fun m => m.hom.app (op U) z)
    (sectionPairsToEtaleInverseImage_natural g hX hY v)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The map from section pairs commutes with restriction. -/
private theorem sectionPairsToEtaleInverseImage_restrict {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {U U' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (j : U' ⟶ U)
    (z : ((sectionPairFunctor g hX hY).obj V).obj.obj (op U)) :
    (sectionPairsToEtaleInverseImage hX hY g V).hom.app (op U')
      (((sectionPairFunctor g hX hY).obj V).obj.map j.op z) =
    ((inducedEtaleRingedToposMorphism g hX hY).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj V))).obj.map j.op
      ((sectionPairsToEtaleInverseImage hX hY g V).hom.app (op U) z) :=
  NatTrans.naturality_apply (sectionPairsToEtaleInverseImage hX hY g V).hom j.op z

set_option backward.isDefEq.respectTransparency false in
/-- The point of the inverse image given by a face arrow is compatible with restriction. -/
private theorem faceArrow_point (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {W' V0 : Chart (D.obj n)} (v0 : V0 ⟶ W') {U' U₃ : Chart (D.obj k)} (j : U₃ ⟶ U')
    (f0 : (Incl D k).obj U' ⟶ (Incl D n).obj W')
    (q0 : ((sectionPairFunctor (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k))).obj W').obj.obj (op U'))
    (hq0 : f0.hom.left = q0.1)
    (a1 : (Incl D k).obj U₃ ⟶ (Incl D n).obj V0)
    (hav : a1 ≫ (Incl D n).map v0 = (Incl D k).map j ≫ f0)
    (qa : ((sectionPairFunctor (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k))).obj V0).obj.obj (op U₃))
    (hqa : a1.hom.left = qa.1) :
    let p0 := (sectionPairsToEtaleInverseImage
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) V0).hom.app (op U₃) qa
    let p1 := (sectionPairsToEtaleInverseImage
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W').hom.app (op U') q0
    ((EtMap (D.obj k) (D.obj n) (D.map φ)).geometric.L.map
      ((presheafToSheaf (etaleTopology (Level (D.obj n))) (Type (u + 1))).map
        (yoneda.map v0))).hom.app (op U₃) p0 =
    ((EtMap (D.obj k) (D.obj n) (D.map φ)).geometric.L.obj
      ((presheafToSheaf (etaleTopology (Level (D.obj n))) (Type (u + 1))).obj
        (yoneda.obj W'))).obj.map j.op p1 := by
  intro p0 p1
  have hpair : ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).map v0).hom.app (op U₃) qa =
      ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj W').obj.map j.op q0 := by
    refine spSectionPair_ext (A := D.obj k) (B := D.obj n) (SpaceMap (D.map φ)) W' U₃ ?_
    refine (sectionPairFunctor_map_fst (X := ofAlgSpace (D.obj n))
      (X' := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) v0 U₃ qa).trans ?_
    refine Eq.trans ?_ (sectionPairPresheaf_map_fst (X := ofAlgSpace (D.obj n))
      (X' := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) W' j q0).symm
    have h3 := congrArg (fun t => t.hom.left) hav
    change a1.hom.left ≫ ((Incl D n).map v0).hom.left =
      ((Incl D k).map j).hom.left ≫ f0.hom.left at h3
    have ev : ((Incl D n).map v0).hom.left = v0.φ := by
      apply InducedCategory.hom_ext
      exact eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf (Y := D) n v0)
    have ej : ((Incl D k).map j).hom.left = j.φ := by
      apply InducedCategory.hom_ext
      exact eq_of_heq (SimplicialSpaceEtaleSite.degreeInclusion_map_presheaf (Y := D) k j)
    rw [hqa, ev, ej, hq0] at h3
    exact h3
  refine (sectionPairsToEtaleInverseImage_natural_apply (X := ofAlgSpace (D.obj n))
    (Y := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k)) v0 qa).trans ?_
  refine (congrArg ((sectionPairsToEtaleInverseImage
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W').hom.app (op U₃))
    hpair).trans ?_
  exact sectionPairsToEtaleInverseImage_restrict (X := ofAlgSpace (D.obj n))
    (Y := ofAlgSpace (D.obj k)) (SpaceMap (D.map φ))
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k)) W' j q0

set_option backward.isDefEq.respectTransparency false in
/-- A relation of the total module pulled back along a face arrow holds among the point
values of the degree-`n` restriction. -/
private theorem faceArrow_relation (D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    {W' V0 : Chart (D.obj n)} (v0 : V0 ⟶ W') {U' U₃ : Chart (D.obj k)} (j : U₃ ⟶ U')
    (f0 : (Incl D k).obj U' ⟶ (Incl D n).obj W') (hf0 : f0.hom.right = φ)
    (q0 : ((sectionPairFunctor (SpaceMap (D.map φ))
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k))).obj W').obj.obj (op U'))
    (hq0 : f0.hom.left = q0.1)
    (a1 : (Incl D k).obj U₃ ⟶ (Incl D n).obj V0)
    (hav : a1 ≫ (Incl D n).map v0 = (Incl D k).map j ≫ f0)
    {I : Type (u + 1)} (s : I → M.val.obj (op ((Incl D n).obj W')))
    (d : I →₀ (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)).obj.obj
      (op ((Incl D n).obj V0)))
    (hrel : Finsupp.linearCombination
      ((ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)).obj.obj
        (op ((Incl D n).obj V0)))
      (fun i => (M.val.map ((Incl D n).map v0).op (s i) : M.val.obj (op ((Incl D n).obj V0))))
      d = 0) :
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
    let p1 := (sectionPairsToEtaleInverseImage
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W').hom.app (op U') q0
    let p3 := (g.geometric.L.obj
      ((presheafToSheaf (etaleTopology (Level (D.obj n))) (Type (u + 1))).obj
        (yoneda.obj W'))).obj.map j.op p1
    Finsupp.linearCombination ((ringCatSheaf (Ring (D.obj k))).obj.obj (op U₃))
      (fun i => modulePullbackPointValue g Mn p3 ((degreeSections D n M W').symm (s i)))
      (Finsupp.mapRange (degreeRingEquiv D k U₃).symm.toRingHom (map_zero _)
        (Finsupp.mapRange
          ((ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)).obj.map a1.op).hom
          (map_zero _) d)) = 0 := by
  intro g Mn p1 p3
  have ha := faceArrow_right D φ v0 j f0 hf0 a1 hav
  obtain ⟨qa, hqa⟩ := faceArrow_sectionPair (D := D) φ V0 U₃ a1 ha
  have hpa := faceArrow_point D φ v0 j f0 q0 hq0 a1 hav qa hqa
  have hrel0 : Finsupp.linearCombination
      ((ringCatSheaf (Ring (D.obj n))).obj.obj (op V0))
      (fun i => show ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.obj
          (op V0) from
        ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.map v0.op
          ((degreeSections D n M W').symm (s i)))
      (Finsupp.mapRange (degreeRingEquiv D n V0).symm.toRingHom (map_zero _) d) = 0 := by
    refine semilinear_eq_zero_of_injective (degreeRingEquiv D n V0).toRingHom
      (degreeSections D n M V0).toAddMonoidHom (degreeSections D n M V0).injective
      (degreeSections_smul D n M V0) _ _ ?_
    have e3 : (fun i => (degreeSections D n M V0).toAddMonoidHom
        (show ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.obj (op V0) from
          ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.map v0.op
            ((degreeSections D n M W').symm (s i)))) =
        fun i => M.val.map ((Incl D n).map v0).op (s i) := by
      funext i
      change degreeSections D n M V0
        (((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M).val.map v0.op
          ((degreeSections D n M W').symm (s i))) = _
      rw [degreeSections_map]
      exact congrArg _ ((degreeSections D n M W').apply_symm_apply _)
    have e4 : Finsupp.mapRange (degreeRingEquiv D n V0).toRingHom (map_zero _)
        (Finsupp.mapRange (degreeRingEquiv D n V0).symm.toRingHom (map_zero _) d) = d := by
      ext i
      exact (degreeRingEquiv D n V0).apply_symm_apply (d i)
    rw [e3, e4]
    exact hrel
  let pa := (sectionPairsToEtaleInverseImage
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) V0).hom.app (op U₃) qa
  let ρ : (ringCatSheaf (Ring (D.obj n))).obj.obj (op V0) →+*
      (ringCatSheaf (Ring (D.obj k))).obj.obj (op U₃) :=
    cotangentPulledBackRingSections g.geometric g.structureMap pa
  have h := modulePullbackPointValue_relation g Mn v0 pa p3 hpa ρ (fun _ => rfl)
    (fun i => (degreeSections D n M W').symm (s i)) _ hrel0
  refine Eq.trans (congrArg (Finsupp.linearCombination _ _) ?_) h
  ext i
  exact (faceCartesianRingCompat (D := D) φ V0 U₃ a1 ha qa hqa (d i)).symm

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from the pullback of the degree-`n` restriction of a quasi-coherent total module
to its degree-`k` restriction, whose values at section pairs are restriction along the face
arrows, is an isomorphism. -/
@[blueprint "qc_face_map_is_iso"]
theorem qc_faceMap_isIso {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
    (hM : M.IsQuasicoherent) :
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    let G := modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g
    let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
    let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
    ∀ α : G.obj Mn ⟶ Mk,
    (
      let t := modulePullbackMateOnTypes g Mn Mk α
      let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
      let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
      ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
        (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
        (q : ((sectionPairFunctor (SpaceMap (D.map φ))
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
        (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : M.val.obj (op ((Incl D n).obj W)),
        let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
          sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
        ek.hom.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
          (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x) →
    IsIso α := by
  intro g G Mn Mk α hα
  classical
  have : HasBinaryProducts (Chart (D.obj n)) :=
    etaleSite_hasBinaryProducts (ofAlgSpace (D.obj n)) (algebraicSpace_isDeligneMumford _)
  have hIso : ∀ V : Chart (D.obj n), IsIso (sectionPairsToEtaleInverseImage
      (algebraicSpace_isDeligneMumford (D.obj n))
      (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) V) := fun V =>
    relativeCechSquareAugmentation_sectionPairs_isIso _ _ _ V
  let sp := fun V : Chart (D.obj n) => sectionPairsToEtaleInverseImage
    (algebraicSpace_isDeligneMumford (D.obj n))
    (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) V
  obtain ⟨ar, ar_spec, -, -⟩ := simplicialFaceArrows (D := D) φ
  obtain ⟨Qd⟩ := hM.nonempty_quasicoherentData
  refine modulePullback_isIso_of_local_presentations g Mn Mk α (fun U W p => ?_)
  obtain ⟨T, hT, hlift⟩ := inverseImage_point_locally_lifts g.geometric
    ((Sieve.ofObjects Qd.X ((Incl D n).obj W)).functorPullback (Incl D n))
    (degree_pull D n W _ (Qd.coversTop _)) p
  refine ⟨T, hT, fun U' f hf => ?_⟩
  obtain ⟨W', v, hv, p', hp'⟩ := hlift f hf
  obtain ⟨a, ⟨z⟩⟩ := hv
  refine ⟨W', v, p', hp', ?_⟩
  obtain ⟨I, s, gen, rel⟩ := presentation_local_generators_relations M (Qd.X a)
    (Qd.presentation a) ((Incl D n).obj W') z
  obtain ⟨q0, hq0⟩ : ∃ q0, (sp W').hom.app (op U') q0 = p' := by
    have := hIso W'
    refine ⟨(inv (sp W')).hom.app (op U') p', ?_⟩
    exact congrArg (fun m => m.hom.app (op U') p') (IsIso.inv_hom_id (sp W'))
  subst hq0
  let f0 := ar W' U' q0
  let s' : I → Mn.val.obj (op W') := fun i => (degreeSections D n M W').symm (s i)
  have hval : ∀ i, degreeSections D k M U'
      (evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
          sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})).obj Mk)
        g.geometric ((sp W').hom.app (op U') q0)
        ((modulePullbackMateOnTypes g Mn Mk α).hom.app (op W') (s' i))) =
      M.val.map f0.op (s i) := by
    intro i
    have h := hα W' U' f0 (ar_spec _ _ _).1 q0 (ar_spec _ _ _).2 (s i)
    exact h
  refine ⟨I, s', ?_, ?_, ?_⟩
  · intro m
    refine degree_local_span D n M W' s s'
      (fun i => (degreeSections D n M W').apply_symm_apply _) m (fun y => ?_)
    obtain ⟨S, hS, h⟩ := gen (𝟙 _) y
    refine ⟨S, hS, fun Z h' hh => ?_⟩
    have e1 : (fun i => (M.val.map h'.op (s i) : M.val.obj (op Z))) =
        fun i => (M.val.map (h' ≫ 𝟙 _).op (s i) : M.val.obj (op Z)) := by
      funext i
      have hid : M.val.map (𝟙 (op ((Incl D n).obj W'))) (s i) = s i :=
        ConcreteCategory.congr_hom (M.val.presheaf.map_id _) (s i)
      refine Eq.trans ?_ (PresheafOfModules.map_comp_apply M.val (𝟙 _).op h'.op (s i)).symm
      exact congrArg (fun t => M.val.map h'.op t) hid.symm
    rw [e1]
    exact h h' hh
  · intro m
    refine degree_local_span D k M U' (fun i => M.val.map f0.op (s i)) _ hval m (fun y => ?_)
    obtain ⟨S, hS, h⟩ := gen f0 y
    refine ⟨S, hS, fun Z h' hh => ?_⟩
    have e1 : (fun i => (M.val.map h'.op (M.val.map f0.op (s i)) : M.val.obj (op Z))) =
        fun i => (M.val.map (h' ≫ f0).op (s i) : M.val.obj (op Z)) := by
      funext i
      exact (PresheafOfModules.map_comp_apply M.val f0.op h'.op (s i)).symm
    rw [e1]
    exact h h' hh
  · intro U'' k0 c hc
    have hc' : Finsupp.linearCombination
        ((ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)).obj.obj
          (op ((Incl D k).obj U'')))
        (fun i => M.val.map ((Incl D k).map k0 ≫ f0).op (s i))
        (Finsupp.mapRange (degreeRingEquiv D k U'').toRingHom (map_zero _) c) = 0 := by
      have h2 := semilinear_map_eq_zero (degreeRingEquiv D k U'').toRingHom
        (degreeSections D k M U'').toAddMonoidHom (degreeSections_smul D k M U'') _ c hc
      refine Eq.trans (congrArg (fun t => Finsupp.linearCombination _ t _) ?_) h2
      funext i
      change _ = degreeSections D k M U'' (Mk.val.map k0.op _)
      rw [degreeSections_map, hval]
      exact PresheafOfModules.map_comp_apply M.val f0.op ((Incl D k).map k0).op (s i)
    obtain ⟨S, hS, h⟩ := rel
      (fun V w => ∃ (V0 : Chart (D.obj n)) (h : V = (Incl D n).obj V0) (v0 : V0 ⟶ W'),
        w = eqToHom h ≫ (Incl D n).map v0)
      (degree_arrows_covering D n W') ((Incl D k).map k0 ≫ f0) _ hc'
    refine ⟨S.functorPullback (Incl D k), degree_pull D k U'' S hS, fun U₃ w hw => ?_⟩
    have h1 := h ((Incl D k).map w) hw
    let p3 := (g.geometric.L.obj ((presheafToSheaf (etaleTopology (Level (D.obj n)))
      (Type (u + 1))).obj (yoneda.obj W'))).obj.map (w ≫ k0).op ((sp W').hom.app (op U') q0)
    have e2 : (fun i => show (G.obj Mn).val.obj (op U₃) from (G.obj Mn).val.map (w ≫ k0).op
        (modulePullbackPointValue g Mn ((sp W').hom.app (op U') q0) (s' i))) =
        fun i => modulePullbackPointValue g Mn p3 (s' i) := by
      funext i
      exact (modulePullbackPointValue_restrict g Mn (w ≫ k0) _ (s' i)).symm
    have hΛ := linearCombination_mapRange_eq_zero_of_mem_span
      (degreeRingEquiv D k U₃).symm.toRingHom
      (fun i => modulePullbackPointValue g Mn p3 (s' i)) _ (fun d' hd' => by
        obtain ⟨V, v1, a1, d, ⟨V0, rfl, v0, rfl⟩, hav, hrel, rfl⟩ := hd'
        rw [eqToHom_refl, Category.id_comp] at hav hrel
        refine faceArrow_relation D φ M v0 (w ≫ k0) f0 (ar_spec _ _ _).1 q0
          (ar_spec _ _ _).2 a1 ?_ s d hrel
        rw [hav, Functor.map_comp, Category.assoc]) _ h1
    have e7 : Finsupp.mapRange ((ringCatSheaf (Ring (D.obj k))).obj.map w.op).hom (map_zero _) c =
        Finsupp.mapRange (degreeRingEquiv D k U₃).symm.toRingHom (map_zero _) (Finsupp.mapRange
          ((ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)).obj.map
            ((Incl D k).map w).op).hom (map_zero _)
          (Finsupp.mapRange (degreeRingEquiv D k U'').toRingHom (map_zero _) c)) := by
      ext i
      have h6 := NatTrans.naturality_apply (simplicialDegreeStructureSheafIso (X := D) k).inv w.op
        (degreeRingEquiv D k U'' (c i))
      refine Eq.trans ?_ h6.symm
      exact congrArg _ ((degreeRingEquiv D k U'').symm_apply_apply (c i)).symm
    rw [e2, e7]
    exact hΛ

end HodgeAtoms.Stack

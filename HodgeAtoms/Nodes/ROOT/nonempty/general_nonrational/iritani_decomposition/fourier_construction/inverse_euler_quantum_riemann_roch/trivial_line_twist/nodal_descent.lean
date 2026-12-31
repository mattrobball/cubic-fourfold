module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.nodal_functions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Spaces.StructureSharpChartwiseIso

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Refine an étale object at a point to a nodal scheme chart on which functions descend. -/
theorem exists_nodal_bijective_chart {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S) (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (hc : hasAffineNodalSchemeCharts f) (W : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (x : Points W.V.obj) :
    ∃ (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor) (g : V ⟶ W),
      IsEtaleSpaceHom (EtaleSiteHom.φ g) ∧
      Function.Bijective ((structureSheafRingMap f hS hX).hom.app (op V)) ∧
      ∃ y : Points V.V.obj, Points.map (EtaleSiteHom.φ g).hom y = x := by
  obtain ⟨A, a, ha⟩ := W.V.property.exists_etaleAtlas
  obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift ha x
  let T := A.affineCover.X i
  let b : AlgSpace.ofScheme.obj T ⟶ W.V := AlgSpace.ofScheme.map (A.affineCover.f i) ≫
    (ObjectProperty.homMk a : AlgSpace.ofScheme.obj A ⟶ W.V)
  have hb : IsEtaleSpaceHom b := isEtaleSpaceHom_comp _ _
    (isEtaleSpaceHom_ofSchemeMap (A.affineCover.f i)) (isEtaleSpaceHom_of_etaleAtlas _ ha)
  let t : StackInGroupoids.Hom (schemeStack T) S :=
    (Pseudofunctor.ofPresheafMap b.hom ≫
      (W.v : (ofAlgSpace W.V).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
      (ofAlgSpace (AlgSpace.ofScheme.obj T)).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hb) W.isEtale
  let Z : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj T, t, ht⟩
  let k : Z ⟶ W := (⟨b, Iso.refl _⟩ : EtaleSiteHom Z W)
  obtain ⟨z, hz⟩ := exists_schemePoint_eq T y
  obtain ⟨U, r, _, hr, ⟨w, hw⟩, ⟨cell⟩⟩ := (hasAffineNodalSchemeCharts_iff f).mp hc T t z
  have hU : IsRepresentableWith (HoldsViaSome @Etale) U.toBase :=
    isRepresentableWith_of_iso cell
      (compositionRepresentableEtale _ _ (schemeStackMap_representableEtale r) ht)
  let V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj U.base, U.toBase, hU⟩
  rw [HodgeAtoms.schemeStackMap_def] at cell
  let l : V ⟶ Z := (⟨AlgSpace.ofScheme.map r, cell.symm⟩ : EtaleSiteHom V Z)
  refine ⟨V, l ≫ k, ?_, structureSheafRingMap_bijective_nodal f hS hX U hU, schemePoint U.base w, ?_⟩
  · exact isEtaleSpaceHom_comp _ _ (isEtaleSpaceHom_ofSchemeMap r) hb
  · change Points.map (yoneda.map r ≫ b.hom) (schemePoint U.base w) = x
    refine (pointsMap_comp (yoneda.map r) b.hom (schemePoint U.base w)).trans ?_
    have hy' : Points.map (yoneda.map r) (schemePoint U.base w) = y := by
      rw [schemePoint_map, hw, hz]
    exact (congrArg (Points.map b.hom) hy').trans hy

/-- For a projection admitting nodal scheme charts the map on structure sheaves
is bijective on sections over every object of the small étale site. -/
theorem structureSheafRingMap_bijective_of_nodal_charts {X S : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S) (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)
    (hc : hasAffineNodalSchemeCharts f) :
    ∀ V, Function.Bijective ((structureSheafRingMap f hS hX).hom.app V) := by
  let P : ObjectProperty (AlgebraicSpaceEtaleObject S.toSchPseudofunctor) :=
    fun V => Function.Bijective ((structureSheafRingMap f hS hX).hom.app (op V))
  have hP : Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects
      (etaleTopology S.toSchPseudofunctor) P := by
    intro W
    choose V g he hb hx using exists_nodal_bijective_chart f hS hX hc W
    refine ⟨Points W.V.obj, V, g, ?_, hb⟩
    have hpre : Presieve.ofArrows V g ∈ etalePrecoverage S.toSchPseudofunctor W := by
      refine ⟨?_, fun x => ?_⟩
      · rintro _ _ ⟨i⟩
        exact he i
      · obtain ⟨y, hy⟩ := hx x
        exact ⟨V x, g x, ⟨x⟩, y, hy⟩
    exact Precoverage.generate_mem_toGrothendieck hpre
  have : IsIso (structureSheafRingMap f hS hX) :=
    Stacks.CategoryTheory.Sheaf.isIso_of_hasEnoughObjects_bijective _ hP (fun _ h => h)
  intro V
  exact ConcreteCategory.bijective_of_isIso _

end HodgeAtoms.Stack

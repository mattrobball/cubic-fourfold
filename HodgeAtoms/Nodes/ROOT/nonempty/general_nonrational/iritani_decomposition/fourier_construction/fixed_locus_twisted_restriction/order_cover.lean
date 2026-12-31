module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_substack
import TauCeti.AlgebraicGeometry.RationalPoint.Image
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Étale charts satisfying a prescribed condition through every complex object
admit a small subfamily covering all stack points. -/
@[blueprint "HodgeAtoms.bigJFixed_order_cover"]
theorem bigJFixed_order_cover {Z : StackOver S} (hZ : IsSeparatedDMFiniteType Z)
    (P : ∀ U : Scheme.{0}, StackInGroupoids.Hom (schemeStack U) Z.X → Prop)
    (h : ∀ x : Z.X.toSchPseudofunctor.obj ⟨op S⟩, Z.str x = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ x)) ∧ P U p) :
    ∃ (J : Type) (U : J → Scheme.{0}) (p : ∀ j, StackInGroupoids.Hom (schemeStack (U j)) Z.X),
      (∀ j, IsRepresentableWith (HoldsViaSome @Etale) (p j)) ∧
      (∀ x : StackPoints Z.X, ∃ j, ∃ u : U j, StackPoints.ofScheme (p j) u = x) ∧
      ∀ j, P (U j) (p j) := by
  classical
  obtain ⟨-, A, -, hA⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff Z).mp hZ.2.2
  let J := {f : S ⟶ A.U // f ≫ Z.atlasStr A = 𝟙 S}
  choose U p he ha hp using fun j : J => h _ ((StacksBridge.str_atlasMap Z A S j.val).trans j.property)
  refine ⟨J, U, p, he, ?_, hp⟩
  let V := ⋃ j, Set.range (StackPoints.ofScheme (p j))
  have ho : IsOpen V := isOpen_iUnion fun j => (etaleChart_isOpenMap (p j) (he j)).isOpen_range
  intro x
  obtain ⟨u, hu⟩ := smoothAtlas_pointOfScheme_surjective Z.X A x
  change StackPoints.ofScheme A.map u = x at hu
  suffices x ∈ V by simpa only [V, Set.mem_iUnion, Set.mem_range] using this
  by_contra hn
  obtain ⟨f,hf,hout⟩ := (StackPoints.isOpen_iff_ofScheme.mp ho A.U A.map).isClosed_compl.isLocallyClosed.exists_rationalPoint_mem
    (Z.atlasStr A) ⟨u, fun hm => hn (hu ▸ hm : x ∈ V)⟩
  let j : J := ⟨f,hf⟩
  obtain ⟨a, ⟨e⟩⟩ := ha j
  apply hout
  refine Set.mem_iUnion.mpr ⟨j, a (IsLocalRing.closedPoint ℂ), ?_⟩
  refine (StackPoints.ofScheme_precomp (p j) a (IsLocalRing.closedPoint ℂ)).symm.trans (Eq.trans ?_ (StackPoints.ofScheme_precomp A.map f (IsLocalRing.closedPoint ℂ)))
  have ei := e
  exact stackPoints_ofObj_eq_of_iso (Y := Z.X) (T := S)
    (show (p j |>.app ⟨op S⟩).toFunctor.obj
      (show ULift.{1} (Discrete (S ⟶ U j)) from ⟨⟨𝟙 S ≫ a⟩⟩) ≅
      (A.map.app ⟨op S⟩).toFunctor.obj
      (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨𝟙 S ≫ f⟩⟩) from by
        rw [Category.id_comp, Category.id_comp]
        exact ei) (IsLocalRing.closedPoint ℂ)
end HodgeAtoms

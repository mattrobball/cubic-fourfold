module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stack_complex_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "base" => Spec (CommRingCat.of ℂ)

/-- A Deligne-Mumford stack of finite type over the complex numbers with a geometric point over
any field has a point over the identity of the base. -/
theorem bigJFixed_series_point (G : StackOver base) (hG : IsSeparatedDMFiniteType G)
    (p : GeometricPoint G.X) :
    Nonempty (StackOver.Hom (⟨schemeStack base, schemeStackMap (𝟙 base)⟩ :
      StackOver base) G) := by
  obtain ⟨A⟩ := hG.1.isAlgebraicStack.nonempty_smoothAtlas
  have hft : LocallyOfFiniteType (G.atlasStr A) :=
    atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hG.2.2 A
  let _ := p.instField
  let _ := p.instIsAlgClosed
  obtain ⟨a₀, -⟩ := A.lift_geometricPoint p.K
    ((p.point.app ⟨op (Spec (CommRingCat.of p.K))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩)
  have : Nonempty A.U := ⟨a₀ (IsLocalRing.closedPoint p.K)⟩
  have : JacobsonSpace A.U := LocallyOfFiniteType.jacobsonSpace (G.atlasStr A)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := A.U) (Z := Set.univ)
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  let s := pointOfClosedPoint (G.atlasStr A) x hx
  have hs : s ≫ G.atlasStr A = 𝟙 base := pointOfClosedPoint_comp (G.atlasStr A) x hx
  have assoc : ∀ {P Q R T : StackInGroupoids.{0}} (a : StackInGroupoids.Hom P Q)
      (b : StackInGroupoids.Hom Q R) (c : StackInGroupoids.Hom R T),
      (a.vcomp b).vcomp c = a.vcomp (b.vcomp c) := fun a b c =>
    Category.assoc (obj := StackInGroupoids.{0}) a b c
  have h : ((schemeStackMap s).vcomp A.map).vcomp G.toBase = schemeStackMap (𝟙 base) := by
    have e := vcomp_eq_schemeStackMap_atlasStr A
    have e' := schemeStackMap_comp_eq s (G.atlasStr A)
    rw [hs] at e'
    exact (assoc _ _ _).trans ((congrArg (fun f => (schemeStackMap s).vcomp f) e).trans e'.symm)
  exact ⟨Over.homMk ((schemeStackMap s).vcomp A.map) h⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.prestable_marked_isom_lfp.family_space_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.relative_hom_identifications
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.relative_hom_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_space.representable_restriction

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The relative Hom functor of a marked prestable curve family into a smooth projective
complex variety is represented by an algebraic space over the base, locally of finite presentation
over the base on an étale presentation. -/
theorem stableMapSquare_homSpace_lfp
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (D : MarkedCurveFamily T n) :
    let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
    let d := D.space.hom.hom
    let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
    let target := Over.mk (yoneda.map Y.structureMap)
    ∃ (H : Over (yoneda.obj T)),
      IsAlgebraicSpace H.left ∧ HoldsViaSome @LocallyOfFinitePresentation H.hom ∧
        Nonempty (tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target) := by
  intro tests d domains target
  obtain ⟨U, a, ha⟩ := D.space.left.property.exists_etaleAtlas
  let π : EtalePresentation D.space.left.obj := ⟨U, a, ha⟩
  have : Smooth Y.structureMap := Y.smooth
  have : IsProjective Y.structureMap := Y.projective
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation (pullback.fst g Y.structureMap) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨H, hH, hlfp, ⟨i⟩⟩ := exists_relativeHom_algebraicSpace d
    (yoneda.map (pullback.fst g Y.structureMap)) D.space.left.property.isSheaf
    (Scheme.fppfTopology.yoneda.obj _).property π (pullback g Y.structureMap)
    (fun B hT hπ _ => markedCurveFamily_spaceRestriction_props D π B hT hπ)
    (fun B hT _ hY => representable_spaceRestriction_props B hT hY _ hfp)
  obtain ⟨j⟩ := nonempty_relativeHom_pullback_iso g Y.structureMap d
  exact ⟨H, hH, hlfp, ⟨i ≪≫ j⟩⟩

end HodgeAtoms.Stack

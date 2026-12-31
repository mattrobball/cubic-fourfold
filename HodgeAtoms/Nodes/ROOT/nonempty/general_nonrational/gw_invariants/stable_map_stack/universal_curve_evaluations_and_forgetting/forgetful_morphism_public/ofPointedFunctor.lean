module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

universe u

namespace HodgeAtoms.Stack


/-- On morphisms of scheme families, take the functor of points of the map of total spaces. -/
def MarkedCurveFamily.ofPointedFunctor (T : Scheme.{u}) (n : ℕ) :
    PointedPrestableFamily T n ⥤ MarkedCurveFamily T n where
  obj := MarkedCurveFamily.ofPointed
  map φ := MarkedCurveFamily.homMk (yoneda.map φ.hom)
    (by change yoneda.map φ.hom ≫ yoneda.map _ = yoneda.map _
        rw [← yoneda.map_comp, φ.hom_comp_toBase])
    (fun i => by change yoneda.map _ ≫ yoneda.map φ.hom = yoneda.map _
                 rw [← yoneda.map_comp, φ.marking_comp_hom])
  map_id F := by
    apply MarkedCurveFamily.hom_ext
    exact yoneda.map_id _
  map_comp φ ψ := by
    apply MarkedCurveFamily.hom_ext
    exact yoneda.map_comp _ _







end HodgeAtoms.Stack

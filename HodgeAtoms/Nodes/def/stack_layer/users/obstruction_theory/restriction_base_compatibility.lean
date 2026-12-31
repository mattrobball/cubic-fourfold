module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child3
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

/-!
# Compatibility of chart-to-base maps with arrows of scheme-chart étale objects

New-layer restatement (pseudofunctors on all schemes of a universe `u`, no base) of the old
`chartRealizationRestrictionBaseCompatibility` (stated there for presheaves on schemes over
`Spec ℂ` at universe 0; nothing in it uses the complex numbers).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For every arrow `f : A ⟶ B` of the opposite of the scheme-chart étale site of `X` and every
morphism `g : X ⟶ h_Z` to the stack of a scheme `Z`, the morphism of chart schemes
`B.U ⟶ A.U` induced by `f` (through the stored chart isomorphisms) followed by the chart-to-base
map of `A` equals the chart-to-base map of `B`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.restriction_base_compatibility"]
theorem chartRealizationRestrictionBaseCompatibility (X : SchPseudofunctor.{u})
    (Z : Scheme.{u})
    (A B : (InducedCategory (AlgebraicSpaceEtaleObject X)
      (fun A : SchemeChartEtaleObjectData X => A.object))ᵒᵖ)
    (f : A ⟶ B) (g : X.StrongTrans (schemeStack Z).toSchPseudofunctor) :
    AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom) ≫
        schemeChartToBase A.unop g =
      schemeChartToBase B.unop g := by
  -- Step 1: reduce to an equality of natural transformations between the functors of points,
  -- using that `yoneda` is faithful and commutes with composition.
  apply yoneda.map_injective
  have hL :
      yoneda.map (AlgSpace.ofScheme.preimage (B.unop.chart.inv ≫ f.unop.hom.φ ≫ A.unop.chart.hom))
        = (B.unop.chart.inv.hom : yoneda.obj B.unop.U ⟶ B.unop.object.V.obj) ≫ f.unop.hom.φ.hom ≫
            (A.unop.chart.hom.hom : A.unop.object.V.obj ⟶ yoneda.obj A.unop.U) := by
    rw [← AlgSpace.ofScheme_map_hom, Functor.map_preimage]
    rfl
  have eA : yoneda.map (schemeChartToBase A.unop g) = homOfStrongTrans (A.unop.toX.vcomp g) :=
    Functor.map_preimage yoneda _
  have eB : yoneda.map (schemeChartToBase B.unop g) = homOfStrongTrans (B.unop.toX.vcomp g) :=
    Functor.map_preimage yoneda _
  rw [Functor.map_comp, hL, eA, eB]
  -- Step 2: pointwise. Applied at `T` and `h : T ⟶ B.U`, both sides are equal points of `Z`.
  ext T h
  have hA : A.unop.chart.hom.hom ≫ A.unop.chart.inv.hom
      = 𝟙 A.unop.object.V.obj :=
    ObjectProperty.isoHom_inv_id_hom A.unop.chart
  have cA : ∀ y : A.unop.object.V.obj.obj T,
      A.unop.chart.inv.hom.app T (A.unop.chart.hom.hom.app T y) = y := fun y => by
    have h := congrArg (fun m : A.unop.object.V.obj ⟶ A.unop.object.V.obj => m.app T y) hA
    exact h
  dsimp only [homOfStrongTrans]
  show pt (yoneda.obj Z) (((A.unop.toX.vcomp g).app { as := T }).toFunctor.obj
        ⟨⟨A.unop.chart.hom.hom.app T (f.unop.hom.φ.hom.app T (B.unop.chart.inv.hom.app T h))⟩⟩)
      = pt (yoneda.obj Z) (((B.unop.toX.vcomp g).app { as := T }).toFunctor.obj ⟨⟨h⟩⟩)
  have eAv : ((A.unop.toX.vcomp g).app { as := T }).toFunctor.obj
        ⟨⟨A.unop.chart.hom.hom.app T (f.unop.hom.φ.hom.app T (B.unop.chart.inv.hom.app T h))⟩⟩
      = (g.app { as := T }).toFunctor.obj
          ((A.unop.object.v.app { as := T }).toFunctor.obj
            ⟨⟨f.unop.hom.φ.hom.app T (B.unop.chart.inv.hom.app T h)⟩⟩) := by
    show (g.app { as := T }).toFunctor.obj ((A.unop.object.v.app { as := T }).toFunctor.obj
        ⟨⟨A.unop.chart.inv.hom.app T
          (A.unop.chart.hom.hom.app T (f.unop.hom.φ.hom.app T (B.unop.chart.inv.hom.app T h)))⟩⟩) = _
    rw [cA]
  rw [eAv]
  have eBv : ((B.unop.toX.vcomp g).app { as := T }).toFunctor.obj ⟨⟨h⟩⟩
      = (g.app { as := T }).toFunctor.obj
          ((B.unop.object.v.app { as := T }).toFunctor.obj ⟨⟨B.unop.chart.inv.hom.app T h⟩⟩) := rfl
  rw [eBv]
  exact (hom_eq (yoneda.obj Z)
    ((g.app { as := T }).toFunctor.map (f.unop.hom.α T (B.unop.chart.inv.hom.app T h)).hom)).symm

end HodgeAtoms.Stack

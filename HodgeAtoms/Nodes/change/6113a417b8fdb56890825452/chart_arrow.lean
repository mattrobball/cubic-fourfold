module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_composite_chart
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.chart_etale_object_data
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Postcomposition sends an étale object over the underlying chart to an étale
object of the stack. -/
def relativeChartSiteObject {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)) : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
  sliceChartObj V T.object

/-- The pointwise isomorphisms obtained by postcomposing with the chart map
satisfy the modification naturality equation. -/
@[blueprint "stack_relative_differential_chart_arrow"]
theorem relativeChartSiteArrow_naturality {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {A B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)}
    (g : A ⟶ B) :
    let U := relativeChartSiteObject V A
    let W := relativeChartSiteObject V B
    let φ := g.hom.φ
    let α := fun (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) =>
      (V.v.app ⟨T⟩).toFunctor.mapIso (g.hom.α T x)
    ∀ {T T' : Scheme.{u}ᵒᵖ} (i : T ⟶ T') (x : U.V.obj.obj T),
      (U.v.naturality i.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk x)) ≫
          (X.toSchPseudofunctor.map i.toLoc).toFunctor.map (α T x).hom =
        (α T' (U.V.obj.map i x)).hom ≫
          (W.v.app ⟨T'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply φ.hom i x⟩ :
              (ULift.up.{u + 1} (Discrete.mk (φ.hom.app T' (U.V.obj.map i x)))) ⟶
                (ULift.up.{u + 1} (Discrete.mk (W.V.obj.map i (φ.hom.app T x))))) ≫
          (W.v.naturality i.toLoc).hom.toNatTrans.app (ULift.up.{u + 1} (Discrete.mk (φ.hom.app T x))) := by
  set_option backward.isDefEq.respectTransparency false in
    open scoped Bicategory Pseudofunctor.StrongTrans in
      exact (by
      dsimp
      intro T T' i x
      let f : relativeChartSiteObject V A ⟶ relativeChartSiteObject V B := by
        let m := HodgeAtoms.Stack.ofPresheafHom g.hom.φ.hom
        exact ⟨g.hom.φ,
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.hom.iso V.v ≪≫
            Bicategory.associator (B := SchPseudofunctor.{u}) m B.object.v V.v⟩
      simpa [EtaleSiteHom.α, f, relativeChartSiteObject, sliceChartObj] using
        (EtaleSiteHom.α_naturality f i x))

end HodgeAtoms.Stack

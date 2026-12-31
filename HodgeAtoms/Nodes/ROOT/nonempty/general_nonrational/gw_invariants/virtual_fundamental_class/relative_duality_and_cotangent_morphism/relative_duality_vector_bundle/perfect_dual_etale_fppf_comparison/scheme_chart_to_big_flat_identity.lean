module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Identity preservation for the scheme-chart inclusion. -/
@[blueprint "scheme_chart_to_big_flat_identity"]
theorem schemeChartToBigFlatIdentity {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1}) :
    ∀ A, (schemeChartToBigFlatPrefunctor (sliceExtension F)).map (𝟙 A) =
      𝟙 ((schemeChartToBigFlatPrefunctor (sliceExtension F)).obj A) := by
  intro A
  let f : EtaleSiteHom A.object A.object := 𝟙 A.object
  let k₀ : A.U ⟶ A.U := AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.φ ≫ A.chart.hom)
  have hBase : k₀ = 𝟙 A.U := by
    apply CategoryTheory.Functor.map_injective AlgSpace.ofScheme
    simp only [k₀, CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_id]
    change A.chart.inv ≫ 𝟙 A.object.V ≫ A.chart.hom = 𝟙 _
    cat_disch
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hBase ?_
  let T : LocallyDiscrete Schemeᵒᵖ := ⟨op A.U⟩
  let v := A.object.v
  let x := A.chart.inv.hom.app (op A.U) (𝟙 A.U)
  let X := (v.app T).toFunctor.obj (ULift.up (Discrete.mk x))
  -- Replace the base map while keeping its dependent discrete comparison arrow well typed.
  have hFiber (k : A.U ⟶ A.U) (hk : k = 𝟙 A.U)
      (d : ULift.up (Discrete.mk x) ⟶ ULift.up (Discrete.mk (A.object.V.obj.map k.op x))) :
      (v.app T).toFunctor.map d ≫
          (v.naturality k.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        ((sliceExtension F).mapId T).inv.toNatTrans.app X ≫
          eqToHom (congrArg (fun l : A.U ⟶ A.U =>
            ((sliceExtension F).map l.op.toLoc).toFunctor.obj X) hk.symm) := by
    subst k
    simp only [eqToHom_refl, Category.comp_id]
    change (v.app T).toFunctor.map d ≫
      (v.naturality (𝟙 T)).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        ((sliceExtension F).mapId T).inv.toNatTrans.app X
    rw [Pseudofunctor.StrongTrans.naturality_id_hom_app, ← Functor.map_comp_assoc]
    have hd : d ≫ ((ofAlgSpace A.object.V).toSchPseudofunctor.mapId T).hom.toNatTrans.app
        (ULift.up (Discrete.mk x)) = 𝟙 (ULift.up.{u + 1, u} (Discrete.mk x)) := Discrete.hom_eq
    rw [hd]
    erw [(v.app T).toFunctor.map_id (ULift.up (Discrete.mk x)), Category.id_comp]
  have hAlpha : (f.α (op A.U) x).hom = 𝟙 X := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp f.iso T)).hom.app
      (ULift.up (Discrete.mk x)) = 𝟙 X
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  simp only [schemeChartToBigFlatPrefunctor]
  change (f.α (op A.U) x).hom ≫ (v.app T).toFunctor.map _ ≫
    (v.naturality k₀.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) = _
  rw [hAlpha, Category.id_comp]
  exact hFiber k₀ hBase _

end HodgeAtoms.Stack

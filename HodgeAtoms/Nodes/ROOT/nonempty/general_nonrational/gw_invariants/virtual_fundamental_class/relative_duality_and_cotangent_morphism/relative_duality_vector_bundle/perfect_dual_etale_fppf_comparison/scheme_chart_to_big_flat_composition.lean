module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck (ι map mapCompIso)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Composition preservation for the scheme-chart inclusion. -/
@[blueprint "scheme_chart_to_big_flat_composition"]
theorem schemeChartToBigFlatComposition {S : Scheme.{u}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{u, u + 1}) :
    ∀ {A B C} (f : A ⟶ B) (g : B ⟶ C),
      (schemeChartToBigFlatPrefunctor (sliceExtension F)).map (f ≫ g) =
        (schemeChartToBigFlatPrefunctor (sliceExtension F)).map f ≫
          (schemeChartToBigFlatPrefunctor (sliceExtension F)).map g := by
  generalize sliceExtension F = X
  intro A B C f g
  let Charts := InducedCategory (AlgebraicSpaceEtaleObject X)
    (fun A : SchemeChartEtaleObjectData X => A.object)
  let P (V : AlgSpace.{u}) := (ofAlgSpace V).toSchPseudofunctor
  let point (D : Charts) : (P D.object.V).CoGrothendieck :=
    ⟨D.U, ULift.up (Discrete.mk (D.chart.inv.hom.app (op D.U) (𝟙 D.U)))⟩
  let induced {V W : AlgSpace.{u}} (φ : V ⟶ W) : P V ⟶ P W :=
    HodgeAtoms.Stack.ofPresheafHom φ.hom
  let base {D E : Charts} (h : D ⟶ E) : D.U ⟶ E.U :=
    AlgSpace.ofScheme.preimage (D.chart.inv ≫ h.hom.φ ≫ E.chart.hom)
  -- The underlying arrow lands in the total category of a discrete presheaf.
  let lift {D E : Charts} (h : D ⟶ E) :
      (map (induced h.hom.φ)).obj (point D) ⟶ point E := by
    have hchart : D.chart.inv ≫ h.hom.φ = AlgSpace.ofScheme.map (base h) ≫ E.chart.inv := by
      dsimp only [base]
      rw [Functor.map_preimage]
      simp
    refine ⟨base h, ⟨?_⟩⟩
    change h.hom.φ.hom.app (op D.U) (D.chart.inv.hom.app (op D.U) (𝟙 D.U)) =
      E.object.V.obj.map (base h).op (E.chart.inv.hom.app (op E.U) (𝟙 E.U))
    calc
      _ = E.chart.inv.hom.app (op D.U) ((yoneda.obj E.U).map (base h).op (𝟙 E.U)) := by
        simpa [AlgSpace.ofScheme_map_hom] using
          congrArg (fun l : AlgSpace.ofScheme.obj D.U ⟶ E.object.V =>
            l.hom.app (op D.U) (𝟙 D.U)) hchart
      _ = _ := NatTrans.naturality_apply E.chart.inv.hom (base h).op (𝟙 E.U)
  let component {D E : Charts} (h : D ⟶ E) :=
    (totalModificationComponent h.hom.iso (point D)).hom
  have factor {D E : Charts} (h : D ⟶ E) :
      (schemeChartToBigFlatPrefunctor X).map h =
        component h ≫ (map E.object.v).map (lift h) := by
    exact (ι_map_comp_cgHom (base h) (h.hom.α (op D.U)
      (D.chart.inv.hom.app (op D.U) (𝟙 D.U))).hom _).symm
  have mapComp {P₁ P₂ P₃ : SchPseudofunctor.{u}}
      (α : P₁ ⟶ P₂) (β : P₂ ⟶ P₃) {a b : P₁.CoGrothendieck} (t : a ⟶ b) :
      (map (α ≫ β)).map t = (map β).map ((map α).map t) := by
    simpa [mapCompIso] using ((mapCompIso α β).hom.naturality t)
  let fPoint := (map (induced f.hom.φ)).obj (point A)
  let gComponent := (totalModificationComponent g.hom.iso fPoint).hom
  have naturality :
      (map B.object.v).map (lift f) ≫ component g =
        gComponent ≫ (map C.object.v).map ((map (induced g.hom.φ)).map (lift f)) := by
    exact (totalModificationComponent_naturality g.hom.iso (lift f)).trans
      (congrArg (gComponent ≫ ·) (mapComp (induced g.hom.φ) C.object.v (lift f)))
  have component_comp : component f ≫ gComponent = component (f ≫ g) := by
    change (ι X A.U).map (f.hom.α (op A.U) _).hom ≫
        (ι X A.U).map (g.hom.α (op A.U) _).hom =
      (ι X A.U).map (EtaleSiteHom.α (f.hom ≫ g.hom) (op A.U) _).hom
    rw [← Functor.map_comp, etaleSiteHom_α_comp]
    rfl
  have lift_comp : (map (induced g.hom.φ)).map (lift f) ≫ lift g = lift (f ≫ g) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
    change base f ≫ base g = base (f ≫ g)
    apply Functor.map_injective AlgSpace.ofScheme
    simp only [base, Functor.map_preimage, Functor.map_comp]
    change (A.chart.inv ≫ f.hom.φ ≫ B.chart.hom) ≫ B.chart.inv ≫ g.hom.φ ≫ C.chart.hom =
      A.chart.inv ≫ f.hom.φ ≫ g.hom.φ ≫ C.chart.hom
    cat_disch
  rw [factor (f ≫ g), factor f, factor g]
  symm
  calc
    _ = component f ≫ ((map B.object.v).map (lift f) ≫ component g) ≫
        (map C.object.v).map (lift g) := by simp only [Category.assoc]
    _ = (component f ≫ gComponent) ≫
        ((map C.object.v).map ((map (induced g.hom.φ)).map (lift f)) ≫
          (map C.object.v).map (lift g)) := by rw [naturality]; simp only [Category.assoc]
    _ = _ := by rw [component_comp, ← Functor.map_comp, lift_comp]

end HodgeAtoms.Stack

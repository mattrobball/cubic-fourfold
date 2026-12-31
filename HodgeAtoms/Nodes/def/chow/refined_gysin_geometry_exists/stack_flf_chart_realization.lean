module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.pair_restrict
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow

/-!
# Chart realization of a Cartesian finite locally free module

For a Deligne–Mumford stack `Y`, a Cartesian finite locally free module `M` on `Y`, and an étale
scheme chart `src` of `Y` with base point `u`, restricting `stackFiniteLocallyFree_toEtale M`
(with scalars transported along `structureSheafComparison_gen`) to the small étale site of `src`
is canonically isomorphic to `etaleModuleRealization src.object.V src.U src.chart.hom (M.pullback u).obj`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- The canonical initial element of the category of elements of a scheme-charted algebraic space. -/
private abbrev chartInitElem {X : SchPseudofunctor.{u}} (A : SchemeChartEtaleObjectData X) :
    A.object.V.obj.Elements :=
  Functor.elementsMk A.object.V.obj (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U))

/-- The unique arrow from `chartInitElem A` to any element `j` of `A.object.V.obj.Elements`. -/
private def chartInitArrow {X : SchPseudofunctor.{u}} (A : SchemeChartEtaleObjectData X)
    (j : A.object.V.obj.Elements) : chartInitElem A ⟶ j where
  hom := (A.chart.hom.hom.app j.1 j.2 : j.1.unop ⟶ A.U).op
  map_val := by
    let f : j.1.unop ⟶ A.U := A.chart.hom.hom.app j.1 j.2
    have hnat := congrArg (fun m => m (𝟙 A.U)) (A.chart.inv.hom.naturality f.op)
    have hid : A.chart.inv.hom.app j.1 (A.chart.hom.hom.app j.1 j.2) = j.2 :=
      congrArg (fun η => η.hom.app j.1 j.2) A.chart.hom_inv_id
    exact hnat.symm.trans ((congrArg (A.chart.inv.hom.app j.1) (Category.comp_id f)).trans hid)

private theorem etaleElemHomToCoGroth_id_eq {Y : StackInGroupoids.{u}}
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements) :
    etaleElemHomToCoGroth U (𝟙 j) = 𝟙 (etaleElemToCoGroth U j) := by
  have hinner : ∀ (src : (ofAlgSpace U.V).toSchPseudofunctor.CoGrothendieck) (a : src ⟶ src),
      a.base = 𝟙 src.base →
      (Pseudofunctor.CoGrothendieck.map U.v).map a =
        𝟙 ((Pseudofunctor.CoGrothendieck.map U.v).obj src) := by
    intro src a ha
    have h0 : a = 𝟙 src := by
      ext
      · exact ha
      · let _ : Subsingleton (src.fiber ⟶
          ((ofAlgSpace U.V).toSchPseudofunctor.map a.base.op.toLoc).toFunctor.obj src.fiber) :=
          HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
            _ _ _
        exact Subsingleton.elim _ _
    rw [h0, CategoryTheory.Functor.map_id]
  exact hinner _ _ rfl

private theorem etaleElemHomToCoGroth_comp_eq {Y : StackInGroupoids.{u}}
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {j j' j'' : U.V.obj.Elements} (g : j ⟶ j') (h : j' ⟶ j'') :
    etaleElemHomToCoGroth U (g ≫ h) =
      etaleElemHomToCoGroth U h ≫ etaleElemHomToCoGroth U g := by
  have hcomp : ∀ {a b c : (ofAlgSpace U.V).toSchPseudofunctor.CoGrothendieck}
      (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c), k.base = f.base ≫ g.base →
      (Pseudofunctor.CoGrothendieck.map U.v).map k =
        (Pseudofunctor.CoGrothendieck.map U.v).map f ≫
          (Pseudofunctor.CoGrothendieck.map U.v).map g := by
    intro a b c f g k hk
    have h0 : k = f ≫ g := by
      ext
      · exact hk
      · let _ : Subsingleton (a.fiber ⟶
          ((ofAlgSpace U.V).toSchPseudofunctor.map k.base.op.toLoc).toFunctor.obj c.fiber) :=
          HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
            _ _ _
        exact Subsingleton.elim _ _
    rw [h0, CategoryTheory.Functor.map_comp]
  exact hcomp _ _ _ rfl

/-- Evaluating a compatible section of `M.carrier` over a scheme-charted étale object at its
initial element is a bijection. -/
private def etaleSectionsEvalEquiv {Y : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Y)
    (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
    ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier A.object) ≃
      M.carrier.val.obj (op (etaleElemToCoGroth A.object (chartInitElem A))) where
  toFun s := s.1 (chartInitElem A)
  invFun m :=
    ⟨fun j => M.carrier.val.presheaf.map (etaleElemHomToCoGroth A.object (chartInitArrow A j)).op m,
      fun {j₁ j₂} g => by
        have huniq : chartInitArrow A j₁ ≫ g = chartInitArrow A j₂ := by
          ext
          have h1 : A.chart.inv.hom.app j₂.1
              (g.hom.unop ≫ A.chart.hom.hom.app j₁.1 j₁.2) = j₂.2 := by
            have hnat := congrArg (fun m => m (A.chart.hom.hom.app j₁.1 j₁.2))
              (A.chart.inv.hom.naturality g.hom)
            have hid : A.chart.inv.hom.app j₁.1 (A.chart.hom.hom.app j₁.1 j₁.2) = j₁.2 :=
              congrArg (fun η => η.hom.app j₁.1 j₁.2) A.chart.hom_inv_id
            exact hnat.trans ((congrArg (A.object.V.obj.map g.hom) hid).trans g.map_val)
          have h2 : A.chart.hom.hom.app j₂.1
              (A.chart.inv.hom.app j₂.1 (g.hom.unop ≫ A.chart.hom.hom.app j₁.1 j₁.2)) =
              g.hom.unop ≫ A.chart.hom.hom.app j₁.1 j₁.2 :=
            congrArg (fun η => η.hom.app j₂.1 (g.hom.unop ≫ A.chart.hom.hom.app j₁.1 j₁.2))
              A.chart.inv_hom_id
          exact h2.symm.trans (congrArg (A.chart.hom.hom.app j₂.1) h1)
        change M.carrier.val.presheaf.map (etaleElemHomToCoGroth A.object g).op
            (M.carrier.val.presheaf.map
              (etaleElemHomToCoGroth A.object (chartInitArrow A j₁)).op m) =
          M.carrier.val.presheaf.map (etaleElemHomToCoGroth A.object (chartInitArrow A j₂)).op m
        rw [← huniq, etaleElemHomToCoGroth_comp_eq, op_comp]
        exact (ConcreteCategory.congr_hom
          (M.carrier.val.presheaf.map_comp _ _) m).symm⟩
  left_inv s := by
    apply Subtype.ext
    funext j
    exact s.2 (chartInitArrow A j)
  right_inv m := by
    dsimp only
    have huniq : chartInitArrow A (chartInitElem A) = 𝟙 (chartInitElem A) := by
      ext
      exact congrArg (fun η => η.hom.app (op A.U) (𝟙 A.U)) A.chart.inv_hom_id
    rw [huniq, etaleElemHomToCoGroth_id_eq]
    exact ConcreteCategory.congr_hom (M.carrier.val.presheaf.map_id _) m

/-- The canonical arrow in `Y.toSchPseudofunctor.CoGrothendieck` from the initial test point of
`T` (over `src`) to the base point of `src`, lying over `𝟙 T.U ≫ schemeChartToBase T ...`. -/
def chartTestArrow {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object)) :
    etaleElemToCoGroth ((relativeChartSiteFunctor src.object).obj T)
      (Functor.elementsMk T.object.V.obj (op T.U) (T.chart.inv.hom.app (op T.U) (𝟙 T.U))) ⟶
      etaleElemToCoGroth src.object
        (Functor.elementsMk src.object.V.obj (op src.U)
          (src.chart.inv.hom.app (op src.U) (𝟙 src.U))) :=
  let gT : T.U ⟶ src.U := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
  let hchart := HodgeAtoms.schemeChartToBase_iso_chart_inv src.object.V src.U src.chart T
    (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom) rfl
  let elemArr : chartInitElem src ⟶
      (NatTrans.mapElements (sliceMap T.object).hom).obj (chartInitElem T) :=
    { hom := gT.op
      map_val := by
        have hnat := congrArg (fun m => m (𝟙 src.U)) (src.chart.inv.hom.naturality gT.op)
        have h1 : src.object.V.obj.map gT.op (src.chart.inv.hom.app (op src.U) (𝟙 src.U)) =
            src.chart.inv.hom.app (op T.U) gT :=
          hnat.symm.trans (congrArg (src.chart.inv.hom.app (op T.U)) (Category.comp_id gT))
        have h2 := congrArg (fun η => η.app (op T.U) (𝟙 T.U)) hchart
        have h3 : (AlgSpace.ofScheme.map gT).hom.app (op T.U) (𝟙 T.U) = gT := Category.id_comp gT
        have h4 : (HodgeAtoms.homOfStrongTransAlg T.object.v).app (op T.U)
              (T.chart.inv.hom.app (op T.U) (𝟙 T.U)) =
            (sliceMap T.object).hom.app (op T.U) (T.chart.inv.hom.app (op T.U) (𝟙 T.U)) := rfl
        exact h1.trans ((congrArg (src.chart.inv.hom.app (op T.U)) h3.symm).trans
          (h2.symm.trans h4)) }
  etaleSiteHomToCoGroth (sliceChartArrow hY src.object T.object) (chartInitElem T) ≫
    etaleElemHomToCoGroth src.object elemArr

theorem chartTestArrow_base {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object)) :
    (chartTestArrow hY src T).base =
      𝟙 T.U ≫ schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom) := by
  rfl

private theorem chartTestArrow_comp {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    {T' T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object)}
    (f : T' ⟶ T) :
    let W := (relativeChartSiteFunctor src.object).obj T
    let f_stack := (relativeChartSiteFunctor src.object).map f
    let initArr : chartInitElem T ⟶ (NatTrans.mapElements f.hom.φ.hom).obj (chartInitElem T') :=
      chartInitArrow T ((NatTrans.mapElements f.hom.φ.hom).obj (chartInitElem T'))
    let δ : etaleElemToCoGroth ((relativeChartSiteFunctor src.object).obj T') (chartInitElem T') ⟶
        etaleElemToCoGroth W (chartInitElem T) :=
      etaleSiteHomToCoGroth f_stack (chartInitElem T') ≫
        etaleElemHomToCoGroth W initArr
    δ.base = 𝟙 T'.U ≫ dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom ∧
      δ ≫ chartTestArrow hY src T = chartTestArrow hY src T' := by
  intro W f_stack initArr δ
  have hk : initArr.hom.unop =
      dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom := by
    have hdef := dmEtaleChartMap_def (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom
    have hmap : AlgSpace.ofScheme.map
        (dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom) =
        T'.chart.inv ≫ f.hom.φ ≫ T.chart.hom := by
      rw [hdef, AlgSpace.ofScheme.map_preimage]
    have hev := congrArg (fun m : AlgSpace.ofScheme.obj T'.U ⟶ AlgSpace.ofScheme.obj T.U =>
      m.hom.app (op T'.U) (𝟙 T'.U)) hmap
    have hid_dm : (AlgSpace.ofScheme.map
        (dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom)).hom.app
          (op T'.U) (𝟙 T'.U) =
        dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom := by
      rw [AlgSpace.ofScheme_map_hom]
      exact Category.id_comp
        (dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom)
    exact hev.symm.trans hid_dm
  refine ⟨congrArg (𝟙 T'.U ≫ ·) hk, ?_⟩
  have hnat : etaleElemHomToCoGroth W initArr ≫
        etaleSiteHomToCoGroth (sliceChartArrow hY src.object T.object) (chartInitElem T) =
      etaleSiteHomToCoGroth (sliceChartArrow hY src.object T.object)
          ((NatTrans.mapElements f_stack.φ.hom).obj (chartInitElem T')) ≫
        etaleElemHomToCoGroth src.object
          ((NatTrans.mapElements (sliceChartArrow hY src.object T.object).φ.hom).map initArr) :=
    etaleSiteHomToCoGroth_naturality (sliceChartArrow hY src.object T.object) initArr
  have hstep1 : δ ≫ chartTestArrow hY src T =
      etaleSiteHomToCoGroth (f_stack ≫ sliceChartArrow hY src.object T.object)
        (chartInitElem T') ≫
      (etaleElemHomToCoGroth src.object
          ((NatTrans.mapElements (sliceMap T.object).hom).map initArr) ≫
        etaleElemHomToCoGroth src.object
          { hom := (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)).op
            map_val := by
              have hchart := HodgeAtoms.schemeChartToBase_iso_chart_inv src.object.V src.U
                src.chart T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom) rfl
              let gT := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
              have hnat' := congrArg (fun m => m (𝟙 src.U)) (src.chart.inv.hom.naturality gT.op)
              have h1 : src.object.V.obj.map gT.op (src.chart.inv.hom.app (op src.U) (𝟙 src.U)) =
                  src.chart.inv.hom.app (op T.U) gT :=
                hnat'.symm.trans (congrArg (src.chart.inv.hom.app (op T.U)) (Category.comp_id gT))
              have h2 := congrArg (fun η => η.app (op T.U) (𝟙 T.U)) hchart
              have h3 : (AlgSpace.ofScheme.map gT).hom.app (op T.U) (𝟙 T.U) = gT :=
                Category.id_comp gT
              exact h1.trans ((congrArg (src.chart.inv.hom.app (op T.U)) h3.symm).trans h2.symm) }) := by
    dsimp only [δ, chartTestArrow]
    rw [Category.assoc, ← Category.assoc (etaleElemHomToCoGroth W initArr), hnat, Category.assoc,
      ← Category.assoc (etaleSiteHomToCoGroth f_stack (chartInitElem T')),
      ← etaleSiteHomToCoGroth_comp]
    rfl
  have hslice : f_stack ≫ sliceChartArrow hY src.object T.object =
      sliceChartArrow hY src.object T'.object :=
    HodgeAtoms.relativeChartSiteFunctor_map_sliceChartArrow hY src.object f
  have hφ_eq : f.hom.φ ≫ sliceMap T.object = sliceMap T'.object :=
    congrArg (fun m => m.φ) hslice
  have h1 : ((NatTrans.mapElements (sliceMap T.object).hom).obj
        ((NatTrans.mapElements f.hom.φ.hom).obj (chartInitElem T'))) =
      (NatTrans.mapElements (sliceMap T'.object).hom).obj (chartInitElem T') := by
    change Functor.elementsMk src.object.V.obj (op T'.U)
        ((f.hom.φ ≫ sliceMap T.object).hom.app (op T'.U) (chartInitElem T').2) =
      Functor.elementsMk src.object.V.obj (op T'.U)
        ((sliceMap T'.object).hom.app (op T'.U) (chartInitElem T').2)
    rw [hφ_eq]
  have hobj_eq : etaleElemToCoGroth src.object
        ((NatTrans.mapElements (f_stack ≫ sliceChartArrow hY src.object T.object).φ.hom).obj
          (chartInitElem T')) =
      etaleElemToCoGroth src.object
        ((NatTrans.mapElements (sliceChartArrow hY src.object T'.object).φ.hom).obj
          (chartInitElem T')) :=
    congrArg (etaleElemToCoGroth src.object) h1
  have hslice_eq : etaleSiteHomToCoGroth (f_stack ≫ sliceChartArrow hY src.object T.object)
      (chartInitElem T') =
      etaleSiteHomToCoGroth (sliceChartArrow hY src.object T'.object) (chartInitElem T') ≫
      eqToHom hobj_eq.symm := by
    have hsteq : ∀ {a b : (relativeChartSiteFunctor src.object).obj T' ⟶ src.object}
        (hab : a = b) (he : etaleElemToCoGroth src.object
          ((NatTrans.mapElements a.φ.hom).obj (chartInitElem T')) =
          etaleElemToCoGroth src.object
            ((NatTrans.mapElements b.φ.hom).obj (chartInitElem T'))),
        etaleSiteHomToCoGroth a (chartInitElem T') =
          etaleSiteHomToCoGroth b (chartInitElem T') ≫ eqToHom he.symm := by
      intro a b hab he
      subst hab
      exact (Category.comp_id _).symm
    exact hsteq hslice hobj_eq
  let elemT : chartInitElem src ⟶
      (NatTrans.mapElements (sliceMap T.object).hom).obj (chartInitElem T) :=
    { hom := (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)).op
      map_val := by
        have hchart := HodgeAtoms.schemeChartToBase_iso_chart_inv src.object.V src.U
          src.chart T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom) rfl
        let gT := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
        have hnat' := congrArg (fun m => m (𝟙 src.U)) (src.chart.inv.hom.naturality gT.op)
        have h1' : src.object.V.obj.map gT.op (src.chart.inv.hom.app (op src.U) (𝟙 src.U)) =
            src.chart.inv.hom.app (op T.U) gT :=
          hnat'.symm.trans (congrArg (src.chart.inv.hom.app (op T.U)) (Category.comp_id gT))
        have h2 := congrArg (fun η => η.app (op T.U) (𝟙 T.U)) hchart
        have h3 : (AlgSpace.ofScheme.map gT).hom.app (op T.U) (𝟙 T.U) = gT := Category.id_comp gT
        exact h1'.trans ((congrArg (src.chart.inv.hom.app (op T.U)) h3.symm).trans h2.symm) }
  let elemT' : chartInitElem src ⟶
      (NatTrans.mapElements (sliceMap T'.object).hom).obj (chartInitElem T') :=
    { hom := (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)).op
      map_val := by
        have hchart := HodgeAtoms.schemeChartToBase_iso_chart_inv src.object.V src.U
          src.chart T' (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom) rfl
        let gT' := schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
        have hnat' := congrArg (fun m => m (𝟙 src.U)) (src.chart.inv.hom.naturality gT'.op)
        have h1' : src.object.V.obj.map gT'.op (src.chart.inv.hom.app (op src.U) (𝟙 src.U)) =
            src.chart.inv.hom.app (op T'.U) gT' :=
          hnat'.symm.trans (congrArg (src.chart.inv.hom.app (op T'.U)) (Category.comp_id gT'))
        have h2 := congrArg (fun η => η.app (op T'.U) (𝟙 T'.U)) hchart
        have h3 : (AlgSpace.ofScheme.map gT').hom.app (op T'.U) (𝟙 T'.U) = gT' := Category.id_comp gT'
        exact h1'.trans ((congrArg (src.chart.inv.hom.app (op T'.U)) h3.symm).trans h2.symm) }
  have hcomp_elem :
      etaleElemHomToCoGroth src.object
          ((NatTrans.mapElements (sliceMap T.object).hom).map initArr) ≫
        etaleElemHomToCoGroth src.object elemT =
      eqToHom hobj_eq ≫ etaleElemHomToCoGroth src.object elemT' := by
    rw [← etaleElemHomToCoGroth_comp_eq]
    have hcomp_base :
        dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom ≫
          schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom) =
        schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom) :=
      dmEtaleChartMap_comp_schemeChartToBase f (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
    have helem : ∀ {j₁ j₂ : src.object.V.obj.Elements} (hj : j₁ = j₂)
        (a : chartInitElem src ⟶ j₁) (b : chartInitElem src ⟶ j₂)
        (hab : HEq a.hom.unop b.hom.unop),
        etaleElemHomToCoGroth src.object a =
          eqToHom (congrArg (etaleElemToCoGroth src.object) hj) ≫
            etaleElemHomToCoGroth src.object b := by
      intro j₁ j₂ hj a b hab
      subst hj
      have ha : a = b := by
        ext
        exact eq_of_heq hab
      subst ha
      exact (Category.id_comp _).symm
    exact helem h1 _ elemT' (heq_of_eq ((congrArg (· ≫ _) hk).trans hcomp_base))
  refine hstep1.trans ?_
  rw [hslice_eq, Category.assoc]
  exact congrArg (etaleSiteHomToCoGroth (sliceChartArrow hY src.object T'.object)
    (chartInitElem T') ≫ ·) (by
      have h2 := congrArg (eqToHom hobj_eq.symm ≫ ·) hcomp_elem
      refine h2.trans ?_
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp])

/-- Objectwise bijection for `stackFLF_chartRealizationIso`. -/
private def stackFLF_chartRealization_appEquiv {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object)) :
    let u := etaleElemToCoGroth src.object (chartInitElem src)
    ((relativeChartRestriction src.object).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M))).val.obj (op T) ≃
      (etaleModuleRealization src.object.V src.U src.chart.hom
        (M.pullback u).obj
        ((M.pullback u).obj.isQuasicoherent_of_isFiniteLocallyFree (M.pullback u).property)).val.obj
          (op T) :=
  let u := etaleElemToCoGroth src.object (chartInitElem src)
  let W := (relativeChartSiteFunctor src.object).obj T
  let gT : T.U ⟶ src.U := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
  let γ := chartTestArrow hY src T
  let hγ : 𝟙 T.U ≫ γ.base = gT := by
    rw [chartTestArrow_base, Category.id_comp, Category.id_comp]
  let isoOver : Over.mk gT ≅ Over.mk γ.base := Over.isoMk (Iso.refl T.U) hγ
  let e1 : (stackFiniteLocallyFree_toEtale M).val.obj (op W) ≃
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier W) :=
    (Equiv.ofBijective (stackFiniteLocallyFree_toEtaleSection M (op W))
      (stackFiniteLocallyFree_toEtaleSection_bijective M (op W))).symm
  let e2 : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier W) ≃
      M.carrier.val.obj (op (etaleElemToCoGroth W (chartInitElem T))) :=
    etaleSectionsEvalEquiv M ⟨W, T.U, T.chart⟩
  let toFun : (stackFiniteLocallyFree_toEtale M).val.obj (op W) →
      ULift.{u + 1, u} Γ((Scheme.Modules.pullback gT).obj (M.pullback u).obj, ⊤) := fun x =>
    ULift.up (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.hom
      (((M.pullbackIso u).hom.app (op (Over.mk γ))).hom ((e1 x).1 (chartInitElem T))))
  let invFun : ULift.{u + 1, u} Γ((Scheme.Modules.pullback gT).obj (M.pullback u).obj, ⊤) →
      (stackFiniteLocallyFree_toEtale M).val.obj (op W) := fun y =>
    e1.symm (e2.symm (((M.pullbackIso u).inv.app (op (Over.mk γ))).hom
      (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.inv y.down)))
  { toFun := toFun
    invFun := invFun
    left_inv := fun x => by
      dsimp only [toFun, invFun]
      rw [← Scheme.Modules.bigSectionsRestrict_comp, isoOver.inv_hom_id,
        Scheme.Modules.bigSectionsRestrict_id]
      have hpb : ((M.pullbackIso u).inv.app (op (Over.mk γ))).hom
          (((M.pullbackIso u).hom.app (op (Over.mk γ))).hom ((e1 x).1 (chartInitElem T))) =
          (e1 x).1 (chartInitElem T) :=
        congrArg (fun η => (η.app (op (Over.mk γ))).hom ((e1 x).1 (chartInitElem T)))
          (M.pullbackIso u).hom_inv_id
      rw [hpb]
      exact (congrArg e1.symm (e2.symm_apply_apply (e1 x))).trans (e1.symm_apply_apply x)
    right_inv := fun y => by
      dsimp only [toFun, invFun]
      apply ULift.ext
      rw [e1.apply_symm_apply]
      have he2 : (e2.symm (((M.pullbackIso u).inv.app (op (Over.mk γ))).hom
            (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.inv y.down))).1
              (chartInitElem T) =
          ((M.pullbackIso u).inv.app (op (Over.mk γ))).hom
            (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.inv y.down) :=
        e2.apply_symm_apply _
      rw [he2]
      have hpb : ((M.pullbackIso u).hom.app (op (Over.mk γ))).hom
          (((M.pullbackIso u).inv.app (op (Over.mk γ))).hom
            (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.inv y.down)) =
          Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.inv y.down :=
        congrArg (fun η => (η.app (op (Over.mk γ))).hom
          (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.inv y.down))
          (M.pullbackIso u).inv_hom_id
      rw [hpb, ← Scheme.Modules.bigSectionsRestrict_comp, isoOver.hom_inv_id,
        Scheme.Modules.bigSectionsRestrict_id] }

private theorem stackFLF_chartRealization_appEquiv_toEtaleSection {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object))
    (s : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor M.carrier ((relativeChartSiteFunctor src.object).obj T))) :
    let u := etaleElemToCoGroth src.object (chartInitElem src)
    let gT : T.U ⟶ src.U := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
    let γ := chartTestArrow hY src T
    have hγ : 𝟙 T.U ≫ γ.base = gT := by
      rw [chartTestArrow_base, Category.id_comp, Category.id_comp]
    let isoOver : Over.mk gT ≅ Over.mk γ.base := Over.isoMk (Iso.refl T.U) hγ
    stackFLF_chartRealization_appEquiv hY M src T
      (show ((relativeChartRestriction src.object).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
          (stackFiniteLocallyFree_toEtale M))).val.obj (op T) from
        stackFiniteLocallyFree_toEtaleSection M
          (op ((relativeChartSiteFunctor src.object).obj T)) s) =
      ULift.up (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.hom
        (((M.pullbackIso u).hom.app (op (Over.mk γ))).hom (s.1 (chartInitElem T)))) := by
  intro u gT γ hγ isoOver
  dsimp only [stackFLF_chartRealization_appEquiv]
  exact congrArg (fun z : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor M.carrier ((relativeChartSiteFunctor src.object).obj T)) =>
      ULift.up (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.hom
        (((M.pullbackIso u).hom.app (op (Over.mk γ))).hom (z.1 (chartInitElem T)))))
    (Equiv.symm_apply_apply
      (Equiv.ofBijective
        (stackFiniteLocallyFree_toEtaleSection M (op ((relativeChartSiteFunctor src.object).obj T)))
        (stackFiniteLocallyFree_toEtaleSection_bijective M _)) s)

private theorem stackFLF_chartRealization_app_add {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object))
    (x y : ((relativeChartRestriction src.object).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M))).val.obj (op T)) :
    stackFLF_chartRealization_appEquiv hY M src T (x + y) =
      stackFLF_chartRealization_appEquiv hY M src T x +
        stackFLF_chartRealization_appEquiv hY M src T y := by
  let W := (relativeChartSiteFunctor src.object).obj T
  let M_res := (relativeChartRestriction src.object).obj
    ((SheafOfModules.restrictScalars
      (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
      (stackFiniteLocallyFree_toEtale M))
  obtain ⟨s, hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M (op W)).2 x
  obtain ⟨t, ht⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M (op W)).2 y
  have hx : x = (show M_res.val.obj (op T) from stackFiniteLocallyFree_toEtaleSection M (op W) s) :=
    hs.symm
  have hy : y = (show M_res.val.obj (op T) from stackFiniteLocallyFree_toEtaleSection M (op W) t) :=
    ht.symm
  have hxy : x + y = (show M_res.val.obj (op T) from
      stackFiniteLocallyFree_toEtaleSection M (op W) (s + t)) :=
    (congrArg₂ (· + ·) hx hy).trans (stackFiniteLocallyFree_toEtaleSection_add M (op W) s t).symm
  rw [hxy, hx, hy,
    stackFLF_chartRealization_appEquiv_toEtaleSection,
    stackFLF_chartRealization_appEquiv_toEtaleSection,
    stackFLF_chartRealization_appEquiv_toEtaleSection]
  apply ULift.ext
  change _ = _ + _
  dsimp only
  have hs : (s + t).1 (chartInitElem T) = s.1 (chartInitElem T) + t.1 (chartInitElem T) := rfl
  rw [hs, map_add, map_add]

private theorem stackFLF_chartRealization_app_smul {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object))
    (a : ((chartRealizationStructureRingPresheaf (ofAlgSpace src.object.V).toSchPseudofunctor) ⋙
      forget₂ CommRingCat RingCat).obj (op T))
    (x : ((relativeChartRestriction src.object).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M))).val.obj (op T)) :
    stackFLF_chartRealization_appEquiv hY M src T (a • x) =
      a • stackFLF_chartRealization_appEquiv hY M src T x := by
  let W := (relativeChartSiteFunctor src.object).obj T
  let M_res := (relativeChartRestriction src.object).obj
    ((SheafOfModules.restrictScalars
      (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
      (stackFiniteLocallyFree_toEtale M))
  obtain ⟨s, hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M (op W)).2 x
  have hx : x = (show M_res.val.obj (op T) from stackFiniteLocallyFree_toEtaleSection M (op W) s) :=
    hs.symm
  have hsmul_in : a • x = (show M_res.val.obj (op T) from
      stackFiniteLocallyFree_toEtaleSection M (op W) (a • s)) := by
    rw [hx]
    have h1 := relativeChartRestriction_smul src.object
      ((SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M)) T a
      (stackFiniteLocallyFree_toEtaleSection M (op W) s)
    refine h1.trans ?_
    change (((structureSheafComparison_gen Y.toSchPseudofunctor).hom.hom.app (op W))
      (((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op W)) a)) •
      stackFiniteLocallyFree_toEtaleSection M (op W) s = _
    rw [structureSheafComparison_gen_toSheafify]
    exact (stackFiniteLocallyFree_toEtaleSection_smul M (op W) a s).symm
  rw [hsmul_in, hx,
    stackFLF_chartRealization_appEquiv_toEtaleSection,
    stackFLF_chartRealization_appEquiv_toEtaleSection]
  apply ULift.ext
  rw [HodgeAtoms.etaleModuleRealization_smul_down]
  have ha_eval : representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a) =
      etaleGlobalEval W (chartInitElem T) a :=
    (representedGlobalSectionsEvaluation_apply T.U (globalFunctionsMap T.chart.inv.hom a)).trans
      (globalFunctionsMap_apply_val T.chart.inv.hom a
        (Functor.elementsMk (yoneda.obj T.U) (op T.U) (𝟙 T.U)))
  rw [ha_eval]
  have htop_id : ((Over.isoMk (Iso.refl T.U) (by
      change 𝟙 T.U ≫ (chartTestArrow hY src T).base = _
      rw [chartTestArrow_base, Category.id_comp, Category.id_comp]; rfl) :
      Over.mk (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)) ≅
      Over.mk (chartTestArrow hY src T).base).hom.left.appTop.hom)
        (etaleGlobalEval W (chartInitElem T) a) =
      etaleGlobalEval W (chartInitElem T) a := by
    change (Scheme.Hom.appTop (𝟙 T.U)).hom _ = _
    simp [Scheme.Hom.appTop]
  dsimp only
  refine (congrArg (Scheme.Modules.bigSectionsRestrict
      (M.pullback (etaleElemToCoGroth src.object (chartInitElem src))).obj _)
    (map_smul (((M.pullbackIso (etaleElemToCoGroth src.object (chartInitElem src))).hom.app
        (op (Over.mk (chartTestArrow hY src T)))).hom)
      (etaleGlobalEval W (chartInitElem T) a)
      (show M.carrier.val.obj (op (etaleElemToCoGroth W (chartInitElem T))) from
        s.1 (chartInitElem T)))).trans ?_
  rw [map_smulₛₗ]
  exact congrArg (· • _) htop_id

private theorem stackFLF_chartRealization_app_nat {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    {T' T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object)}
    (f : T' ⟶ T)
    (x : ((relativeChartRestriction src.object).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M))).val.obj (op T)) :
    stackFLF_chartRealization_appEquiv hY M src T'
        (((relativeChartRestriction src.object).obj
          ((SheafOfModules.restrictScalars
            (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
            (stackFiniteLocallyFree_toEtale M))).val.map f.op x) =
      (etaleModuleRealization src.object.V src.U src.chart.hom
        (M.pullback (etaleElemToCoGroth src.object (chartInitElem src))).obj
        ((M.pullback _).obj.isQuasicoherent_of_isFiniteLocallyFree (M.pullback _).property)).val.map
          f.op (stackFLF_chartRealization_appEquiv hY M src T x) := by
  let u := etaleElemToCoGroth src.object (chartInitElem src)
  let W := (relativeChartSiteFunctor src.object).obj T
  let W' := (relativeChartSiteFunctor src.object).obj T'
  let f_stack : W' ⟶ W := (relativeChartSiteFunctor src.object).map f
  let M_res := (relativeChartRestriction src.object).obj
    ((SheafOfModules.restrictScalars
      (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
      (stackFiniteLocallyFree_toEtale M))
  obtain ⟨s, hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective M (op W)).2 x
  have hx : x = (show M_res.val.obj (op T) from stackFiniteLocallyFree_toEtaleSection M (op W) s) :=
    hs.symm
  have hres_sec : M_res.val.map f.op x = (show M_res.val.obj (op T') from
      stackFiniteLocallyFree_toEtaleSection M (op W')
        ((stackFiniteLocallyFree_etalePresheaf M.carrier).map f_stack.op s)) := by
    rw [hx]
    exact (stackFiniteLocallyFree_toEtaleSection_naturality M f_stack.op s).symm
  rw [hres_sec, hx,
    stackFLF_chartRealization_appEquiv_toEtaleSection,
    stackFLF_chartRealization_appEquiv_toEtaleSection]
  apply ULift.ext
  rw [HodgeAtoms.etaleModuleRealization_map_down_eq]
  let initArr : chartInitElem T ⟶ (NatTrans.mapElements f.hom.φ.hom).obj (chartInitElem T') :=
    chartInitArrow T ((NatTrans.mapElements f.hom.φ.hom).obj (chartInitElem T'))
  let δ : etaleElemToCoGroth W' (chartInitElem T') ⟶ etaleElemToCoGroth W (chartInitElem T) :=
    etaleSiteHomToCoGroth f_stack (chartInitElem T') ≫ etaleElemHomToCoGroth W initArr
  have hδ := chartTestArrow_comp hY src f
  have hsec_eq : ((stackFiniteLocallyFree_etalePresheaf M.carrier).map f_stack.op s).1
        (chartInitElem T') =
      M.carrier.val.presheaf.map δ.op (s.1 (chartInitElem T)) := by
    change M.carrier.val.presheaf.map (etaleSiteHomToCoGroth f_stack (chartInitElem T')).op
        (s.1 ((NatTrans.mapElements f_stack.φ.hom).obj (chartInitElem T'))) = _
    have hs' := s.2 initArr
    change M.carrier.val.presheaf.map (etaleElemHomToCoGroth W initArr).op
        (s.1 (chartInitElem T)) =
      s.1 ((NatTrans.mapElements f_stack.φ.hom).obj (chartInitElem T')) at hs'
    rw [← hs']
    dsimp only [δ]
    rw [op_comp]
    exact (ConcreteCategory.congr_hom (M.carrier.val.presheaf.map_comp _ _) _).symm
  rw [hsec_eq]
  let δOver : Over.mk (chartTestArrow hY src T') ⟶ Over.mk (chartTestArrow hY src T) :=
    Over.homMk δ hδ.2
  have hnat_pb := PresheafOfModules.naturality_apply (M.pullbackIso u).hom δOver.op
    (s.1 (chartInitElem T))
  dsimp only
  refine (congrArg (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj
      (Over.isoMk (Iso.refl T'.U) (by
        change 𝟙 T'.U ≫ (chartTestArrow hY src T').base = _
        rw [chartTestArrow_base, Category.id_comp, Category.id_comp]; rfl) :
        Over.mk (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)) ≅
        Over.mk (chartTestArrow hY src T').base).hom) hnat_pb).trans ?_
  change Scheme.Modules.bigSectionsRestrict (M.pullback u).obj _
      (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj _ _) =
    Scheme.Modules.bigSectionsRestrict (M.pullback u).obj _
      (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj _ _)
  rw [← Scheme.Modules.bigSectionsRestrict_comp, ← Scheme.Modules.bigSectionsRestrict_comp]
  have hmor :
      ((Over.isoMk (Iso.refl T'.U) (by
        change 𝟙 T'.U ≫ (chartTestArrow hY src T').base = _
        rw [chartTestArrow_base, Category.id_comp, Category.id_comp]; rfl) :
        Over.mk (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)) ≅
        Over.mk (chartTestArrow hY src T').base).hom ≫
        (Over.post (Pseudofunctor.CoGrothendieck.forget Y.toSchPseudofunctor)).map δOver :
        Over.mk (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)) ⟶
          Over.mk (chartTestArrow hY src T).base) =
      Over.homMk
        (U := Over.mk (schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)))
        (V := Over.mk (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)))
        (dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom)
        (dmEtaleChartMap_comp_schemeChartToBase f _) ≫
      (Over.isoMk (Iso.refl T.U) (by
        change 𝟙 T.U ≫ (chartTestArrow hY src T).base = _
        rw [chartTestArrow_base, Category.id_comp, Category.id_comp]; rfl) :
        Over.mk (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)) ≅
        Over.mk (chartTestArrow hY src T).base).hom := by
    apply Over.OverMorphism.ext
    change 𝟙 T'.U ≫ δ.base =
      dmEtaleChartMap (Z := ofAlgSpace src.object.V) (W := T) (W' := T') f.hom ≫ 𝟙 T.U
    rw [hδ.1, Category.id_comp, Category.id_comp, Category.comp_id]
  exact congrArg (fun k => Scheme.Modules.bigSectionsRestrict (M.pullback u).obj k
    (((M.pullbackIso u).hom.app (op (Over.mk (chartTestArrow hY src T)))).hom
      (s.1 (chartInitElem T)))) hmor

/-- Restricting `stackFiniteLocallyFree_toEtale M` to the small étale site of an étale scheme
chart `src` of a Deligne–Mumford stack `Y` recovers the étale module realization of `M.pullback u`,
where `u` is the base point of `src`. -/
def stackFLF_chartRealizationIso {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (M : StackFiniteLocallyFreeModule Y) (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
    let u := etaleElemToCoGroth src.object
      (Functor.elementsMk src.object.V.obj (op src.U) (src.chart.inv.hom.app (op src.U) (𝟙 src.U)))
    (relativeChartRestriction src.object).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
        (stackFiniteLocallyFree_toEtale M)) ≅
      etaleModuleRealization src.object.V src.U src.chart.hom
        (M.pullback u).obj
        ((M.pullback u).obj.isQuasicoherent_of_isFiniteLocallyFree (M.pullback u).property) :=
  let u := etaleElemToCoGroth src.object
    (Functor.elementsMk src.object.V.obj (op src.U) (src.chart.inv.hom.app (op src.U) (𝟙 src.U)))
  let R := (chartRealizationStructureRingPresheaf (ofAlgSpace src.object.V).toSchPseudofunctor ⋙
    forget₂ CommRingCat RingCat)
  let F_lhs := (relativeChartRestriction src.object).obj
    ((SheafOfModules.restrictScalars
      (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
      (stackFiniteLocallyFree_toEtale M))
  let F_rhs := etaleModuleRealization src.object.V src.U src.chart.hom
    (M.pullback u).obj
    ((M.pullback u).obj.isQuasicoherent_of_isFiniteLocallyFree (M.pullback u).property)
  let appIso : ∀ T, F_lhs.val.obj T ≅ F_rhs.val.obj T := fun T =>
    LinearEquiv.toModuleIso (R := R.obj T) (X₁ := F_lhs.val.obj T) (X₂ := F_rhs.val.obj T)
      { toEquiv := stackFLF_chartRealization_appEquiv hY M src T.unop
        map_add' := stackFLF_chartRealization_app_add hY M src T.unop
        map_smul' := stackFLF_chartRealization_app_smul hY M src T.unop }
  let presheafIso : F_lhs.val ≅ F_rhs.val :=
    PresheafOfModules.isoMk appIso fun {_ _} f => by
      ext x
      exact stackFLF_chartRealization_app_nat hY M src f.unop x
  { hom := ⟨presheafIso.hom⟩
    inv := ⟨presheafIso.inv⟩
    hom_inv_id := SheafOfModules.hom_ext presheafIso.hom_inv_id
    inv_hom_id := SheafOfModules.hom_ext presheafIso.inv_hom_id }

/-- Explicit evaluation of `stackFLF_chartRealizationIso` on a compatible section over an étale
chart `T` over `src`, in terms of `M.pullbackIso` along `chartTestArrow`. -/
theorem stackFLF_chartRealizationIso_hom_toEtaleSection {Y : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y) (M : StackFiniteLocallyFreeModule Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object))
    (s : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor M.carrier ((relativeChartSiteFunctor src.object).obj T))) :
    let u := etaleElemToCoGroth src.object
      (Functor.elementsMk src.object.V.obj (op src.U) (src.chart.inv.hom.app (op src.U) (𝟙 src.U)))
    let gT : T.U ⟶ src.U := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
    let γ := chartTestArrow hY src T
    have hγ : 𝟙 T.U ≫ γ.base = gT := by
      rw [chartTestArrow_base, Category.id_comp, Category.id_comp]
    let isoOver : Over.mk gT ≅ Over.mk γ.base := Over.isoMk (Iso.refl T.U) hγ
    (stackFLF_chartRealizationIso hY M src).hom.val.app (op T)
      (show ((relativeChartRestriction src.object).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison_gen Y.toSchPseudofunctor).hom).obj
          (stackFiniteLocallyFree_toEtale M))).val.obj (op T) from
        stackFiniteLocallyFree_toEtaleSection M (op ((relativeChartSiteFunctor src.object).obj T))
          s) =
      ULift.up (Scheme.Modules.bigSectionsRestrict (M.pullback u).obj isoOver.hom
        (((M.pullbackIso u).hom.app (op (Over.mk γ))).hom
          (s.1 (Functor.elementsMk T.object.V.obj (op T.U)
            (T.chart.inv.hom.app (op T.U) (𝟙 T.U)))))) := by
  exact stackFLF_chartRealization_appEquiv_toEtaleSection hY M src T s

end HodgeAtoms.Stack

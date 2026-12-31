module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_comp_iso_of_point_iso

import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack (twoFiberProduct)
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option quotPrecheck false
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

set_option backward.isDefEq.respectTransparency false in
/-- Choose the point of the two-fibre product from the centre cell. An
isomorphism to a lifted point then gives the comparison on every test. -/
theorem coneSpecialization_pairCell {S : StackInGroupoids.{0}} {P Q V : Scheme.{0}}
    (L : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (A : (schemeStack Q).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (x : V ⟶ P) (y : V ⟶ Q) (c : sm(x) ≫ L ≅ sm(y) ≫ A) :
    ∃ e : (L.app ⟨op V⟩).toFunctor.obj (schemePt x) ≅ (A.app ⟨op V⟩).toFunctor.obj (schemePt y),
    let z : (twoFiberProduct.{1,0} L A).obj ⟨op V⟩ := ⟨schemePt x,schemePt y,e⟩
    ∀ {D Y : Scheme.{0}} (s : D ⟶ P) (h : D ⟶ Q) (cD : sm(s) ≫ L ≅ sm(h) ≫ A)
      (q : Y ⟶ V) (w : Y ⟶ D),
      Nonempty ((twoFiberProduct.map.{1,0} L A q.op).obj z ≅
        ((twoFiberProduct.lift.{1,0} L A sm(s) sm(h) cD).app ⟨op Y⟩).toFunctor.obj (schemePt w)) →
    ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (m : (schemeStack Y).toSchPseudofunctor.obj T)
      (a : (sm(x).app T).toFunctor.obj ((sm(q).app T).toFunctor.obj m) ⟶
        (sm(s).app T).toFunctor.obj ((sm(w).app T).toFunctor.obj m))
      (b : (sm(y).app T).toFunctor.obj ((sm(q).app T).toFunctor.obj m) ⟶
        (sm(h).app T).toFunctor.obj ((sm(w).app T).toFunctor.obj m)),
      (L.app T).toFunctor.map a ≫ (cD.hom.as.app T).toNatTrans.app ((sm(w).app T).toFunctor.obj m) =
        (c.hom.as.app T).toNatTrans.app ((sm(q).app T).toFunctor.obj m) ≫ (A.app T).toFunctor.map b := by
  let H : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack L A) :=
    twoFiberProduct.lift.{1,0} L A sm(x) sm(y) c
  let z₀ := (H.app ⟨op V⟩).toFunctor.obj (schemePt (𝟙 V))
  have aux : ∀ t : (twoFiberProduct.{1,0} L A).obj ⟨op V⟩,
      t.fst = schemePt x → t.snd = schemePt y →
      ∃ e, t = (⟨schemePt x, schemePt y, e⟩ : (twoFiberProduct.{1,0} L A).obj ⟨op V⟩) := by
    rintro ⟨a,b,e⟩ ha hb
    change a = _ at ha
    change b = _ at hb
    subst a b
    exact ⟨e,rfl⟩
  obtain ⟨e,he⟩ := aux z₀ (by
    change (sm(x).app ⟨op V⟩).toFunctor.obj (schemePt (𝟙 V)) = _
    rw [schemeStackMap_obj_schemePt,Category.id_comp]) (by
    change (sm(y).app ⟨op V⟩).toFunctor.obj (schemePt (𝟙 V)) = _
    rw [schemeStackMap_obj_schemePt,Category.id_comp])
  refine ⟨e,?_⟩
  intro z D Y s h cD q w hi T m a b
  let K : StackInGroupoids.Hom (schemeStack D) (twoFibreProductStack L A) :=
    twoFiberProduct.lift.{1,0} L A sm(s) sm(h) cD
  have hz : z₀ = z := he
  rw [← hz] at hi
  obtain ⟨i⟩ := hi
  have hv : ((schemeStack V).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj (schemePt (𝟙 V)) =
      schemePt q := by rw [schemePt_map,Category.comp_id]; rfl
  let j := (H.app ⟨op Y⟩).toFunctor.mapIso (eqToIso hv.symm) ≪≫
    (Cat.Hom.toNatIso (H.naturality q.op.toLoc)).app (schemePt (𝟙 V)) ≪≫ i
  rw [schemePt_eq_mk q, schemePt_eq_mk w] at j
  obtain ⟨d,_⟩ := schemeStackMap_comp_iso_of_point_iso H K q w j
  let v := (d.hom.as.app T).toNatTrans.app m
  have h₁ : v.fst = a := Discrete.hom_eq (X := ((sm(x).app T).toFunctor.obj
    ((sm(q).app T).toFunctor.obj m)).down) (Y := ((sm(s).app T).toFunctor.obj
      ((sm(w).app T).toFunctor.obj m)).down)
  have h₂ : v.snd = b := Discrete.hom_eq (X := ((sm(y).app T).toFunctor.obj
    ((sm(q).app T).toFunctor.obj m)).down) (Y := ((sm(h).app T).toFunctor.obj
      ((sm(w).app T).toFunctor.obj m)).down)
  subst a b
  exact v.w

end HodgeAtoms.Stack

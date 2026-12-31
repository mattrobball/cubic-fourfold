module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.gamma
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.pair.api

import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

theorem stableMapInducedYPoint_closed
    {S Y : Scheme.{u}} (y : Y ⟶ S) {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    {T : Over S} (g : StackOver.Hom (schemeOverStack T) moduli)
    (model : StableMapCurveModel y p q F T g)
    {T' : Scheme.{u}} (i : T.left ⟶ T')
    (h' : StackInGroupoids.Hom (schemeStack T') B)
    (γ : Cell(schemeStack T.left, B; g.left.vcomp p, (schemeStackMap i).vcomp h'))
    (R' : SpaceRep q h') :
    let X' : AlgSpace.{u} := ⟨R'.space, R'.isAlgebraicSpace⟩
    let π' : X' ⟶ AlgSpace.ofScheme.obj T' := ObjectProperty.homMk R'.toBase
    let r' : StackInGroupoids.Hom (ofAlgSpace X') (twoFibreProductStack q h') :=
      R'.bicategoricalEquivalence.hom
    let eπ' : Cell(ofAlgSpace X', schemeStack T';
        r'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h'), algebraicSpaceStackMap π') :=
      R'.bicategoricalEquivalenceToBase
    let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    ∀ (j : model.X ⟶ X') (sq : IsPullback j model.π π' (AlgSpace.ofScheme.map i))
      (eC : Cell(ofAlgSpace model.X, C;
        ((algebraicSpaceStackMap j).vcomp r').vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h'),
        model.r.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g.left).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q)))),
      isGammaCoherentLiftSquare p q i g.left h' γ j model.π π' sq
        model.r r' model.eπ eπ' eC →
    let L := twoFibreProductLift.{u, u + 1, u, u + 1} p h' g.left (schemeStackMap i) γ
    let idT : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨𝟙 T.left⟩⟩
    let x := (L.app ⟨op T.left⟩).toFunctor.obj idT
    let a := (g.left.app ⟨op T.left⟩).toFunctor.obj idT
    let c : x.snd ≅ (⟨⟨i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T.left⟩) :=
      eqToIso (congrArg (fun f : T.left ⟶ T' => ULift.up (Discrete.mk f)) (Category.id_comp i))
    let ε := x.iso ≪≫ (h'.app ⟨op T.left⟩).toFunctor.mapIso c
    ∀ (W : Scheme.{u}) (s : model.X.obj.obj (op W))
      (w : W ⟶ T.left) (hw : model.π.hom.app (op W) s = w)
      (hz : ((R'.equiv (op W)).obj ⟨⟨j.hom.app (op W) s⟩⟩).snd =
        (⟨⟨w ≫ i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T.left i a ε R' W w (j.hom.app (op W) s) hz).down.as =
        model.f.hom.app (op W) s := by
  intro X' π' r' eπ' πU j sq eC hg L idT x a c ε W s w hw hz
  let t := (⟨op W⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
  let s₀ := ULift.up.{u+1} (Discrete.mk s)
  let v := (model.r.app t).toFunctor.obj s₀
  let z := (r'.app t).toFunctor.obj ⟨⟨j.hom.app (op W) s⟩⟩
  obtain ⟨e, ⟨l⟩⟩ := isGammaCoherentLiftSquare_point p q i g.left h' γ j model.π π' sq
    model.r r' model.eπ eπ' eC hg W s
  let y₀ : TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p h' (op T.left) := ⟨a, ⟨⟨i⟩⟩, ε⟩
  let b : y₀ ⟶ x := by
    refine ⟨𝟙 _, c.inv, ?_⟩
    change (p.app ⟨op T.left⟩).toFunctor.map (𝟙 x.fst) ≫ x.iso.hom =
      (x.iso.hom ≫ (h'.app ⟨op T.left⟩).toFunctor.map c.hom) ≫
        (h'.app ⟨op T.left⟩).toFunctor.map c.inv
    let d := (h'.app ⟨op T.left⟩).toFunctor.mapIso c
    change (p.app ⟨op T.left⟩).toFunctor.map (𝟙 x.fst) ≫ x.iso.hom =
      (x.iso.hom ≫ d.hom) ≫ d.inv
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  have hw' : ((schemeStack T.left).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj idT =
      v.snd := by
    apply ULift.ext
    apply Discrete.ext
    exact (Category.comp_id w).trans (hw.symm.trans
      (Discrete.eq_of_hom ((model.eπ.inv.as.app t).toNatTrans.app s₀)))
  let m := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p h' w.op).map b ≫
    (L.naturality w.op.toLoc).inv.toNatTrans.app idT ≫
    (L.app t).toFunctor.map (eqToHom hw')
  let n := eqToHom (R'.bicategoricalEquivalence_hom_app_obj (op W) ⟨⟨j.hom.app (op W) s⟩⟩).symm
  obtain ⟨u⟩ := twoFibrePair_hom (p.app t).toFunctor (q.app t).toFunctor
    (h'.app t).toFunctor m n (eqToIso hz.symm) e (HodgeAtoms.schemeStack_hom_subsingleton (S := T') ⟨op W⟩ _ _)
  have hev := stableMapInducedYPoint_eq_pair p q F h' T.left i a ε R' W w (j.hom.app (op W) s) hz
  refine (congrArg (fun b : (schemeStack Y).toSchPseudofunctor.obj t => b.down.as) hev).trans ?_
  exact (Discrete.eq_of_hom ((F.app t).toFunctor.map (u ≫ l))).trans
    (Discrete.eq_of_hom ((model.ef.hom.as.app t).toNatTrans.app s₀))

end HodgeAtoms.Stack

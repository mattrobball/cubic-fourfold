module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.equiv
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift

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

theorem stableMapCurveModel_evaluate
    {S Y : Scheme.{u}} (y : Y ⟶ S) {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (eF : Cell(twoFibreProductStack p q, schemeStack S; F.vcomp (schemeStackMap y),
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q).vcomp h))
    (ho : stableMapUniversalOpenProperty y p q h F)
    {T : Over S} (g : StackOver.Hom (schemeOverStack T) moduli)
    (model : StableMapCurveModel y p q F T g)
    {T' : Scheme.{u}} (i : T.left ⟶ T')
    (h' : StackInGroupoids.Hom (schemeStack T') B)
    (γ : Cell(schemeStack T.left, B; g.left.vcomp p, (schemeStackMap i).vcomp h'))
    (hi : Function.Surjective i)
    (hp : (p.app ⟨op T.left⟩).toFunctor.Faithful)
    (v' : T' ⟶ S)
    (hv' : Cell(twoFibreProductStack q h', schemeStack S;
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h').vcomp (schemeStackMap v'),
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h').vcomp h))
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
    let L₀ := squareZeroLiftCategory i p
      ((g.left.app ⟨op T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T.left))))
      ((h'.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g.left h' γ)
    ∃ E : isomorphismClasses.obj L₀ ≃
      {k : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = π' ≫ AlgSpace.ofScheme.map v'},
    let π := CategoricalPullback.π₂ (p.app ⟨op T.left⟩).toFunctor
      (B.toSchPseudofunctor.map i.op.toLoc).toFunctor
    ∀ (u : L₀.α) (W : Scheme.{u}) (w : W ⟶ T') (z : R'.space.obj (op W))
      (hz : ((R'.equiv (op W)).obj ⟨⟨z⟩⟩).snd =
        (⟨⟨w ≫ 𝟙 T'⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op W⟩)),
      (stableMapInducedYPoint p q F h' T' (𝟙 T') u.fst (π.mapIso u.iso) R' W w z hz).down.as =
        (E (Quotient.mk (isIsomorphicSetoid L₀.α) u)).val.hom.app (op W) z := by
  intro X' π' r' eπ' πU j sq eC hg
  let L := twoFibreProductLift.{u, u + 1, u, u + 1} p h' g.left (schemeStackMap i) γ
  let idT : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨𝟙 T.left⟩⟩
  let x := (L.app ⟨op T.left⟩).toFunctor.obj idT
  let a := (g.left.app ⟨op T.left⟩).toFunctor.obj idT
  let c : x.snd ≅ (⟨⟨i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T.left⟩) :=
      eqToIso (congrArg (fun f : T.left ⟶ T' => ULift.up (Discrete.mk f)) (Category.id_comp i))
  let ε := x.iso ≪≫ (h'.app ⟨op T.left⟩).toFunctor.mapIso c
  let I : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ⟨⟨𝟙 T'⟩⟩
  let c₁ : ((schemeStack T').toSchPseudofunctor.map i.op.toLoc).toFunctor.obj I ≅
        (⟨⟨i⟩⟩ : (schemeStack T').toSchPseudofunctor.obj ⟨op T.left⟩) :=
      eqToIso (congrArg (fun f : T.left ⟶ T' => ULift.up (Discrete.mk f)) (Category.comp_id i))
  let δ := (h'.app ⟨op T.left⟩).toFunctor.mapIso c₁.symm ≪≫
      (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app I
  have hγ : squareZeroFibreComparison i p g.left h' γ = ε ≪≫ δ := by
    let H := (h'.app ⟨op T.left⟩).toFunctor
    have he : squareZeroFibreComparison i p g.left h' γ =
        x.iso ≪≫ H.mapIso (c ≪≫ c₁.symm) ≪≫ (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app I := by
      let e₀ : x.snd ≅ ((schemeStack T').toSchPseudofunctor.map i.op.toLoc).toFunctor.obj I :=
        eqToIso (congrArg (fun f : T.left ⟶ T' => ULift.up (Discrete.mk f))
          ((Category.id_comp i).trans (Category.comp_id i).symm))
      have he₀ : e₀ = c ≪≫ c₁.symm := by
        apply Iso.ext
        exact HodgeAtoms.schemeStack_hom_subsingleton (S := T') ⟨op T.left⟩ _ _
      rw [← he₀]
      have hc : (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨op T.left⟩)).app idT =
          x.iso := by
        apply Iso.ext
        exact congrArg (fun m => m.toNatTrans.app idT)
          (Pseudofunctor.StrongTrans.isoApp_hom γ ⟨op T.left⟩)
      exact congrArg (fun u => u ≪≫ H.mapIso e₀ ≪≫
        (Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app I) hc
    erw [he, H.mapIso_trans c c₁.symm, Iso.trans_assoc]
    exact (Iso.trans_assoc x.iso (H.mapIso c) δ).symm
  let P := fun k : R'.space ⟶ yoneda.obj Y => j.hom ≫ k = model.f.hom
  have hr := stableMapCurveModel_reduction y p q F g model i h' γ R' j sq eC hg
  obtain ⟨E, hE⟩ := squareZeroLiftClasses_equiv_maps y p q h F eF ho i hi hp h' v' hv' R' a ε P hr
  rw [hγ]
  let K := {k : R'.space ⟶ yoneda.obj Y // P k ∧ k ≫ yoneda.map y = R'.toBase ≫ yoneda.map v'}
  let K' := {k : X' ⟶ AlgSpace.ofScheme.obj Y //
    j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = π' ≫ AlgSpace.ofScheme.map v'}
  let J : K ≃ K' := {
    toFun := fun k => ⟨ObjectProperty.homMk k.val, AlgSpace.toPresheaf.map_injective k.property.1,
      AlgSpace.toPresheaf.map_injective k.property.2⟩
    invFun := fun k => ⟨k.val.hom, congrArg (fun m => m.hom) k.property.1,
      congrArg (fun m => m.hom) k.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact ⟨E.trans J, hE⟩

end HodgeAtoms.Stack

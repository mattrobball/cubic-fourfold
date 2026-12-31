module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.construction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.fixedSourceGlobalLiftTorsorActionLaw.fixedSourceGlobalLiftTorsor_exists
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option backward.isDefEq.respectTransparency false in
/-- Extend the closed curve model to a flat model over the thickening, with a
cartesian comparison over the specified cell and the action on global lifts. -/
theorem stableMapCurveModel_liftSquare
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g) :
    ∃ R' : SpaceRep q t.h',
      HoldsViaSome @Flat R'.toBase ∧
      let X' : AlgSpace.{u} := ⟨R'.space, R'.isAlgebraicSpace⟩
      let π' : X' ⟶ AlgSpace.ofScheme.obj t.T' := ObjectProperty.homMk R'.toBase
      let r' : StackInGroupoids.Hom (ofAlgSpace X') (twoFibreProductStack q t.h') :=
        R'.bicategoricalEquivalence.hom
      let eπ' : Cell(ofAlgSpace X', schemeStack t.T';
          r'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t.h'), algebraicSpaceStackMap π') :=
        R'.bicategoricalEquivalenceToBase
      let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
      ∃ (j : model.X ⟶ X') (sq : IsPullback j model.π π' (AlgSpace.ofScheme.map t.i))
        (eC : Cell(ofAlgSpace model.X, C;
          ((algebraicSpaceStackMap j).vcomp r').vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t.h'),
          model.r.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q)))),
        isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ j model.π π' sq
          model.r r' model.eπ eπ' eC ∧
        let Lift := {k : X' ⟶ AlgSpace.ofScheme.obj Y //
          j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = π' ≫ AlgSpace.ofScheme.map t.b'}
        let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
        ∀ _ : Nonempty Lift,
          ∃ torsor : AddTorsor (Sheaf.H ((SheafOfModules.toSheaf
            (⟨_, chartRealizationStructureRingPresheaf_isSheaf model.X⟩ :
              Sheaf (schemeObjectSite (ofAlgSpace model.X).toSchPseudofunctor) RingCat)).obj
            (fixedSourceChartCoefficientModule t.i t.b' y model.X model.π model.f hf)) 0) Lift,
            fixedSourceGlobalLiftTorsorActionLaw t.i t.hi t.b' y j model.π π' sq model.f hf torsor := by
  obtain ⟨R', hflat⟩ := ((isRepresentableWith_iff q).mp hq).2.2 t.T' t.h'
  refine ⟨R', hflat, ?_⟩
  intro X' π' r' eπ' πU
  have hr : ∃ er : Bicategory.Equivalence (ofAlgSpace model.X).toSchPseudofunctor
      (twoFibreProductStack πU t.g.left).toSchPseudofunctor, model.r = er.hom := by
    rcases model with ⟨R, X, rfl, π, hπ, proper, f, hf, r, hr, eπ, ef⟩
    exact ⟨R.bicategoricalEquivalence, hr⟩
  obtain ⟨er, her⟩ := hr
  obtain ⟨j, sq, eC, hγ⟩ := exists_gammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ
    model.π π' model.r r' model.eπ eπ' er R'.bicategoricalEquivalence her rfl
  refine ⟨j, sq, eC, hγ, ?_⟩
  intro Lift hf hne
  exact exists_fixedSourceGlobalLiftTorsor t.i t.hi t.b' y j model.π π' sq
    model.proper hflat model.f hf hne

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.construction.model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.evaluate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option backward.isDefEq.respectTransparency false in
theorem stableMapLiftWitness_of_coefficient
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : DifferentialStackModules (schemeStack Y))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (eF : Cell(twoFibreProductStack p q, schemeStack S; F.vcomp (schemeStackMap y),
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q).vcomp h))
    (eb : Cell(C, schemeStack S; q.vcomp b, h))
    (ho : stableMapUniversalOpenProperty y p q h F)
    (hp : (p.app ⟨op t.T.left⟩).toFunctor.Faithful)
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (coeff :
      let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
      dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM t.T.left)
        (dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left) model.X model.r TY (comparisonIdeal t.i) ≅
      fixedSourceChartCoefficientModule t.i t.b' y model.X model.π model.f
        (model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm))) :
    ∃ w : StableMapLiftWitness y p q b F hM hU TY t model,
      w.coeffModule = coeff ∧
      isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq
        model.r w.r' model.eπ w.eπ' w.eC ∧
      stableMapEvaluateFormula y p q b F hM hU TY t model w := by
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t.h'
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t.h'
  let hv : Cell(twoFibreProductStack q t.h', schemeStack S;
      snd.vcomp (schemeStackMap t.b'), fst.vcomp h) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) snd t.hb'.symm ≪≫
    (Pseudofunctor.StrongTrans.associator snd t.h' b).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (twoFibreProductComm.{u, u + 1} q t.h').symm b ≪≫
    Pseudofunctor.StrongTrans.associator fst q b ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) fst eb
  have hi := t.hi
  letI : AlgebraicGeometry.IsClosedImmersion t.i := hi.1
  letI : AlgebraicGeometry.Surjective t.i := HodgeAtoms.surjective_of_isNilpotent_ker t.i ⟨2, hi.2⟩
  obtain ⟨R', hflat, j, sq, eC, hg, ht⟩ := stableMapCurveModel_liftSquare y p q b F hq t model
  obtain ⟨E, hE⟩ := stableMapCurveModel_evaluate y p q h F eF ho t.g model t.i t.h' t.γ
    (AlgebraicGeometry.Surjective.surj (f := t.i)) hp t.b' hv R' j sq eC hg
  let w : StableMapLiftWitness y p q b F hM hU TY t model :=
    { hJ := comparisonIdeal_isQuasicoherent_of_affine t.i t.hi
      R' := R'
      X' := ⟨R'.space, R'.isAlgebraicSpace⟩
      hX' := rfl
      j := j
      π' := ObjectProperty.homMk R'.toBase
      hπ' := rfl
      sq := sq
      flat := hflat
      r' := R'.bicategoricalEquivalence.hom
      hr' := rfl
      eπ' := R'.bicategoricalEquivalenceToBase
      eC := eC
      coeffModule := coeff
      evaluate := E
      liftTorsor := fun hne => (ht hne).choose
      liftTorsorAction := fun hne => (ht hne).choose_spec }
  refine ⟨w, rfl, hg, ?_⟩
  unfold stableMapEvaluateFormula
  intro L a V z tv wx v restrictM restrictB idT' η ept cell point
  have hz : ((R'.equiv (op V)).obj ⟨⟨z⟩⟩).snd =
      (⟨⟨v ≫ 𝟙 t.T'⟩⟩ : (schemeStack t.T').toSchPseudofunctor.obj tv) := by
    rw [Category.comp_id]
    rfl
  have hv' := hE a V v z hz
  exact ULift.ext (Discrete.ext hv')

end HodgeAtoms.Stack

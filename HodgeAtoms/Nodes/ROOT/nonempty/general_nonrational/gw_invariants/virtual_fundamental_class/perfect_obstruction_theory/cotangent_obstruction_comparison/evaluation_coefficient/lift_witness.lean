module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_universal_open_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.api
/-!
# Lift witnesses with the pointwise geometric laws
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A closed-fibre curve model over an affine base has a lift witness satisfying the three
pointwise geometric laws. -/
theorem stableMapLiftWitness_of_square
    {R : CommRingCat.{u}} {Y : Scheme.{u}} (y : Y ⟶ Spec R) [Smooth y]
    {moduli : StackOver (Spec R)} {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec R)))
    (h : StackInGroupoids.Hom C (schemeStack (Spec R)))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (t : SquareZeroLiftingTest p b) (model : StableMapCurveModel y p q F t.T t.g)
    (eF : Cell(twoFibreProductStack p q, schemeStack (Spec R); F.vcomp (schemeStackMap y),
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q).vcomp h))
    (eb : Cell(C, schemeStack (Spec R); q.vcomp b, h))
    (ho : stableMapUniversalOpenProperty y p q h F)
    (hp : (p.app ⟨op t.T.left⟩).toFunctor.Faithful)
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q) :
    let TY := (ihom (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
      (SDM (Spec R)) (SDM Y)).structureMap).1).obj (𝟙_ (Modules (schemeStack Y)))
    let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    ∃ w : StableMapLiftWitness y p q b F hM hU TY t model,
      isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq
        model.r w.r' model.eπ w.eπ' w.eC ∧
      isEvaluationCoefficientIso y t.i t.b'
        (dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left)
        model.X model.π model.f
        (model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm))
        model.r model.ef model.eπ (eqToIso rfl ≪≫ w.coeffModule) ∧
      stableMapEvaluateFormula y p q b F hM hU TY t model w := by
  intro TY πU
  obtain ⟨coeff, hcoeff⟩ := exists_evaluationCoefficientIso y t.i t.hi t.b'
    (dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left))
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left)
    model.X model.π model.f
    (model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm))
    model.r model.ef model.eπ
  obtain ⟨w, hw, hγ, he⟩ := stableMapLiftWitness_of_coefficient y p q b h F hM hU TY t model
    eF eb ho hp hq coeff
  refine ⟨w, hγ, ?_, he⟩
  rw [hw, eqToIso_refl, Iso.refl_trans]
  exact hcoeff

end HodgeAtoms.Stack

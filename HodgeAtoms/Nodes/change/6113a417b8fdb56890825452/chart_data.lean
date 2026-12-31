module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing

universe u

namespace HodgeAtoms.Stack

/-- On a scheme object of the étale chart, the value is obtained by identifying
the pullback of the ordinary module of `p` along the chart map with the ordinary
module of the composite `T → V → W`, and transporting the ordinary differential
of the composite back through that identification to a section of the pullback. -/
def ordinaryChartDerivationValue {A : AlgSpace.{u}} {V W : Scheme.{u}}
    (eV : A ≅ AlgSpace.ofScheme.obj V) (p : V ⟶ W)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor)
      (fun B : SchemeChartEtaleObjectData (ofAlgSpace A).toSchPseudofunctor => B.object))
    (hk : Etale (schemeChartToBase T
      (HodgeAtoms.Stack.ofPresheafHom eV.hom.hom)))
    (a : globalFunctions T.object.V.obj) :
    (etaleModuleRealization A V eV.hom (schemeDifferentialPair p).1
      (schemeDifferentialPair_isQuasicoherent p)).val.obj (op T) := by
  let k := schemeChartToBase T
    (HodgeAtoms.Stack.ofPresheafHom eV.hom.hom)
  letI : Etale k := hk
  let e := (schemeDifferentialPair_etaleComparison p (k ≫ p) k (𝟙 W)
    (Category.comp_id _).symm).exists.choose
  let a' := representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a)
  exact ULift.up ((e.inv.app ⊤) ((schemeDifferentialPair (k ≫ p)).2.d a'))












end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.quasi_coherent_pullback_public.quasiCoherentPullback

@[expose] public noncomputable section

open CategoryTheory MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The coefficient sheaf of the fixed-source lifting problem for any scheme base `S`.
It is the internal Hom from the pullback of the relative differentials along `f` to the
pullback of `J` along `π`, on the small étale site of `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf"]
def coefficientSheaf {S Y T : Scheme.{u}} (fY : Y ⟶ S) (fT : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (fX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (_hπ : π ≫ AlgSpace.ofScheme.map fT = fX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (_hf : f ≫ AlgSpace.ofScheme.map fY = fX) :
    SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ := by
  let Ω : Y.Modules := (HodgeAtoms.schemeDifferentialPair fY).1
  let site := (ofAlgSpace X).toSchPseudofunctor
  let O : Sheaf (schemeObjectSite site) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf site,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf O) :=
    quasiCoherentPullback X Y f Ω
      (private_decl% (HodgeAtoms.schemeDifferentialPair_isQuasicoherent fY))
  let N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf O) :=
    quasiCoherentPullback X T π J hJ
  exact (ihom M).obj N

end HodgeAtoms.Stack

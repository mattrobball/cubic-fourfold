module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class_independence

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxHeartbeats 100000

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor

variable {S T T' Y : Scheme.{u}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q]
    {X X' : AlgSpace.{u}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

include hi square flat in
/-- For the fixed-source lift action, the pseudo-torsor class is independent of
the affine étale cover and the chosen sections. -/
@[blueprint "HodgeAtoms.Stack.fixedSourceObstructionClass_eq_affineEtaleClass"]
theorem fixedSourceObstructionClass_eq_affineEtaleClass :
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    letI : HasFiniteProducts (WithTerminal (Charts X)) :=
      schemeObjectSite_withTerminal_hasFiniteProducts X
    let P := canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
    ∀ (V : FormalCoproduct.{u + 1} (Charts X))
      (hV : (Et X).CoversTop V.obj ∧ ∀ k, IsAffine (V.obj k).U)
      (s : ∀ k, P.sheaf.obj.obj (op (V.obj k))),
      fixedSourceObstructionClass i hi b' q j π π' square flat f hf =
        HodgeAtoms.PseudoTorsor.derivedCechClass.{u + 1, 0} P V.obj hV.1 s := by
  intro P V hV s
  have : HasFiniteProducts (WithTerminal (Charts X)) :=
    schemeObjectSite_withTerminal_hasFiniteProducts X
  have : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  unfold fixedSourceObstructionClass
  apply HodgeAtoms.PseudoTorsor.derivedCechClass_eq.{u + 1, 0} (J := Et X) P

end HodgeAtoms.Stack

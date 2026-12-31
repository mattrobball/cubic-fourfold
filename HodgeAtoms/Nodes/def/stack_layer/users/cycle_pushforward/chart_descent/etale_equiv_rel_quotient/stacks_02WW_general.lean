module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_bridge

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every etale equivalence relation on a scheme has an algebraic-space quotient with etale atlas
and kernel pair (Stacks Project, Tag 02WW, stated in the absolute generality of the library). -/
@[blueprint "stacks_02WW_general"]
theorem etaleEquivRel_quotientGeneral {U R : Scheme.{u}} (s t : R ⟶ U)
    (hRel : EtaleEquivRel s t) :
    ∃ (Q : AlgSpace.{u}) (q : AlgSpace.ofScheme.obj U ⟶ Q),
      EtaleAtlas q.hom ∧
      IsPullback (yoneda.map t) (yoneda.map s) q.hom q.hom := by
  obtain ⟨Q, q, hSheaf, hDiag, hEt, hSurj, hKp⟩ :=
    Stacks02WWBridge.etaleEquivRel_quotientGeneral_mathlib s t
      hRel.isEquivalenceRelation hRel.etale_s hRel.etale_t
  have hAtlas : EtaleAtlas q := ⟨hEt, hSurj⟩
  let Qalg : AlgSpace.{u} := ⟨Q, ⟨hSheaf, representableDiagonal_iff_diag.2 hDiag, ⟨U, q, hAtlas⟩⟩⟩
  exact ⟨Qalg, ObjectProperty.homMk q, hAtlas, hKp⟩

end HodgeAtoms.Stack

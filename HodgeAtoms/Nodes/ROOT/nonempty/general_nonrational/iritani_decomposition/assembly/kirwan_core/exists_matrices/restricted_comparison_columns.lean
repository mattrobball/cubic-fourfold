module

import HodgeAtoms.Blueprint.Attr

public section

namespace HodgeAtoms

universe uK uR uV uE uS

/-- Specialize the restriction to the comparison realizing both families of columns.
The restriction uses only the graph condition on the comparison. -/
theorem exists_restrictedComparisonColumns
    {K : Type uK} {R : Type uR} {V : Type uV} {E : Type uE} {S : Type uS}
    {Graph : E → Prop} {Columns : E → (K → K → R) → (K → K → R) → Prop}
    {Restricted : E → (K → V) → S → Prop}
    (restrict : ∀ e, Graph e → ∃ v s, Restricted e v s)
    (source : ∃ e a b, Graph e ∧ Columns e a b) :
    ∃ e a b v s, Columns e a b ∧ Restricted e v s :=
  source.elim fun e h => h.elim fun a h => h.elim fun b h =>
    (restrict e h.1).elim fun v hv => hv.elim fun s hs => ⟨e, a, b, v, s, h.2, hs⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr

public section

namespace HodgeAtoms.Stack

universe w

/-- Pointwise form of the mapped pairing step: from the evaluated pairing equation and the two
component equations, rewrite the separated monoidal comparison to the fused form. -/
theorem tensor_hrep_mappedW_apply {Z A B C D : Type w} {z : Z}
    {ga : Z → A} {kb : Z → B} {bil : A × B → C} {muSep muF : C → D}
    {pa : A} {pb : B} {lhs : D}
    (hlhs : lhs = muSep (bil (ga z, kb z)))
    (ha : ga z = pa) (hb : kb z = pb)
    (hmu : ∀ c, muSep c = muF c) :
    lhs = muF (bil (pa, pb)) := by
  rw [hlhs, hmu, ha, hb]

end HodgeAtoms.Stack

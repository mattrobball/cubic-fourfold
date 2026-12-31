module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm.coheight_one
import HodgeAtoms.Nodes.def.chow.pushforward_div_norm.fibre

/-!
# Pushforward of a principal divisor is the divisor of the norm (Stacks 02RT)

Let `k` be a field and `p : X ⟶ Y` a proper dominant morphism over `k` of integral schemes locally
of finite type over `k`, of the same dimension. Then the function field extension
`K(Y) ⊆ K(X)` is finite, and for a nonzero rational function `r` on `X`, Mathlib's pushforward of
cycles with height weights sends the principal cycle `div r` to `div (Nm_{K(X)/K(Y)} r)`.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPushforward.lean, Apache-2.0.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory

universe u

namespace HodgeAtoms.AlgebraicCycle

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

/-- **Stacks 02RT.** Let `p : X ⟶ Y` be a proper dominant morphism over a field `k` of integral
schemes locally of finite type over `k`, with `dim X = dim Y`. For a nonzero rational function `r` on `X`, the pushforward of the principal cycle
`div r` is the principal cycle of the norm `Nm_{K(X)/K(Y)}(r)`. -/
@[blueprint "def.chow.pushforward_div_norm"]
theorem map_height_div_eq_div_norm (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p] [IsDominant p]
    (hdim : topologicalKrullDim X = topologicalKrullDim Y) (r : X.functionFieldˣ) :
    letI : Algebra Y.functionField X.functionField := (Scheme.Hom.functionFieldMap p).hom.toAlgebra
    haveI := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    AlgebraicGeometry.AlgebraicCycle.map p height height
        (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div
        (Units.map (Algebra.norm Y.functionField : X.functionField →* Y.functionField) r) := by
  classical
  let : Algebra Y.functionField X.functionField := (Scheme.Hom.functionFieldMap p).hom.toAlgebra
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have halg : algebraMap Y.functionField X.functionField = (Scheme.Hom.functionFieldMap p).hom :=
    RingHom.algebraMap_toAlgebra _
  ext y
  rw [AlgebraicGeometry.AlgebraicCycle.map_height_apply k]
  simp only [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, Units.coe_map]
  by_cases hy : coheight y = 1
  · obtain ⟨V, hyV, hfinite⟩ :=
      NormPushforward.exists_isFinite_morphismRestrict_of_coheight_eq_one k hdim p y hy
    exact NormPushforward.finsum_ord_mul_residueDegree_of_coheight_eq_one p halg (r : _)
      r.ne_zero y hy
      (fun x hx => (NormPushforward.coheight_eq_one_and_height_eq_of_mem_fibre k hdim p hy hx).1)
      V hyV hfinite
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hy]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
    by_cases hx1 : coheight x = 1
    · have hd : p.residueDegree x = 0 := by
        by_contra hd
        exact hy (by
          rw [← (Set.mem_singleton_iff.mp hx)]
          exact NormPushforward.coheight_apply_eq_one_of_residueDegree_ne_zero k hdim p hx1 hd)
      simp [hd]
    · simp [Scheme.ord_eq_zero_of_coheight_neq_one hx1]

end HodgeAtoms.AlgebraicCycle

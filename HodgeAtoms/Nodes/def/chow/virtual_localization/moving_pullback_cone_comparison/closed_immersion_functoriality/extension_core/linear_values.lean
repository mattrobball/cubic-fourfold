module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a vector on restricted linear forms. The same functional reads
any frame on the affine chart, independently of the basis chosen to construct it. -/
theorem coneSpecialization_linearValues {X : StackInGroupoids.{0}}
    (B : StackFiniteLocallyFreeModule X)
    {x z : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base] [IsAffine z.base]
    (n : x ⟶ z) (y : B.carrier.val.obj (op x))
    {σ : Type} [Fintype σ] (b : Module.Basis σ Γ(z.base, ⊤) (B.carrier.val.obj (op z))) :
    ∃ v : Module.Dual Γ(z.base, ⊤) (B.carrier.val.obj (op z)) →ₛₗ[n.base.appTop.hom] Γ(x.base, ⊤),
      ∀ {ι : Type} [Fintype ι] (s : ι → B.carrier.val.obj (op z)) (r : ι → Γ(x.base, ⊤)),
        y = ∑ i, r i • (show B.carrier.val.obj (op x) from B.carrier.val.map n.op (s i)) →
        ∀ l, v l = ∑ i, r i * n.base.appTop (l (s i)) := by
  obtain ⟨c, hc⟩ := stackFiniteLocallyFree_affineBasis B n b
  let f := n.base.appTop.hom
  let E := Module.Dual Γ(z.base, ⊤) (B.carrier.val.obj (op z))
  let F := fun l : E => c.constr Γ(x.base, ⊤) (fun i => f (l (b i)))
  have val (l : E) (m : B.carrier.val.obj (op z)) :
      F l (B.carrier.val.map n.op m) = f (l m) := by
    rw [← b.sum_repr m, map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hh : (show B.carrier.val.obj (op x) from
        B.carrier.val.map n.op (b.repr m i • b i)) = f (b.repr m i) • c i := by
      rw [hc]
      exact (B.carrier.val.map n.op).hom.map_smul _ _
    refine (congrArg (F l) hh).trans ?_
    rw [map_smul, map_smul]
    unfold F
    rw [Module.Basis.constr_basis]
    exact (map_mul f (b.repr m i) (l (b i))).symm
  let v : E →ₛₗ[f] Γ(x.base, ⊤) :=
    { toFun := fun l => F l y
      map_add' := by
        intro l k
        have he : F (l + k) = F l + F k := by
          apply c.ext
          intro i
          simp only [F, Module.Basis.constr_basis, LinearMap.add_apply]
          exact map_add f (l (b i)) (k (b i))
        rw [he, LinearMap.add_apply]
      map_smul' := by
        intro a l
        have he : F (a • l) = f a • F l := by
          apply c.ext
          intro i
          simp only [F, Module.Basis.constr_basis, LinearMap.smul_apply]
          exact map_mul f a (l (b i))
        rw [he, LinearMap.smul_apply] }
  refine ⟨v, ?_⟩
  intro ι _ s r hy l
  change F l y = _
  rw [hy, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact congrArg (r i * ·) (val l (s i))

end HodgeAtoms.Stack

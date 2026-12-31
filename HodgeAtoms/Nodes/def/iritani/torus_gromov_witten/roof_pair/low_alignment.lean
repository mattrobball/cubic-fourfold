module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.projection_inverse

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- When both lifts are equivalences the aligning change of source is one too. -/
theorem mixedProjectionTwist_inverse_equiv {S₀ B : Scheme.{u}} {X Y : StackOver S₀}
    (q : StackOver.Hom X Y) (b : StackInGroupoids.Hom X.X (schemeStack B))
    (L₁ L₂ : StackOver.Hom X X)
    (hb₁ : L₁.left.vcomp b = b) (hb₂ : L₂.left.vcomp b = b)
    (hq₁ : Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
      L₁.left.vcomp q.left) ≅ q.left))
    (hq₂ : Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
      L₂.left.vcomp q.left) ≅ q.left))
    (he₁ : L₁.left.IsFiberwiseEquiv) (he₂ : L₂.left.IsFiberwiseEquiv) :
    ∃ τ : StackOver.Hom X X, τ.left.vcomp b = b ∧ τ.left.IsFiberwiseEquiv ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        τ.left.vcomp q.left) ≅ q.left) ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        τ.left.vcomp L₁.left) ≅ L₂.left) := by
  obtain ⟨τ, hb, hq, ⟨e⟩⟩ := mixedProjectionTwist_comp_inverse q b L₁ L₂ hb₁ hb₂ hq₁ hq₂ he₁
  refine ⟨τ, hb, ?_, hq, ⟨e⟩⟩
  apply StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right he₁
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro V
  have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff L₂.left).1 he₂ V
  exact Functor.isEquivalence_of_iso
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e (.mk (op V)))).symm

end HodgeAtoms.Stack

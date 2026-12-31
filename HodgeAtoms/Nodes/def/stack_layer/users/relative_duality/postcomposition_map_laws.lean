module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.postcomposition_map

/-!
# Functoriality of postcomposition of section pairs

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairPostcomposition_laws` (stated there over `Spec ℂ` at universe 0; nothing in it uses the
complex numbers).
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
  (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')

/-- Postcomposition is functorial: identity goes to identity, composites to composites. -/
@[blueprint "def.stack_layer.users.relative_duality.postcomposition_map_laws"]
theorem sectionPairPostcomposition_laws :
    (∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      sectionPairPostcomposition g (𝟙 V) hX hX' = 𝟙 _) ∧
    (∀ {V V' V'' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (h : V ⟶ V') (k : V' ⟶ V''),
      sectionPairPostcomposition g (h ≫ k) hX hX' =
        sectionPairPostcomposition g h hX hX' ≫ sectionPairPostcomposition g k hX hX') := by
  refine ⟨fun V => ?_, fun h k => ?_⟩
  · ext W ⟨ψ, η⟩
    refine Sigma.ext (Category.comp_id ψ) (heq_of_eq ?_)
    ext T x
    have hα_inv : (EtaleSiteHom.α (𝟙 V) T.as (ψ.hom.app T.as x.down.as)).inv = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (ψ.hom.app T.as x.down.as))))
        (Pseudofunctor.StrongTrans.isoApp_inv (EtaleSiteHom.iso (𝟙 V)) ⟨T.as⟩)
    change (EtaleSiteHom.α (𝟙 V) T.as (ψ.hom.app T.as x.down.as)).inv ≫ _ = _
    rw [hα_inv]
    exact Category.id_comp _
  · ext W ⟨ψ, η⟩
    refine Sigma.ext (Category.assoc ψ h.φ k.φ) (heq_of_eq ?_)
    ext T x
    have hα_inv : (EtaleSiteHom.α (h ≫ k) T.as (ψ.hom.app T.as x.down.as)).inv =
        (EtaleSiteHom.α k T.as ((EtaleSiteHom.φ h).hom.app T.as (ψ.hom.app T.as x.down.as))).inv ≫
          (EtaleSiteHom.α h T.as (ψ.hom.app T.as x.down.as)).inv :=
      congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk (ψ.hom.app T.as x.down.as))))
        (Pseudofunctor.StrongTrans.isoApp_inv (EtaleSiteHom.iso (h ≫ k)) ⟨T.as⟩)
    change (EtaleSiteHom.α (h ≫ k) T.as (ψ.hom.app T.as x.down.as)).inv ≫ _ = _
    rw [hα_inv]
    exact Category.assoc _ _ _

end HodgeAtoms.Stack

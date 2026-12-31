module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The descended comparison for two presentations over the identity square is invertible. -/
@[blueprint "relative_dm_cotangent_identity_descent_isIso"]
theorem relativeDmCotangentIdentityDescent_isIso
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (A B : RelativeDmCotangentPresentation f)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    IsIso (RelativeDmCotangentDescent hX hX hS hS f f
      (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm)
      A B).val := by
  let g := 𝟙 X.toSchPseudofunctor
  let h := 𝟙 S.toSchPseudofunctor
  let cell : g ≫ f ≅ f ≫ h :=
    (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
  let L (D : RelativeDmCotangentPresentation f) := D.cotangentObject hX hS
  let F := dmStackDerivedPullback g hX hX
  let I : F ≅ 𝟭 _ := dmDerivedPullbackIdentityIso X hX
  let c (D E : RelativeDmCotangentPresentation f) : F.obj (L D) ⟶ L E :=
    (RelativeDmCotangentDescent hX hX hS hS f f g h cell D E).val
  have hcomp (D E : RelativeDmCotangentPresentation f) :
      c D E ≫ I.inv.app (L E) ≫ c E D = I.hom.app (L D) := by
    have hself : c D D = I.hom.app (L D) :=
      (relativeDmCotangent_pasting hX hX hX hS hS hS g h g h cell cell D D D).1
    -- Pasting through either middle presentation gives the same outer comparison.
    have heq : F.map (c D E) ≫ c E D = F.map (c D D) ≫ c D D := by
      apply (cancel_epi ((dmDerivedPullbackCompIso g g hX hX hX).hom.app (L D))).1
      exact (relativeDmCotangent_pasting hX hX hX hS hS hS g h g h cell cell D E D).2.1.symm.trans
        (relativeDmCotangent_pasting hX hX hX hS hS hS g h g h cell cell D D D).2.1
    calc
      _ = I.inv.app (F.obj (L D)) ≫ F.map (c D E) ≫ c E D :=
        I.inv.naturality_assoc (c D E) (c E D)
      _ = I.inv.app (F.obj (L D)) ≫ F.map (c D D) ≫ c D D := by rw [heq]
      _ = c D D ≫ I.inv.app (L D) ≫ c D D := (I.inv.naturality_assoc (c D D) (c D D)).symm
      _ = I.hom.app (L D) := by
        rw [hself, I.inv_hom_id_app]
        exact Category.comp_id (I.hom.app (L D))
  change IsIso (c A B)
  refine ⟨⟨I.inv.app (L B) ≫ c B A ≫ I.inv.app (L A), ?_, ?_⟩⟩
  · simpa only [Category.assoc, Iso.hom_inv_id_app] using
      congrArg (fun k => k ≫ I.inv.app (L A)) (hcomp A B)
  · rw [Category.assoc, Category.assoc, hcomp B A]
    exact I.inv_hom_id_app (L B)

end HodgeAtoms.Stack

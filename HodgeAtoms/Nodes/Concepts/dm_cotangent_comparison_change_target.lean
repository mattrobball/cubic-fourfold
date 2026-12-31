module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S X' S' : StackInGroupoids.{u}}
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
variable {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
variable (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
variable (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
variable (e : g ≫ f ≅ f' ≫ h)
variable (A : RelativeDmCotangentPresentation f) (B C : RelativeDmCotangentPresentation f')
variable [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
  (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
variable [HasDerivedCategory.{u+1} (SheafOfModules.{u+1}
  (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]

/-- Changing the target of a cotangent comparison to a second atlas presentation
postcomposes the descended map with the marked identity-square isomorphism. -/
@[blueprint "dm_cotangent_comparison_change_target"]
theorem dmCotangentComparisonChangeTarget :
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A B).val ≫
      (dmCotangentIdentitySquareIso hX' hS' f' B C).hom =
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A C).val := by
  let i := 𝟙 X'.toSchPseudofunctor
  let j := 𝟙 S'.toSchPseudofunctor
  let cell : i ≫ f' ≅ f' ≫ j :=
    (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
      (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').symm
  let u (P : RelativeDmCotangentPresentation f') :=
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A P).val
  let v (P : RelativeDmCotangentPresentation f') :=
    (RelativeDmCotangentDescent hX' hX' hS' hS' f' f' i j cell P C).val
  let L := dmStackDerivedPullback i hX' hX'
  let k := (dmDerivedPullbackCompIso (X := X) (Y := X') (Z := X') g i hX hX' hX').hom.app
    (A.cotangentObject hX hS)
  have hk : k ≫ L.map (u B) ≫ v B = k ≫ L.map (u C) ≫ v C :=
    (relativeDmCotangent_pasting hX hX' hX' hS hS' hS' g h i j e cell A B C).2.1.symm.trans
      (relativeDmCotangent_pasting hX hX' hX' hS hS' hS' g h i j e cell A C C).2.1
  let η := dmDerivedPullbackIdentityIso X' hX'
  have hv := (cancel_epi k).mp hk
  have hs : η.inv.app (C.cotangentObject hX' hS') ≫ v C = 𝟙 _ :=
    dmCotangentIdentitySquareIso_self hX' hS' f' C
  change u B ≫ η.inv.app _ ≫ v B = u C
  calc
    _ = η.inv.app _ ≫ L.map (u B) ≫ v B := η.inv.naturality_assoc (u B) (v B)
    _ = η.inv.app _ ≫ L.map (u C) ≫ v C := congrArg (η.inv.app _ ≫ ·) hv
    _ = u C ≫ η.inv.app _ ≫ v C := (η.inv.naturality_assoc (u C) (v C)).symm
    _ = u C := (congrArg (u C ≫ ·) hs).trans (Category.comp_id _)

end HodgeAtoms.Stack

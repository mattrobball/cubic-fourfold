module

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Successive changes of cotangent presentation agree with the direct change. -/
theorem dmCotangentIdentitySquareIso_comp {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (A B C : RelativeDmCotangentPresentation f)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    (dmCotangentIdentitySquareIso hX hS f A B).hom ≫
        (dmCotangentIdentitySquareIso hX hS f B C).hom =
      (dmCotangentIdentitySquareIso hX hS f A C).hom := by
  let g := 𝟙 X.toSchPseudofunctor
  let h := 𝟙 S.toSchPseudofunctor
  let cell : g ≫ f ≅ f ≫ h :=
    (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
  let d (P Q : RelativeDmCotangentPresentation f) :=
    (RelativeDmCotangentDescent hX hX hS hS f f g h cell P Q).val
  let u (P : RelativeDmCotangentPresentation f) :=
    (dmDerivedPullbackIdentityIso X hX).inv.app (P.cotangentObject hX hS)
  -- The pasted square only depends on the two endpoint presentations.
  have paste (P : RelativeDmCotangentPresentation f) :=
    relativeDmCotangentDescent_comp_rightId hX hX hS hS hS
      (e := cell) (e' := cell) (A := A) (B := P) (C := C)
  have he : d A B ≫ u B ≫ d B C = d A A ≫ u A ≫ d A C :=
    (paste B).trans (paste A).symm
  have hid : u A ≫ d A A = 𝟙 _ := dmCotangentIdentitySquareIso_self hX hS f A
  change (u A ≫ d A B) ≫ u B ≫ d B C = u A ≫ d A C
  rw [Category.assoc, he, ← Category.assoc, hid, Category.id_comp]

end HodgeAtoms.Stack

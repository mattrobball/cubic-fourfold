module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The marked identity square acts as the identity on a fixed presentation. -/
@[blueprint "dm_cotangent_identity_square_iso_self"]
theorem dmCotangentIdentitySquareIso_self {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (A : RelativeDmCotangentPresentation f)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))] :
    (dmCotangentIdentitySquareIso hX hS f A A).hom = 𝟙 _ := by
  let g := 𝟙 X.toSchPseudofunctor
  let h := 𝟙 S.toSchPseudofunctor
  let cell : g ≫ f ≅ f ≫ h :=
    (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
  let c := (RelativeDmCotangentDescent hX hX hS hS f f g h cell A A).val
  let I := (dmDerivedPullbackIdentityIso X hX).app (A.cotangentObject hX hS)
  have hc : c ≫ I.inv = 𝟙 _ := by
    have hid : c = (dmDerivedPullbackIdentityIso X hX).hom.app
        (A.cotangentObject hX hS) := by
      simpa only [c, g, h, cell] using
        (relativeDmCotangent_pasting hX hX hX hS hS hS g h g h cell cell A A A).1
    have hI : I.hom = (dmDerivedPullbackIdentityIso X hX).hom.app
        (A.cotangentObject hX hS) := rfl
    rw [hid, ← hI]
    exact Iso.hom_inv_id I
  change I.inv ≫ c = 𝟙 _
  calc
    _ = I.inv ≫ ((c ≫ I.inv) ≫ I.hom) := by simp
    _ = 𝟙 _ := by
      rw [hc]
      exact (congrArg (I.inv ≫ ·) (Category.id_comp I.hom)).trans I.inv_hom_id

end HodgeAtoms.Stack

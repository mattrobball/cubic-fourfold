module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.BlowUp.Defs
public import Hironaka.Scheme.BlowUp.Glue.Trivial
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On the complement of the centre, a line bundle on the blowup comes from the
base. -/
@[blueprint "blowup_picard_restriction_from_base"]
theorem blowupPicardRestrictionFromBase
    (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid ↑(X.presheaf.stalk x)]
    (I : X.IdealSheafData) (L : InvertibleSheaf I.blowUp) :
    let U := I.blowUpπ ⁻¹ᵁ I.support.compl
    ∃ (M : InvertibleSheaf X),
      LineBundleClass.pullback U.ι (LineBundleClass.mk L) =
        LineBundleClass.pullback U.ι
          (LineBundleClass.pullback I.blowUpπ (LineBundleClass.mk M)) := by
  haveI : IsIso (I.blowUpπ ∣_ I.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  have hj : IsOpenImmersion ((I.blowUpπ ⁻¹ᵁ I.support.compl).ι ≫ I.blowUpπ) := by
    rw [← morphismRestrict_ι I.blowUpπ I.support.compl]
    infer_instance
  haveI := hj
  obtain ⟨b, hb⟩ := LineBundleClass.pullback_surjective_of_isOpenImmersion
    ((I.blowUpπ ⁻¹ᵁ I.support.compl).ι ≫ I.blowUpπ)
    (LineBundleClass.pullback (I.blowUpπ ⁻¹ᵁ I.support.compl).ι (LineBundleClass.mk L))
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective b
  refine ⟨M, ?_⟩
  rw [← hb, LineBundleClass.pullback_comp]

end HodgeAtoms

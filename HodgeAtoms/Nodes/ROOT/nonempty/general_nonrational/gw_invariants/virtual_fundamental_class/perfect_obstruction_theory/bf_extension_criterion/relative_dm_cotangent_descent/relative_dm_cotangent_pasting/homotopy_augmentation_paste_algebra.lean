module

public import Mathlib.CategoryTheory.Bicategory.Yoneda
public import Mathlib.CategoryTheory.Category.Basic

noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory

universe v₁ v₂ u₁ u₂

public theorem isoWhiskerLeft_id_eq {D : Type u₁} {E : Type u₂} [Category.{v₁} D]
    [Category.{v₂} E] {F G : D ⥤ E} (α : F ≅ G) :
    Functor.isoWhiskerLeft (𝟭 D) α =
      Functor.leftUnitor F ≪≫ α ≪≫ (Functor.leftUnitor G).symm := by
  ext Z
  simp

set_option profiler true in
/-- Abstract form of the first augmentation paste: the pasted inverse-image
isomorphism built from the factorization cell, the projection cell and the
lift cell defined from the outer cell equals the outer cell. -/
public theorem hen1_algebra {S0 SA SBm S0' SRB : Type (u + 2)}
    [Category.{u + 1} S0] [Category.{u + 1} SA] [Category.{u + 1} SBm]
    [Category.{u + 1} S0'] [Category.{u + 1} SRB]
    (epsL : S0 ⥤ SA) (πL : SA ⥤ SBm) (pL : SBm ⥤ SRB)
    (εmL : S0 ⥤ SBm) (ηL : S0 ⥤ S0') (eps'L : S0' ⥤ SRB) (pnL : SA ⥤ SRB)
    (σPα : pnL ≅ πL ⋙ pL) (eπ1α : epsL ⋙ πL ≅ (𝟭 S0) ⋙ εmL)
    (αRα : ηL ≅ (𝟭 S0) ⋙ ηL) (cmpα : epsL ⋙ pnL ≅ ηL ⋙ eps'L) :
    cmpα =
      Functor.isoWhiskerLeft epsL σPα ≪≫
        (Functor.associator epsL πL pL).symm ≪≫
        Functor.isoWhiskerRight eπ1α pL ≪≫
        Functor.associator (𝟭 S0) εmL pL ≪≫
        Functor.isoWhiskerLeft (𝟭 S0)
          ((Functor.leftUnitor (εmL ⋙ pL)).symm ≪≫
            ((Functor.isoWhiskerLeft epsL σPα ≪≫
                (Functor.associator epsL πL pL).symm ≪≫
                Functor.isoWhiskerRight eπ1α pL ≪≫
                Functor.associator (𝟭 S0) εmL pL).symm ≪≫
              (cmpα ≪≫ Functor.isoWhiskerRight αRα eps'L ≪≫
                Functor.associator (𝟭 S0) ηL eps'L)) ≪≫
            Functor.leftUnitor (ηL ⋙ eps'L)) ≪≫
        (Functor.associator (𝟭 S0) ηL eps'L).symm ≪≫
        Functor.isoWhiskerRight αRα.symm eps'L := by
  simp only [isoWhiskerLeft_id_eq, Iso.trans_symm, Iso.symm_symm_eq,
    ← Functor.isoWhiskerRight_trans,
    Functor.isoWhiskerRight_refl,
    Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.symm_self_id_assoc,
    Iso.self_symm_id, Iso.trans_refl]

end HodgeAtoms.Stack

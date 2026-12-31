module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Restriction

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward along the identification of the subschemes of two equal ideal
sheaves is reversible: if it sends `c'` to `c`, then pushforward along the inverse
identification sends `c` back to `c'`. The two subschemes are schemes over the field
through `str`, and that is the only over-structure used. -/
theorem chowMap_eqToHom_symm {K : Type u} [Field K] {Z : Scheme.{u}}
    (str : Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType str]
    {I J : Z.IdealSheafData} (hz : I = J) (a : ℤ)
    [IsLocallyNoetherian I.subscheme] [IsLocallyNoetherian J.subscheme]
    (c' : TauCeti.AlgebraicGeometry.Chow.ChowGroup I.subscheme a)
    (c : TauCeti.AlgebraicGeometry.Chow.ChowGroup J.subscheme a) :
    letI : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨I.subschemeι ≫ str⟩
    letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨J.subschemeι ≫ str⟩
    ∀ [LocallyOfFiniteType (I.subscheme ↘ Spec (CommRingCat.of K))]
      [LocallyOfFiniteType (J.subscheme ↘ Spec (CommRingCat.of K))]
      [(eqToHom (congrArg Scheme.IdealSheafData.subscheme hz)).IsOver
        (Spec (CommRingCat.of K))]
      [IsProper (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz))]
      [(eqToHom (congrArg Scheme.IdealSheafData.subscheme hz.symm)).IsOver
        (Spec (CommRingCat.of K))]
      [IsProper (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz.symm))],
      HodgeAtoms.Chow.ChowGroup.map K
          (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz)) c' = c →
      HodgeAtoms.Chow.ChowGroup.map K
          (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz.symm)) c =
        c' := by
  subst hz
  letI : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨I.subschemeι ≫ str⟩
  intro _ _ _ _ _ _ h
  have hc : c' = c :=
    (DFunLike.congr_fun (HodgeAtoms.Chow.ChowGroup.map_id (k := K)) c').symm.trans h
  have hd : HodgeAtoms.Chow.ChowGroup.map K
        (eqToHom (congrArg Scheme.IdealSheafData.subscheme (Eq.refl _))) c = c :=
    DFunLike.congr_fun (HodgeAtoms.Chow.ChowGroup.map_id (k := K)) c
  exact hd.trans hc.symm

/-- The identification of the subschemes of two equal ideal sheaves is a morphism
over the field, for the over-structures induced by a fixed structure morphism. -/
theorem eqToHom_subscheme_isOver {K : Type u} [Field K] {Z : Scheme.{u}}
    (str : Z ⟶ Spec (CommRingCat.of K))
    {I J : Z.IdealSheafData} (hz : I = J) :
    letI : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨I.subschemeι ≫ str⟩
    letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨J.subschemeι ≫ str⟩
    (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz)).IsOver
      (Spec (CommRingCat.of K)) := by
  letI : I.subscheme.Over (Spec (CommRingCat.of K)) := ⟨I.subschemeι ≫ str⟩
  letI : J.subscheme.Over (Spec (CommRingCat.of K)) := ⟨J.subschemeι ≫ str⟩
  show (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz)).IsOver
    (Spec (CommRingCat.of K))
  refine ⟨?_⟩
  show eqToHom (congrArg Scheme.IdealSheafData.subscheme hz) ≫
      (J.subschemeι ≫ str) = I.subschemeι ≫ str
  rw [← Category.assoc, Stacks.Chow.subschemeι_eqToHom hz]

/-- The identification of the subschemes of two equal ideal sheaves is proper. -/
theorem eqToHom_subscheme_isProper {Z : Scheme.{u}}
    {I J : Z.IdealSheafData} (hz : I = J) :
    IsProper (eqToHom (congrArg Scheme.IdealSheafData.subscheme hz)) := by
  subst hz
  exact inferInstanceAs (IsProper (𝟙 I.subscheme))

/-- The inverse of the identification of the subschemes of two equal ideal sheaves is
pushforward along the identification in the reverse direction. -/
theorem eqToIso_subscheme_inv_eq {Z : Scheme.{u}}
    {I J : Z.IdealSheafData} (hz : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.subscheme hz)).inv =
      eqToHom (congrArg Scheme.IdealSheafData.subscheme hz.symm) :=
  rfl

end HodgeAtoms.Stack

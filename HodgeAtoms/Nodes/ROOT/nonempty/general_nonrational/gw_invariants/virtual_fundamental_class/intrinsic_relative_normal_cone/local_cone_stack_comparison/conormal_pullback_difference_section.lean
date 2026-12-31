module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.NormalCone.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" f:arg => Scheme.Modules.pullback f
local notation "PBComp" f:arg g:arg => Scheme.Modules.pullbackComp f g

open Scheme IdealSheafData in
/-- The section-level compatibility behind the difference class: for a commuting square
`j ≫ pair = t ≫ diagonal` of a closed immersion `j : Z ⟶ W'` and the relative diagonal `diagonal`
of an affine morphism `s : W ⟶ Spec R`, the unit-valued composites through the `pair` and `f₀`
paths agree on a pulled-back diagonal ideal section, provided `e` sends `d a` to the conormal
class of the pullback of `z_d` along `diagonal` (with the sign fixed by that identification).
All side data (`square`, `incl`, the diagonal ideal section `z_d`, its pulled-back version `w`)
is given. -/
@[blueprint "conormal_pullback_difference_section"]
theorem conormalPullbackDifference_section
    (R : CommRingCat.{u}) {W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    (s : W ⟶ Spec R) (f₀ : W' ⟶ W) (j : Z ⟶ W') [IsClosedImmersion j] :
    letI : W.Over (Spec R) := ⟨s⟩
    ∀ (pair : W' ⟶ pullback s s) (diagonal : W ⟶ pullback.diagonalObj s)
      [IsImmersion diagonal]
      (square : j ≫ pair = (j ≫ f₀) ≫ diagonal)
      (incl : (diagonal.ker.comap pair).sheaf ⟶ j.ker.sheaf)
      (z_d : Γ(diagonal.ker.sheaf, ⊤))
      (w : Γ((PB pair).obj diagonal.ker.sheaf, ⊤))
      (x : Γ((diagonal.ker.comap pair).sheaf, ⊤))
      (z_j : Γ(j.ker.sheaf, ⊤)),
    z_j = incl.app ⊤ x →
    w = pair.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d →
    x = (diagonal.ker.pullbackSheafHom pair).app ⊤ w →
    ∀ (e : W.relativeDifferentials R ≅ diagonal.conormal.obj) (a : Γ(W, ⊤)),
    e.hom.app ⊤ ((W.universalDerivation R).d a) =
      Scheme.Modules.Hom.app diagonal.conormalObjIsoPullbackKer.inv ⊤
        (diagonal.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d) →
    Scheme.Modules.Hom.app
        ((PB j).map ((PB f₀).map e.hom) ≫
          (PBComp j f₀).hom.app diagonal.conormal.obj ≫
          (PB (j ≫ f₀)).map diagonal.conormalObjIsoPullbackKer.hom ≫
          (PBComp (j ≫ f₀) diagonal).hom.app diagonal.ker.sheaf ≫
          (Scheme.Modules.pullbackCongr square.symm).hom.app diagonal.ker.sheaf ≫
          (PBComp j pair).inv.app diagonal.ker.sheaf ≫
          (PB j).map (diagonal.ker.pullbackSheafHom pair ≫ incl) ≫
          j.conormalObjIsoPullbackKer.inv) (j ⁻¹ᵁ ⊤)
        (j.pullbackSections ((PB f₀).obj (W.relativeDifferentials R)) ⊤
          (f₀.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
            ((W.universalDerivation R).d a))) =
      Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv (j ⁻¹ᵁ ⊤)
        (j.pullbackSections j.ker.sheaf ⊤ z_j) := by
  -- The two composites differ only in how the `j^* (ker diag)`-side section is realized through
  -- `incl` (as `z_j`) versus through the re-association of the diamond `t = j ≫ pair ≫ diagonal`.
  -- This transport (pullback pseudofunctor associativity, `pullbackSections_comp`,
  -- `pullbackSheafHom_sheafι`, `sheafLift_ι` and the `conormalObjIsoPullbackKer` inverse) is
  -- isolated for a separate step.
  intro pair diagonal _ square incl z_d w x z_j hzj hw hx e a _he
  letI : W.Over (Spec R) := ⟨s⟩
  -- Cancelling `e` against the hypothesis `_he`: the conormal iso sends `e (d a)` back to
  -- the pullback of `z_d` along `diagonal`.
  have hcancel :
      Scheme.Modules.Hom.app diagonal.conormalObjIsoPullbackKer.hom ⊤
          (e.hom.app ⊤ ((W.universalDerivation R).d a)) =
        diagonal.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d := by
    refine Eq.trans (congrArg
      (Scheme.Modules.Hom.app diagonal.conormalObjIsoPullbackKer.hom ⊤) _he) ?_
    have h := congrArg
      (fun φ : (Scheme.Modules.pullback diagonal).obj diagonal.ker.sheaf ⟶
          (Scheme.Modules.pullback diagonal).obj diagonal.ker.sheaf =>
        Scheme.Modules.Hom.app φ ⊤
          (diagonal.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d))
      diagonal.conormalObjIsoPullbackKer.inv_hom_id
    exact h
  -- The section `z_j` is the image of the pullback of `z_d` along `pair` under `incl`.
  have hzj' :
      (diagonal.ker.pullbackSheafHom pair ≫ incl).app ⊤
          (pair.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d) = z_j := by
    calc (diagonal.ker.pullbackSheafHom pair ≫ incl).app ⊤
            (pair.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d)
        = incl.app ⊤ ((diagonal.ker.pullbackSheafHom pair).app ⊤
            (pair.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d)) := by
          simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
      _ = incl.app ⊤ ((diagonal.ker.pullbackSheafHom pair).app ⊤ w) :=
          congrArg _ (congrArg _ hw.symm)
      _ = incl.app ⊤ x := congrArg _ hx.symm
      _ = z_j := hzj.symm
  -- The diamond: `(j ≫ f₀) ≫ diagonal` versus `j ≫ pair`, transported by
  -- `pullbackComp.hom`, `pullbackCongr square.symm` and `pullbackComp.inv`.
  have hdiamond :
      (((Scheme.Modules.pullbackComp (j ≫ f₀) diagonal).hom.app diagonal.ker.sheaf ≫
          (Scheme.Modules.pullbackCongr
            (⟨square.symm⟩ : CommSq (j ≫ f₀) j diagonal pair).w).hom.app
            diagonal.ker.sheaf ≫
          (Scheme.Modules.pullbackComp j pair).inv.app diagonal.ker.sheaf).app (j ⁻¹ᵁ ⊤)
        ((j ≫ f₀).pullbackSectionsLE ((Scheme.Modules.pullback diagonal).obj
            diagonal.ker.sheaf) ⊤ (j ⁻¹ᵁ ⊤) le_rfl
          (diagonal.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d))) =
        j.pullbackSectionsLE ((Scheme.Modules.pullback pair).obj diagonal.ker.sheaf) ⊤
          (j ⁻¹ᵁ ⊤) le_rfl
          (pair.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d) := by
    rw [← Scheme.Modules.pullbackCompIsoOfCommSq_hom_app
      (⟨square.symm⟩ : CommSq (j ≫ f₀) j diagonal pair) diagonal.ker.sheaf]
    exact Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE
      (⟨square.symm⟩ : CommSq (j ≫ f₀) j diagonal pair) diagonal.ker.sheaf ⊤ ⊤ le_rfl ⊤
      le_rfl (j ⁻¹ᵁ ⊤) le_rfl le_rfl z_d
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hdiamond ⊢
  refine congrArg (⇑(Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv (j ⁻¹ᵁ ⊤))) ?_
  -- Push `j` through `e`, then `f₀` through `e`.
  erw [Scheme.Hom.pullbackSections_naturality j _ ⊤ ((Scheme.Modules.pullback f₀).map e.hom)
    (f₀.pullbackSectionsLE (W.relativeDifferentials R) ⊤ ⊤ (by simp)
      ((W.universalDerivation R).d a))]
  erw [Scheme.Hom.pullbackSectionsLE_naturality f₀ _ ⊤ ⊤ (by simp) e.hom
    ((W.universalDerivation R).d a)]
  -- Rewrite the `j`-pullback as a `pullbackSectionsLE` at `j ⁻¹ᵁ ⊤`.
  erw [← Scheme.Hom.pullbackSectionsLE_self j ((Scheme.Modules.pullback f₀).obj
    diagonal.conormal.obj) ⊤
    (f₀.pullbackSectionsLE diagonal.conormal.obj ⊤ ⊤ (by simp)
      (e.hom.app ⊤ ((W.universalDerivation R).d a)))]
  -- `pullbackComp.hom` sends the iterated pullback to the pullback along `j ≫ f₀`.
  erw [Scheme.Hom.pullbackSectionsLE_comp_hom (W := j ⁻¹ᵁ ⊤) f₀ diagonal.conormal.obj ⊤ j ⊤
    (by simp) le_rfl (e.hom.app ⊤ ((W.universalDerivation R).d a))]
  -- Push `j ≫ f₀` through the conormal iso, then cancel it against its inverse using `_he`.
  erw [Scheme.Hom.pullbackSectionsLE_naturality (j ≫ f₀) diagonal.conormal.obj ⊤ (j ⁻¹ᵁ ⊤)
    le_rfl diagonal.conormalObjIsoPullbackKer.hom (e.hom.app ⊤ ((W.universalDerivation R).d a))]
  erw [hcancel]
  -- The diamond.
  erw [hdiamond]
  -- Push `j` through `pullbackSheafHom ≫ incl`, rewrite back as a `pullbackSections`,
  -- and identify the resulting section with `z_j`.
  erw [Scheme.Hom.pullbackSectionsLE_naturality j
    ((Scheme.Modules.pullback pair).obj diagonal.ker.sheaf) ⊤ (j ⁻¹ᵁ ⊤) le_rfl
    (diagonal.ker.pullbackSheafHom pair ≫ incl)
    (pair.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d)]
  erw [Scheme.Hom.pullbackSectionsLE_self j j.ker.sheaf ⊤
    ((diagonal.ker.pullbackSheafHom pair ≫ incl).app ⊤
      (pair.pullbackSectionsLE diagonal.ker.sheaf ⊤ ⊤ (by simp) z_d))]
  erw [hzj']

end HodgeAtoms.Stack

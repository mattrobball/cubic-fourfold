module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry

/-- Cancelling the pulled-back ideal inclusion along a flat projection: a scaling
law for the image of a section in the structure sheaf descends to the section of
the ideal sheaf itself. -/
@[blueprint "flat_pullback_inclusion_section_cancel"]
theorem flatPullbackInclusionSectionCancel
    {X Y : Scheme.{u}} (I : X.IdealSheafData) (q a : Y ⟶ X) [Flat q]
    (L : X.Modules) (hL : L = I.sheaf)
    (i : L ⟶ 𝟙_ X.Modules) (hi : i = eqToHom hL ≫ I.sheafι)
    (φ : (Scheme.Modules.pullback a).obj L ⟶ (Scheme.Modules.pullback q).obj L)
    (hφ : φ ≫ (Scheme.Modules.pullback q).map i ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom)
    {V : X.Opens} {U : Y.Opens} (hUq : U ≤ q ⁻¹ᵁ V) (hUa : U ≤ a ⁻¹ᵁ V)
    (s : Γ(L, V)) (b : Γ(Y, U))
    (hlaw : (Scheme.Modules.pullbackObjUnitIso a).hom.app U
        (a.pullbackSectionsLE (𝟙_ X.Modules) V U hUa (i.app V s)) =
      b • (Scheme.Modules.pullbackObjUnitIso q).hom.app U
        (q.pullbackSectionsLE (𝟙_ X.Modules) V U hUq (i.app V s))) :
    φ.app U (a.pullbackSectionsLE L V U hUa s) =
      b • q.pullbackSectionsLE L V U hUq s := by
  let e : L ⟶ I.sheaf := eqToHom hL
  let σ := a.pullbackSectionsLE L V U hUa s
  let τ := q.pullbackSectionsLE L V U hUq s
  let ψq := (Scheme.Modules.pullback q).map i ≫ (Scheme.Modules.pullbackObjUnitIso q).hom
  let ψa := (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom
  have hmap_q : (Scheme.Modules.pullback q).map i =
      (Scheme.Modules.pullback q).map (e ≫ I.sheafι) := by
    rw [hi]
  have hfact_q : (Scheme.Modules.pullback q).map (e ≫ I.sheafι) =
      (Scheme.Modules.pullback q).map e ≫ (Scheme.Modules.pullback q).map I.sheafι :=
    Functor.map_comp (Scheme.Modules.pullback q) e I.sheafι
  have hinjIncl : Function.Injective
      (((Scheme.Modules.pullback q).map I.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom).app U) := by
    rw [← I.pullbackSheafHom_sheafι q, Scheme.Modules.Hom.comp_app]
    intro x y hxy
    have hxy' : ((I.comap q).sheafι).app U ((I.pullbackSheafHom q).app U x) =
        ((I.comap q).sheafι).app U ((I.pullbackSheafHom q).app U y) := by
      simpa [ConcreteCategory.comp_apply] using hxy
    exact (ConcreteCategory.bijective_of_isIso ((I.pullbackSheafHom q).app U)).1
      ((I.comap q).sheafι_app_injective U hxy')
  have hinj : Function.Injective (ψq.app U) := by
    have hψL : ψq =
        ((Scheme.Modules.pullback q).map e ≫ (Scheme.Modules.pullback q).map I.sheafι) ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom := by
      rw [← hfact_q, ← hmap_q]
    have hψ : ψq = (Scheme.Modules.pullback q).map e ≫
        ((Scheme.Modules.pullback q).map I.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom) :=
      hψL.trans (Category.assoc _ _ _)
    rw [hψ, Scheme.Modules.Hom.comp_app]
    intro x y hxy
    have hxy' :
        (((Scheme.Modules.pullback q).map I.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom).app U)
          (((Scheme.Modules.pullback q).map e).app U x) =
        (((Scheme.Modules.pullback q).map I.sheafι ≫
          (Scheme.Modules.pullbackObjUnitIso q).hom).app U)
          (((Scheme.Modules.pullback q).map e).app U y) := by
      simpa [ConcreteCategory.comp_apply] using hxy
    exact (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullback q).map e).app U)).1 (hinjIncl hxy')
  have hnat_a := Scheme.Hom.pullbackSectionsLE_naturality a L V U hUa i s
  have hnat_q := Scheme.Hom.pullbackSectionsLE_naturality q L V U hUq i s
  have hψa : ψa.app U σ =
      (Scheme.Modules.pullbackObjUnitIso a).hom.app U
        (a.pullbackSectionsLE (𝟙_ X.Modules) V U hUa (i.app V s)) := by
    have hcomp : ψa.app U σ =
        (Scheme.Modules.pullbackObjUnitIso a).hom.app U
          (((Scheme.Modules.pullback a).map i).app U σ) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hcomp, hnat_a]
  have hψq : ψq.app U τ =
      (Scheme.Modules.pullbackObjUnitIso q).hom.app U
        (q.pullbackSectionsLE (𝟙_ X.Modules) V U hUq (i.app V s)) := by
    have hcomp : ψq.app U τ =
        (Scheme.Modules.pullbackObjUnitIso q).hom.app U
          (((Scheme.Modules.pullback q).map i).app U τ) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hcomp, hnat_q]
  have hmove : ψq.app U (φ.app U σ) = ψa.app U σ := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hφ]
  have hscaled : ψq.app U (φ.app U σ) = ψq.app U (b • τ) := by
    rw [hmove, hψa, hlaw, ← hψq]
    exact (Scheme.Modules.Hom.app_smul ψq b τ).symm
  exact hinj hscaled

end HodgeAtoms

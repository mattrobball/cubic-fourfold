module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- If two residue field elements at a point `x` have the same image at a
generalization `w` specializing to `x`, then they already have the same image
at `x`. -/
theorem regularSpecialization_specializeResidue {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : X ⟶ Z) {w x : X} (h : w ⤳ x)
    (hf : f w = f x) (hg : g w = g x)
    (a : Y.residueField (f x)) (b : Z.residueField (g x))
    (e : f.residueFieldMap w ((Y.residueFieldCongr hf).inv a) =
      g.residueFieldMap w ((Z.residueFieldCongr hg).inv b)) :
    f.residueFieldMap x a = g.residueFieldMap x b := by
  have key : ∀ {Y' : Scheme.{0}} (φ : X ⟶ Y') (hy : φ w = φ x)
      (A : Y'.presheaf.stalk (φ x)),
      φ.residueFieldMap w ((Y'.residueFieldCongr hy).inv (Y'.residue (φ x) A)) =
        X.residue w (X.presheaf.stalkSpecializes h (φ.stalkMap x A)) := by
    intro Y' φ hy A
    have eq := Scheme.Hom.stalkSpecializes_residue_residueFieldCongr_residueFieldMap φ
      hy.symm (specializes_refl _) h
    have hA := ConcreteCategory.congr_hom eq A
    rw [Scheme.residueFieldCongr_inv]
    simp only [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.id_apply,
      TopCat.Presheaf.stalkSpecializes_refl] at hA
    exact hA
  obtain ⟨A, hA⟩ := Y.residue_surjective (f x) a
  obtain ⟨B, hB⟩ := Z.residue_surjective (g x) b
  have hfx : f.residueFieldMap x a = X.residue x (f.stalkMap x A) := by
    rw [← hA]
    have hh := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap f x) A
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at hh
    exact hh
  have hgx : g.residueFieldMap x b = X.residue x (g.stalkMap x B) := by
    rw [← hB]
    have hh := ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap g x) B
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at hh
    exact hh
  have hresw : X.residue w (X.presheaf.stalkSpecializes h
      (f.stalkMap x A - g.stalkMap x B)) = 0 := by
    simp only [map_sub]
    rw [← key f hf A, ← key g hg B, hA, hB, e, sub_self]
  have hmemw : X.presheaf.stalkSpecializes h
        (f.stalkMap x A - g.stalkMap x B) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk w) :=
    (IsLocalRing.residue_eq_zero_iff _).mp hresw
  have hnotunitw : ¬ IsUnit (X.presheaf.stalkSpecializes h
      (f.stalkMap x A - g.stalkMap x B)) :=
    mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmemw)
  have hnotunit : ¬ IsUnit (f.stalkMap x A - g.stalkMap x B) := by
    intro hd
    exact hnotunitw (hd.map (X.presheaf.stalkSpecializes h).hom)
  have hmemx : f.stalkMap x A - g.stalkMap x B ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnotunit)
  have hresx : X.residue x (f.stalkMap x A - g.stalkMap x B) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr hmemx
  have hsub : X.residue x (f.stalkMap x A) = X.residue x (g.stalkMap x B) := by
    simp only [map_sub] at hresx
    exact sub_eq_zero.mp hresx
  exact hfx.trans (hsub.trans hgx.symm)

end HodgeAtoms.Stack

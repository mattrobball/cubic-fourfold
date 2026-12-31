module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Normalization

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A commutative square of isomorphisms between quasi-compact quasi-separated morphisms induces
an isomorphism of their relative normalizations, compatible with the normalization morphisms and
with the maps from the sources. -/
theorem normalizationIso_of_square_iso' {G G' C C' : Scheme.{u}} (g : G ⟶ C) (g' : G' ⟶ C')
    [QuasiCompact g] [QuasiSeparated g] [QuasiCompact g'] [QuasiSeparated g']
    (A : G ≅ G') (e : C ≅ C') (hA : A.hom ≫ g' = g ≫ e.hom) :
    ∃ E : g.normalization ≅ g'.normalization,
      E.hom ≫ g'.fromNormalization = g.fromNormalization ≫ e.hom ∧
        g.toNormalization ≫ E.hom = A.hom ≫ g'.toNormalization := by
  have h1 : g = (A.hom ≫ g'.toNormalization) ≫ (g'.fromNormalization ≫ e.inv) := by
    simp [hA]
    rw [← Category.assoc, hA, Category.assoc, e.hom_inv_id, Category.comp_id]
  have h2 : g' = (A.inv ≫ g.toNormalization) ≫ (g.fromNormalization ≫ e.hom) := by
    simp [← hA]
  set dHom : g.normalization ⟶ g'.normalization :=
    g.normalizationDesc (A.hom ≫ g'.toNormalization) (g'.fromNormalization ≫ e.inv) h1
    with hdHom
  set dInv : g'.normalization ⟶ g.normalization :=
    g'.normalizationDesc (A.inv ≫ g.toNormalization) (g.fromNormalization ≫ e.hom) h2
    with hdInv
  have hcomp1 : dHom ≫ (g'.fromNormalization ≫ e.inv) = g.fromNormalization :=
    g.normalizationDesc_comp _ _ h1
  have hcomp2 : dInv ≫ (g.fromNormalization ≫ e.hom) = g'.fromNormalization :=
    g'.normalizationDesc_comp _ _ h2
  have hinvν : dInv ≫ g.fromNormalization = g'.fromNormalization ≫ e.inv := by
    have h3 := congrArg (· ≫ e.inv) hcomp2
    simp only [Category.assoc, e.hom_inv_id, Category.comp_id] at h3
    exact h3
  have hhomν' : dHom ≫ g'.fromNormalization = g.fromNormalization ≫ e.hom := by
    have h3 := congrArg (· ≫ e.hom) hcomp1
    simp only [Category.assoc, e.inv_hom_id, Category.comp_id] at h3
    exact h3
  have hto : g.toNormalization ≫ dHom = A.hom ≫ g'.toNormalization :=
    g.toNormalization_normalizationDesc _ _ h1
  refine ⟨⟨dHom, dInv, ?_, ?_⟩, hhomν', hto⟩
  · refine Scheme.Hom.normalization.hom_ext _ _ _ g.fromNormalization ?_ ?_ ?_
    · simp [hdHom, hdInv]
    · rw [Category.assoc, hinvν]; exact hcomp1
    · exact Category.id_comp _
  · refine Scheme.Hom.normalization.hom_ext _ _ _ g'.fromNormalization ?_ ?_ ?_
    · simp [hdHom, hdInv]
    · rw [Category.assoc, hhomν']; exact hcomp2
    · exact Category.id_comp _

end HodgeAtoms

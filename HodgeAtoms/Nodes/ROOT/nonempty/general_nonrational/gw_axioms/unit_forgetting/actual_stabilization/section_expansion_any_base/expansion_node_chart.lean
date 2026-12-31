module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti

/-- Shrink the section chart so it avoids the prescribed closed subscheme. -/
theorem exists_expansionNodeChart {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) [hclosed : IsClosedImmersion δ]
    (J : C.IdealSheafData) (s : S) (hs : δ s ∉ J.support) :
    ∃ (A : Type u) (_ : CommRing A) (base : Spec (.of A) ⟶ S) (_ : Etale base)
      (a b : A) (W : Scheme.{u}) (t : W ⟶ C)
      (g : W ⟶ Spec (.of (NodeAlgebra A (a * b)))),
      Etale t ∧ Etale g ∧ δ s ∈ Set.range t ∧
      t ≫ f = g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A (a * b)))) ≫ base ∧
      δ.ker.comap t = (nodeAlgebraSectionSpec A a b).ker.comap g ∧ J.comap t = ⊤ := by
  obtain ⟨A, inst, base, hb, a, b, _, U, t, g, lift, ht, hg, hbase, hhit, _, sq, sq'⟩ :=
    exists_etale_nodalChart_section hf hδ hclosed s
  have he : δ.ker.comap t = (nodeAlgebraSectionSpec A a b).ker.comap g :=
    (δ.ker_eq_comap_of_isPullback_of_flat sq.flip).symm.trans
      ((nodeAlgebraSectionSpec A a b).ker_eq_comap_of_isPullback_of_flat sq'.flip)
  let V := t ⁻¹ᵁ J.support.compl
  refine ⟨A, inst, base, hb, a, b, V.toScheme, V.ι ≫ t, V.ι ≫ g,
    inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hhit
    have hxV : x ∈ V := by
      change t x ∉ J.support
      change t x = δ s at hx
      rwa [hx]
    exact ⟨⟨x, hxV⟩, hx⟩
  · rw [Category.assoc, hbase, Category.assoc]
  · rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, he]
  · exact (J.comap_eq_top_iff _).mpr V.ι_preimage_self

end HodgeAtoms.Stack

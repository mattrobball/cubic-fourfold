module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Sites.Etale
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Étale locally the section ideal is the unit ideal or comes from the
standard nodal section. The latter case includes smooth points of the section. -/
theorem exists_sectionIdeal_etaleCover {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) [hclosed : IsClosedImmersion δ] :
    ∃ E : C.Cover.{u} Scheme.etalePrecoverage, ∀ i,
      δ.ker.comap (E.f i) = ⊤ ∨
      ∃ (A : Type u) (_ : CommRing A) (a b : A)
        (g : E.X i ⟶ Spec (.of (TauCeti.NodeAlgebra A (a * b)))),
        Etale g ∧ δ.ker.comap (E.f i) = (nodeAlgebraSectionSpec A a b).ker.comap g := by
  have localModel (x : C) : ∃ (U : Scheme.{u}) (t : U ⟶ C), Etale t ∧
      x ∈ Set.range t ∧ (δ.ker.comap t = ⊤ ∨
      ∃ (A : Type u) (_ : CommRing A) (a b : A)
        (g : U ⟶ Spec (.of (TauCeti.NodeAlgebra A (a * b)))),
        Etale g ∧ δ.ker.comap t = (nodeAlgebraSectionSpec A a b).ker.comap g) := by
    by_cases hx : x ∈ Set.range δ
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨A, inst, base, _, a, b, _, U, t, g, lift, ht, hg, _, hhit, _, sq, sq'⟩ :=
        exists_etale_nodalChart_section hf hδ hclosed s
      refine ⟨U, t, ht, hhit, Or.inr ⟨A, inst, a, b, g, hg, ?_⟩⟩
      exact (δ.ker_eq_comap_of_isPullback_of_flat sq.flip).symm.trans
        ((nodeAlgebraSectionSpec A a b).ker_eq_comap_of_isPullback_of_flat sq'.flip)
    · let V : C.Opens := δ.ker.support.compl
      have hxV : x ∈ V := by
        change x ∉ (δ.ker.support : Set C)
        rwa [δ.support_ker, (IsClosedImmersion.isClosedEmbedding δ).isClosed_range.closure_eq]
      refine ⟨V.toScheme, V.ι, inferInstance, ?_, Or.inl ?_⟩
      · rw [V.range_ι]
        exact hxV
      · exact (δ.ker.comap_eq_top_iff V.ι).mpr V.ι_preimage_self
  choose U t ht hit hmodel using localModel
  exact ⟨Scheme.Cover.mkOfCovers C U t (fun x => ⟨x, hit x⟩) ht, hmodel⟩

end HodgeAtoms.Stack

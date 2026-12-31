module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry

/-- A morphism to a pushout of closed immersions that avoids the right branch on a
scheme-theoretically dense open factors through the left branch. -/
theorem qrrGluedFactor {D L R X V : Scheme.{0}} {s : D ⟶ L} {t : D ⟶ R}
    {l : L ⟶ X} {r : R ⟶ X} [AlgebraicGeometry.IsClosedImmersion s]
    [AlgebraicGeometry.IsClosedImmersion t] [AlgebraicGeometry.IsClosedImmersion l]
    [AlgebraicGeometry.IsClosedImmersion r] (po : IsPushout s t l r)
    (v : V ⟶ X) (W : V.Opens) (hd : W.ι.ker = ⊥)
    (avoid : ∀ x ∈ W, v x ∉ Set.range r) :
    ∃ f : V ⟶ L, f ≫ l = v := by
  let Uo : X.Opens := ⟨(Set.range ⇑r)ᶜ,
    isOpen_compl_iff.mpr
      (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding r).isClosed_range⟩
  have hU : r ⁻¹ᵁ Uo = ⊥ := by
    ext x
    simp [Uo]
  haveI : IsIso (AlgebraicGeometry.morphismRestrict l Uo) :=
    Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isPushout_of_preimage_eq_bot
      po Uo hU
  have hrange : Set.range ⇑(W.ι ≫ v) ⊆ Set.range ⇑Uo.ι := by
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨v (W.ι w), ?_⟩, ?_⟩
    · show v (W.ι w) ∉ Set.range ⇑r
      exact avoid w.1 w.2
    · simp
  set wU := AlgebraicGeometry.IsOpenImmersion.lift Uo.ι (W.ι ≫ v) hrange with hwU
  have hwUfac : wU ≫ Uo.ι = W.ι ≫ v :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hfac : (wU ≫ CategoryTheory.inv (AlgebraicGeometry.morphismRestrict l Uo) ≫
      (l ⁻¹ᵁ Uo).ι) ≫ l = W.ι ≫ v := by
    simp only [Category.assoc, ← AlgebraicGeometry.morphismRestrict_ι,
      CategoryTheory.IsIso.inv_hom_id_assoc]
    exact hwUfac
  have hker : l.ker ≤ v.ker := by
    have h1 : l.ker ≤ (W.ι ≫ v).ker := by
      rw [← hfac]
      exact AlgebraicGeometry.Scheme.Hom.le_ker_comp _ l
    rwa [AlgebraicGeometry.Scheme.Hom.ker_comp, hd,
      AlgebraicGeometry.Scheme.IdealSheafData.map_bot] at h1
  exact ⟨AlgebraicGeometry.IsClosedImmersion.lift l v hker,
    AlgebraicGeometry.IsClosedImmersion.lift_fac l v hker⟩

end HodgeAtoms

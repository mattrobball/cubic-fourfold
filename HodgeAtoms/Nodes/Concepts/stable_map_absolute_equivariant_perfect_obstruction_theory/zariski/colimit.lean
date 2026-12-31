module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_gluing

public section
open CategoryTheory Limits AlgebraicGeometry
namespace HodgeAtoms

/-- Glue open charts of a relative scheme. A point lying over another
chart must already occur on a common refinement of the two charts. -/
theorem exists_cartesianOpenColimit {I : Type} [Category.{0} I] [Quiver.IsThin I]
    (F : I ⥤ Scheme.{0}) [∀ {i j} (f : i ⟶ j), IsOpenImmersion (F.map f)]
    {S : Scheme.{0}} (U : I → Scheme.{0}) (u : ∀ i, U i ⟶ S)
    [∀ i, IsOpenImmersion (u i)] (π : ∀ i, F.obj i ⟶ U i)
    (hn : ∀ {i j : I} (f : i ⟶ j), F.map f ≫ π j ≫ u j = π i ≫ u i)
    (hr : ∀ i j (x : F.obj i), (π i ≫ u i) x ∈ Set.range (u j) →
      ∃ (k : I) (f : k ⟶ i) (_ : k ⟶ j) (y : F.obj k), F.map f y = x) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ S) (A : ∀ i, F.obj i ⟶ Y),
      (∀ i, IsPullback (A i) (π i) q (u i)) ∧
      ∀ {i j : I} (f : i ⟶ j), F.map f ≫ A j = A i := by
  have : (F ⋙ Scheme.forget).IsLocallyDirected := by
    constructor
    intro i j k f g x y h
    change F.map f x = F.map g y at h
    have hx : (π i ≫ u i) x = (π j ≫ u j) y := by
      rw [← hn f, ← hn g]
      simp only [Scheme.Hom.comp_apply, h]
    obtain ⟨l, a, b, z, hz⟩ := hr i j x ⟨π j y, hx.symm⟩
    refine ⟨l, a, b, z, hz, ?_⟩
    apply (F.map g).isOpenEmbedding.injective
    change F.map g (F.map b z) = _
    rw [← Scheme.Hom.comp_apply, ← F.map_comp, Subsingleton.elim (b ≫ g) (a ≫ f),
      F.map_comp, Scheme.Hom.comp_apply, hz, h]
  let c : Cocone F := ⟨S, ⟨fun i => π i ≫ u i, fun i j f =>
    (hn f).trans (Category.comp_id _).symm⟩⟩
  refine ⟨colimit F, colimit.desc F c, colimit.ι F, ?_, fun f => colimit.w F f⟩
  intro i
  refine isPullback_of_opensRange_eq_preimage _ _ _ _ (colimit.ι_desc c i) ?_
  intro x hx
  obtain ⟨j, y, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
  change (colimit.desc F c) (colimit.ι F j y) ∈ Set.range (u i) at hx
  rw [← Scheme.Hom.comp_apply, colimit.ι_desc] at hx
  obtain ⟨k, f, g, z, rfl⟩ := hr j i y hx
  exact ⟨F.map g z, by rw [← Scheme.Hom.comp_apply, colimit.w, ← Scheme.Hom.comp_apply,
    colimit.w]⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_iso
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Equivariant gluing of pointed prestable families: an isomorphism between glued
ordered stars preserving the gluing maps and intertwining the maps to the targets
lifts uniquely to an isomorphism of pointed prestable families. -/
theorem bigJFixed_star_iso {S V V' : Scheme.{0}} {n k : ℕ}
    {q : V ⟶ S} {q' : V' ⟶ S}
    (G : PrestableMap q k) (H : PrestableMap q' k)
    (u : V ⟶ V') (hu : u ≫ q' = q)
    {X Y : Fin (n+1) → Scheme.{0}}
    (s : Fin n → (S ⟶ X 0)) (t : ∀ w : Fin n, S ⟶ X w.succ)
    (s' : Fin n → (S ⟶ Y 0)) (t' : ∀ w : Fin n, S ⟶ Y w.succ)
    (ι : ∀ i, X i ⟶ G.curve.total) (j : ∀ i, Y i ⟶ H.curve.total)
    (hi : ∀ w, s w ≫ ι 0 = t w ≫ ι w.succ)
    (hj : ∀ w, s' w ≫ j 0 = t' w ≫ j w.succ)
    (hQ : ∀ (Z : Scheme.{0}) (a : ∀ i, X i ⟶ Z), (∀ w, s w ≫ a 0 = t w ≫ a w.succ) →
      ∃! b : G.curve.total ⟶ Z, ∀ i, ι i ≫ b = a i)
    (hQ' : ∀ (Z : Scheme.{0}) (a : ∀ i, Y i ⟶ Z), (∀ w, s' w ≫ a 0 = t' w ≫ a w.succ) →
      ∃! b : H.curve.total ⟶ Z, ∀ i, j i ≫ b = a i)
    (e : ∀ i, X i ≅ Y i)
    (hs : ∀ w, s w ≫ (e 0).hom = s' w) (ht : ∀ w, t w ≫ (e w.succ).hom = t' w)
    (hf : ∀ i, ι i ≫ G.map ≫ u = (e i).hom ≫ j i ≫ H.map)
    (c : Fin k → Fin (n+1))
    (m : ∀ l, S ⟶ X (c l))
    (hmG : ∀ l, m l ≫ ι (c l) = G.curve.marking l)
    (hmH : ∀ l, m l ≫ (e (c l)).hom ≫ j (c l) = H.curve.marking l) :
    ∃! E : G.curve ≅ H.curve,
      (∀ i, ι i ≫ E.hom.hom = (e i).hom ≫ j i) ∧ E.hom.hom ≫ H.map = G.map ≫ u := by
  obtain ⟨E0, hE0, hE0uniq⟩ :=
    bigJFixed_clutch_iso (Q := G.curve.total) (Q' := H.curve.total)
      (S := S) (V := V) (V' := V') (n := n) (X := X) (Y := Y)
      s t s' t' ι j hi hj hQ hQ' G.map H.map u e hs ht hf
  have he_base : E0.hom ≫ H.curve.toBase = G.curve.toBase := by
    rw [← H.w, ← Category.assoc, hE0.2, Category.assoc, hu, G.w]
  have he_mark : ∀ l : Fin k, G.curve.marking l ≫ E0.hom = H.curve.marking l := by
    intro l
    rw [← hmG l, Category.assoc, hE0.1 (c l), hmH l]
  refine ⟨PointedPrestableFamily.isoMk E0 he_base he_mark, ⟨?_, ?_⟩, ?_⟩
  · intro i
    simpa only [PointedPrestableFamily.isoMk_hom_hom] using hE0.1 i
  · simpa only [PointedPrestableFamily.isoMk_hom_hom] using hE0.2
  · intro E hE
    let E' : G.curve.total ≅ H.curve.total :=
      { hom := E.hom.hom
        inv := E.inv.hom
        hom_inv_id := by
          have h := congrArg PointedPrestableFamily.Hom.hom E.hom_inv_id
          simpa only [PointedPrestableFamily.comp_hom, PointedPrestableFamily.id_hom] using h
        inv_hom_id := by
          have h := congrArg PointedPrestableFamily.Hom.hom E.inv_hom_id
          simpa only [PointedPrestableFamily.comp_hom, PointedPrestableFamily.id_hom] using h }
    have hhom : E.hom.hom = E0.hom := by
      have h := hE0uniq E' hE
      exact congrArg CategoryTheory.Iso.hom h
    refine CategoryTheory.Iso.ext ?_
    refine PointedPrestableFamily.hom_ext ?_
    rw [hhom]
    simp only [PointedPrestableFamily.isoMk_hom_hom]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_product
public import Mathlib.Algebra.Category.Ring.Constructions

public section
open CategoryTheory
open scoped TensorProduct
open Ideal.AssociatedGraded
namespace HodgeAtoms

/-- Pair two graded points over a specified degree-zero point of a
pushout over a field. The result is independent of a tensor product model. -/
theorem bigJFixed_graded_pushout {k A B C T : Type} [Field k] [CommRing A]
    [CommRing B] [CommRing C] [CommRing T]
    (a : k →+* A) (b : k →+* B) (l : A →+* C) (r : B →+* C)
    (sq : IsPushout (CommRingCat.ofHom a) (CommRingCat.ofHom b)
      (CommRingCat.ofHom l) (CommRingCat.ofHom r))
    (I : Ideal A) (J : Ideal B) (L : Ideal C) (eq : L = I.map l ⊔ J.map r)
    (hi : I ≤ L.comap l) (hj : J ≤ L.comap r)
    (z : C →+* T) (f : I.AssociatedGraded →+* T) (g : J.AssociatedGraded →+* T)
    (hf : ∀ x, f (algebraMap A _ x) = z (l x))
    (hg : ∀ y, g (algebraMap B _ y) = z (r y)) :
    ∃ φ : L.AssociatedGraded →+* T, φ.comp (Ideal.AssociatedGraded.map l hi) = f ∧
      φ.comp (Ideal.AssociatedGraded.map r hj) = g ∧
      φ.comp (algebraMap C L.AssociatedGraded) = z := by
  let := a.toAlgebra
  let := b.toAlgebra
  let := (z.comp (l.comp a)).toAlgebra
  have ht := CommRingCat.isPushout_tensorProduct k A B
  let e : C →+* A ⊗[k] B := (sq.isoIsPushout _ _ ht).hom.hom
  let u := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toRingHom
  let v := (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toRingHom
  have el : e.comp l = u := congrArg CommRingCat.Hom.hom (sq.inl_isoIsPushout_hom _ _ ht)
  have er : e.comp r = v := congrArg CommRingCat.Hom.hom (sq.inr_isoIsPushout_hom _ _ ht)
  have he : L.map e = I.map u ⊔ J.map v := by
    rw [eq, Ideal.map_sup, Ideal.map_map, Ideal.map_map, el, er]
  have hu : I ≤ (L.map e).comap u := Ideal.map_le_iff_le_comap.mp (he.symm ▸ le_sup_left)
  have hv : J ≤ (L.map e).comap v := Ideal.map_le_iff_le_comap.mp (he.symm ▸ le_sup_right)
  obtain ⟨p,hp,hq⟩ := bigJFixed_graded_product (k := k) I J (L.map e) he f g
    (fun x => hf (a x)) (fun y => (hg (b y)).trans (congrArg z
      (congrArg (fun m => m.hom y) sq.w.symm))) hu hv
  let φ := p.comp (Ideal.AssociatedGraded.map e (I := L) Ideal.le_comap_map)
  have h₁ : φ.comp (Ideal.AssociatedGraded.map l hi) = f := by
    apply RingHom.ext
    intro x
    change p (Ideal.AssociatedGraded.map e (I := L) Ideal.le_comap_map (Ideal.AssociatedGraded.map l hi x)) = _
    have h := Ideal.AssociatedGraded.map_comp e l (J := L) (K := L.map e)
      Ideal.le_comap_map hi (by rw [el]; exact hu)
    simp only [el] at h
    exact (congrArg p (RingHom.congr_fun h x)).trans (RingHom.congr_fun hp x)
  have h₂ : φ.comp (Ideal.AssociatedGraded.map r hj) = g := by
    apply RingHom.ext
    intro x
    change p (Ideal.AssociatedGraded.map e (I := L) Ideal.le_comap_map (Ideal.AssociatedGraded.map r hj x)) = _
    have h := Ideal.AssociatedGraded.map_comp e r (J := L) (K := L.map e)
      Ideal.le_comap_map hj (by rw [er]; exact hv)
    simp only [er] at h
    exact (congrArg p (RingHom.congr_fun h x)).trans (RingHom.congr_fun hq x)
  refine ⟨φ,h₁,h₂,?_⟩
  suffices CommRingCat.ofHom (φ.comp (algebraMap C L.AssociatedGraded)) = CommRingCat.ofHom z from
    congrArg CommRingCat.Hom.hom this
  apply sq.hom_ext
  · ext x
    change φ (algebraMap C L.AssociatedGraded (l x)) = z (l x)
    exact (congrArg φ (Ideal.AssociatedGraded.map_algebraMap l hi x)).symm.trans
      ((RingHom.congr_fun h₁ (algebraMap A _ x)).trans (hf x))
  · ext y
    change φ (algebraMap C L.AssociatedGraded (r y)) = z (r y)
    exact (congrArg φ (Ideal.AssociatedGraded.map_algebraMap r hj y)).symm.trans
      ((RingHom.congr_fun h₂ (algebraMap B _ y)).trans (hg y))

end HodgeAtoms

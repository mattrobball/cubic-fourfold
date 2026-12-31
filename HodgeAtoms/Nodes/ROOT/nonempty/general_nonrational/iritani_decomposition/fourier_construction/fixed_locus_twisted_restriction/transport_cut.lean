module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.remark_glued
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Transfer the separating square to the chosen total space of the
pullback family, retaining the actual inclusions of both pieces. -/
theorem bigJFixed_transport_cut {B C D : Scheme.{0}} (p : C ⟶ B) (q : D ⟶ B)
    (E : C ≅ D) (eq : E.hom ≫ q = p) (σ : B ⟶ C) (hs : σ ≫ p = 𝟙 _)
    (U : Fin 2 → C.Opens) (hd : Disjoint (U 0 : Set C) (U 1))
    (hc : (U 0 : Set C) ∪ U 1 = (Set.range σ)ᶜ)
    {X : Fin 2 → Scheme.{0}} (l : ∀ w, X w ⟶ C)
    (s : ∀ w, B ⟶ X w) (es : ∀ w, s w ≫ l w = σ)
    (pb : IsPullback (s 0) (s 1) (l 0) (l 1)) (po : IsPushout (s 0) (s 1) (l 0) (l 1))
    (pieces : ∀ w, ∃ _ : PrestableFamily (l w ≫ p),
      Set.range (s w) ⊆ (l w ≫ p).smoothLocus ∧
      ∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ l w = (U w).ι ∧
        Set.range e = (Set.range (s w))ᶜ) :
    let t := σ ≫ E.hom
    let j := fun w => l w ≫ E.hom
    ∃ V : Fin 2 → D.Opens, t ≫ q = 𝟙 _ ∧
      (Pairwise fun i k => Disjoint (V i : Set D) (V k)) ∧
      (V 0 : Set D) ∪ V 1 = (Set.range t)ᶜ ∧ (∀ w, s w ≫ j w = t) ∧
      IsPullback (s 0) (s 1) (j 0) (j 1) ∧ IsPushout (s 0) (s 1) (j 0) (j 1) ∧
      ∀ w, ∃ _ : PrestableFamily (j w ≫ q),
        Set.range (s w) ⊆ (j w ≫ q).smoothLocus ∧
        ∃ e : (V w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ j w = (V w).ι ∧
          Set.range e = (Set.range (s w))ᶜ := by
  intro t j
  let f := fun w => (U w).ι ≫ E.hom
  let V := fun w => (f w).opensRange
  have ran (w) : (V w : Set D) = E.hom '' (U w : Set C) := by
    change Set.range (E.hom ∘ (U w).ι) = _
    rw [Set.range_comp,(U w).range_ι]
  have dis : Disjoint (V 0 : Set D) (V 1) := by
    rw [ran,ran]
    rintro _ h k z hz
    obtain ⟨x,hx,rfl⟩ := h hz
    obtain ⟨y,hy,e⟩ := k hz
    exact Set.disjoint_left.mp hd hx (E.hom.injective e ▸ hy)
  refine ⟨V,by unfold t; rw [Category.assoc,eq,hs],?_,?_,?_,?_,?_,?_⟩
  · intro i k h
    fin_cases i <;> fin_cases k
    · exact (h rfl).elim
    · exact dis
    · exact dis.symm
    · exact (h rfl).elim
  · rw [ran,ran,← Set.image_union,hc]
    change _ = (Set.range (E.hom ∘ σ))ᶜ
    rw [Set.range_comp,Set.image_compl_eq (show Function.Bijective E.hom from ⟨E.hom.injective,E.hom.surjective⟩)]
  · intro w
    unfold j t
    rw [← Category.assoc,es]
  · exact pb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) E
      (by simp) (by simp) (by simp [j]) (by simp [j])
  · exact po.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) E
      (by simp) (by simp) (by simp [j]) (by simp [j])
  intro w
  obtain ⟨hp,sm,e,op,fac,co⟩ := pieces w
  rw [show j w ≫ q = l w ≫ p by simp [j,eq]]
  let b := (f w).isoOpensRange
  refine ⟨hp,sm,b.inv ≫ e,inferInstance,?_,?_⟩
  · unfold j
    rw [Category.assoc,← Category.assoc e,fac]
    exact (f w).isoOpensRange_inv_comp
  · exact (Function.Surjective.range_comp b.inv.surjective e).trans co
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Compatible sections of an fppf sheaf over a covering family glue to sections over the base. -/
@[blueprint "marked_curve_families_glue_sheaf_sections"]
theorem markedCurveFamilies_glueSheafSections (n : ℕ) {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T)
    (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (m : Fin n → ∀ i, yoneda.obj (U i) ⟶ X)
    (hbase : ∀ i j, m j i ≫ π = yoneda.map (f i))
    (hcompat : ∀ (j : Fin n) (V : Scheme.{u}) (q : V ⟶ T) (i k : ι)
        (g : V ⟶ U i) (h : V ⟶ U k)
        (hg : g ≫ f i = q) (hh : h ≫ f k = q),
        yoneda.map g ≫ m j i = yoneda.map h ≫ m j k) :
    ∃ s : Fin n → (yoneda.obj T ⟶ X),
      (∀ j, s j ≫ π = 𝟙 _) ∧
      ∀ i j, m j i = yoneda.map (f i) ≫ s j := by
  have hX' : Presieve.IsSheaf Scheme.fppfTopology X :=
    (isSheaf_iff_isSheaf_of_type _ _).1 hX
  have hsh : Presieve.IsSheafFor X (Presieve.ofArrows U f) :=
    hX'.isSheafFor (Presieve.ofArrows U f) hcover
  have hex : ∀ j, ∃ t : X.obj (op T), ∀ i, X.map (f i).op t = yonedaEquiv (m j i) := by
    intro j
    refine (((Presieve.isSheafFor_arrows_iff_pullbacks X f).mp hsh) (fun i => yonedaEquiv (m j i))
      ?_).exists
    intro i k
    have h := hcompat j (pullback (f i) (f k)) (pullback.fst (f i) (f k) ≫ f i) i k
      (pullback.fst (f i) (f k)) (pullback.snd (f i) (f k)) rfl pullback.condition.symm
    simp only [yonedaEquiv_naturality]
    exact congrArg yonedaEquiv h
  choose t ht using hex
  have hA : ∀ j i, yoneda.map (f i) ≫ yonedaEquiv.symm (t j) = m j i := by
    intro j i
    rw [yonedaEquiv_symm_naturality_left, ht j i, Equiv.symm_apply_apply]
  have hrep : Presieve.IsSeparatedFor (yoneda.obj T) (Presieve.ofArrows U f) :=
    ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj T)).isSheafFor
      (Presieve.ofArrows U f) hcover).isSeparatedFor
  refine ⟨fun j => yonedaEquiv.symm (t j), ?_, fun i j => (hA j i).symm⟩
  intro j
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply hrep.ext
  intro V h ⟨i⟩
  simp only [← NatTrans.naturality_apply, ht j i, ← yonedaEquiv_comp, yonedaEquiv_naturality,
    Category.comp_id, yonedaEquiv_yoneda_map, hbase]

end HodgeAtoms.Stack

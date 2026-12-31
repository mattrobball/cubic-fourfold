module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.rational_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_chain_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_transport
import TauCeti.AlgebraicGeometry.Birational.PartialIso
import TauCeti.AlgebraicGeometry.Birational.Composition

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Composing a rational map with two morphisms in turn is composing it with their composite. -/
theorem rationalMap_compHom_compHom {X Y Z W : Scheme.{u}} (f : X.RationalMap Y) (g : Y ⟶ Z)
    (h : Z ⟶ W) : (f.compHom g).compHom h = f.compHom (g ≫ h) := by
  obtain ⟨f, rfl⟩ := f.exists_rep
  simp only [← Scheme.RationalMap.compHom_toRationalMap]
  congr 1

/-- The rational map of a morphism followed by a morphism is the rational map of the composite. -/
theorem hom_toRationalMap_compHom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.toRationalMap.compHom g = (f ≫ g).toRationalMap := by
  rw [Scheme.Hom.toRationalMap, Scheme.Hom.toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap, Scheme.Hom.toPartialMap_compHom]

/-- Rational maps out of the target of a partial isomorphism `P` are determined by their
composites with `P`. -/
theorem partialIso_comp_cancel {X V Z : Scheme.{u}} [IsIntegral X] [IsIntegral V]
    (P : X.PartialIso V) {A B : V.RationalMap Z}
    (h : P.toRationalMap.comp A = P.toRationalMap.comp B) : A = B := by
  have e : ∀ C : V.RationalMap Z,
      C = P.symm.toRationalMap.comp (P.toRationalMap.comp C) := by
    intro C
    rw [← Scheme.RationalMap.comp_assoc]
    simp
  rw [e A, e B, h]

/-- Partial isomorphisms with the same rational map have inverses with the same rational map. -/
theorem partialIso_symm_toRationalMap_congr {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {P Q : X.PartialIso Y} (h : P.toRationalMap = Q.toRationalMap) :
    P.symm.toRationalMap = Q.symm.toRationalMap :=
  Scheme.PartialIso.eq_symm_toRationalMap_of_comp_eq_id Q P.symm.toRationalMap
    (by simp only [← h]; exact P.toRationalMap_comp_symm)

/-- If `P` followed by `h` is `G` as rational maps, then `P⁻¹` followed by `G` is `h`. -/
theorem partialIso_symm_compHom_of_compHom_eq {X V Z : Scheme.{u}} [IsIntegral X]
    [IsIntegral V] (P : X.PartialIso V) (h : V ⟶ Z) (G : X ⟶ Z)
    (hPh : P.toRationalMap.compHom h = G.toRationalMap) :
    P.symm.toRationalMap.compHom G = h.toRationalMap := by
  rw [← Scheme.RationalMap.comp_toRationalMap P.symm.toRationalMap G, ← hPh,
    ← Scheme.RationalMap.comp_toRationalMap P.toRationalMap h, ← Scheme.RationalMap.comp_assoc]
  simp

/-- If `P⁻¹` is the rational map of a morphism `f`, then `P` followed by `f ≫ G` is `G`. -/
theorem partialIso_compHom_of_symm_eq_hom {X V Z : Scheme.{u}} [IsIntegral X] [IsIntegral V]
    (P : X.PartialIso V) (f : V ⟶ X) (hf : P.symm.toRationalMap = f.toRationalMap)
    (G : X ⟶ Z) : P.toRationalMap.compHom (f ≫ G) = G.toRationalMap := by
  rw [← rationalMap_compHom_compHom, ← Scheme.RationalMap.comp_toRationalMap P.toRationalMap f,
    ← hf, Scheme.PartialIso.toRationalMap_comp_symm, Scheme.RationalMap.id_compHom]

/-- If `P` followed by `Q` is `ψ`, `Q` is the rational map of a morphism `f`, and `ψ` followed by
`G₂` is `G`, then `P` followed by `f ≫ G₂` is `G`. -/
theorem partialIso_compHom_of_comp_eq {X V Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral V]
    (P : X.PartialIso V) (Q : V.PartialIso Y) (ψ : X.RationalMap Y)
    (hPQ : P.toRationalMap.comp Q.toRationalMap = ψ) (f : V ⟶ Y)
    (hf : Q.toRationalMap = f.toRationalMap) (G₂ : Y ⟶ Z) (G : X ⟶ Z)
    (hψ : ψ.compHom G₂ = G.toRationalMap) :
    P.toRationalMap.compHom (f ≫ G₂) = G.toRationalMap := by
  rw [← rationalMap_compHom_compHom, ← Scheme.RationalMap.comp_toRationalMap P.toRationalMap f,
    ← hf, hPQ, hψ]

/-- One step `φ` of a chain of partial isomorphisms: if `P` followed by `h` and `P' = P φ`
followed by `h'` are both `G`, then `h` is `φ` followed by `h'`. -/
theorem partialIso_step_compHom {X V V' Z : Scheme.{u}} [IsIntegral X] [IsIntegral V]
    [IsIntegral V'] (P : X.PartialIso V) (P' : X.PartialIso V') (φ : V.PartialIso V')
    (hP' : P'.toRationalMap = (P.trans φ).toRationalMap) (G : X ⟶ Z) (h : V ⟶ Z) (h' : V' ⟶ Z)
    (hh : P.toRationalMap.compHom h = G.toRationalMap)
    (hh' : P'.toRationalMap.compHom h' = G.toRationalMap) :
    h.toRationalMap = φ.toRationalMap.compHom h' := by
  apply partialIso_comp_cancel P
  rw [Scheme.RationalMap.comp_toRationalMap P.toRationalMap h, hh,
    ← Scheme.RationalMap.comp_compHom, ← partialIso_trans_toRationalMap P φ _ rfl, ← hP', hh']

/-- Along a chain of partial isomorphisms `φ j` with `p (j+1) = p j φ j` and
`q j = φ j q (j+1)`, the composite `p j` then `q j` does not depend on `j`. -/
theorem partialIso_chain_comp_eq {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {m : ℕ}
    (V : Fin (m + 1) → Scheme.{u}) [∀ j, IsIntegral (V j)]
    (φ : ∀ j : Fin m, (V j.castSucc).PartialIso (V j.succ))
    (p : ∀ j, X.PartialIso (V j)) (q : ∀ j, (V j).PartialIso Y) (ψ : X.RationalMap Y)
    (hp : ∀ j : Fin m, (p j.succ).toRationalMap = ((p j.castSucc).trans (φ j)).toRationalMap)
    (hq : ∀ j : Fin m, (q j.castSucc).toRationalMap = ((φ j).trans (q j.succ)).toRationalMap)
    (hlast : (p (Fin.last m)).toRationalMap.comp (q (Fin.last m)).toRationalMap = ψ)
    (j : Fin (m + 1)) : (p j).toRationalMap.comp (q j).toRationalMap = ψ := by
  induction j using Fin.reverseInduction with
  | last => exact hlast
  | cast j ih =>
    have e : (p j.castSucc).toRationalMap.comp (φ j).toRationalMap =
        (p j.succ).toRationalMap :=
      (partialIso_trans_toRationalMap (p j.castSucc) (φ j) _ rfl).symm.trans (hp j).symm
    rw [hq j, partialIso_trans_toRationalMap (φ j) (q j.succ) _ rfl,
      ← Scheme.RationalMap.comp_assoc]
    simp only [e]
    exact ih

/-- One step `ρ` between stages: if `P⁻¹ P'` is `ρ`, `H` is `ρ` followed by `H'`, and `P⁻¹ φT` is
`H`, then `P'⁻¹ φT` is `H'`. -/
theorem partialIso_symm_trans_step {X A A' T : Scheme.{u}} [IsIntegral X] [IsIntegral A]
    [IsIntegral A'] (P : X.PartialIso A) (P' : X.PartialIso A') (φT : X.PartialIso T)
    (ρ : A.PartialIso A') (hP' : (P.symm.trans P').toRationalMap = ρ.toRationalMap)
    (H : A ⟶ T) (H' : A' ⟶ T) (hH : H.toRationalMap = ρ.toRationalMap.compHom H')
    (hP : (P.symm.trans φT).toRationalMap = H.toRationalMap) :
    (P'.symm.trans φT).toRationalMap = H'.toRationalMap := by
  have h1 : (P'.symm.trans P).toRationalMap = ρ.symm.toRationalMap := by
    have h2 := partialIso_symm_toRationalMap_congr hP'
    rw [partialIso_trans_symm_toRationalMap] at h2
    rw [partialIso_trans_toRationalMap P'.symm P _ rfl]
    exact h2
  rw [partialIso_symm_trans_split P' P φT, hP, hH]
  simp only [h1]
  rw [← Scheme.RationalMap.comp_toRationalMap ρ.toRationalMap H', ← Scheme.RationalMap.comp_assoc]
  simp

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Birational.Composition
import TauCeti.AlgebraicGeometry.Birational.PartialIso

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The rational-map identity behind one step of a factorization: for a partial isomorphism
`φ` over `B`, going along `a`, then `φ`, then back along `P` (which is the rational map of `b`),
then down to `B` along `b ≫ hb` is the same as `a ≫ ha`. -/
theorem toRationalMap_comp_through_partialIso
    {Z₁ Z₂ Wa Wb B : Scheme} [IsIntegral Z₁] [IsIntegral Z₂] [IsIntegral Wa] [IsIntegral Wb]
    (a : Z₁ ⟶ Wa) (b : Z₂ ⟶ Wb) (φ : Wa.PartialIso Wb) (P : Z₂.PartialIso Wb)
    (ha : Wa ⟶ B) (hb : Wb ⟶ B)
    (hφ : φ.iso.hom ≫ φ.target.ι ≫ hb = φ.source.ι ≫ ha)
    (hP : b.toRationalMap = P.toRationalMap)
    [a.toRationalMap.IsDominant] [φ.toRationalMap.IsDominant]
    [P.toRationalMap.IsDominant] [P.symm.toRationalMap.IsDominant] :
    (a.toRationalMap.comp (φ.toRationalMap.comp P.symm.toRationalMap)).comp
        (b ≫ hb).toRationalMap = (a ≫ ha).toRationalMap := by
  have h1 : (b ≫ hb).toRationalMap = P.toRationalMap.comp hb.toRationalMap := by
    rw [Scheme.RationalMap.comp_toRationalMap, ← hP]
    rfl
  have h2 : φ.toRationalMap.comp hb.toRationalMap = ha.toRationalMap := by
    rw [Scheme.RationalMap.comp_toRationalMap]
    change (φ.toPartialMap.compHom hb).toRationalMap = ha.toPartialMap.toRationalMap
    refine (Scheme.PartialMap.toRationalMap_eq_iff.mpr
      ⟨φ.source, φ.dense_source, le_top, le_rfl, ?_⟩).symm
    change Wa.homOfLE _ ≫ Wa.topIso.hom ≫ ha =
      Wa.homOfLE _ ≫ (φ.iso.hom ≫ φ.target.ι) ≫ hb
    rw [Category.assoc, hφ, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
  have h3 : P.symm.toRationalMap.comp (P.toRationalMap.comp hb.toRationalMap) =
      hb.toRationalMap := by
    have h4 : ∀ (s : Wb.RationalMap Wb) [s.IsDominant], s = Scheme.RationalMap.id Wb →
        s.comp hb.toRationalMap = hb.toRationalMap := by
      intro s _ hs
      subst hs
      exact Scheme.RationalMap.id_comp _
    rw [← Scheme.RationalMap.comp_assoc]
    exact h4 _ (Scheme.PartialIso.toRationalMap_symm_comp P)
  rw [h1, Scheme.RationalMap.comp_assoc, Scheme.RationalMap.comp_assoc, h3, h2,
    Scheme.RationalMap.comp_toRationalMap]
  rfl

end HodgeAtoms

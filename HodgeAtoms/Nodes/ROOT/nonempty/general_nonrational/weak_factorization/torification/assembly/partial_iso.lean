module

public import Mathlib.AlgebraicGeometry.Birational.Composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_piece_chain.toroidal_chain.rational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_birational

/-!
# Birational maps compatible with morphisms to a common target
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `r : Q' ⟶ Q` be an isomorphism over the open set `O`. Two morphisms from an integral scheme
to `Q'` that agree after composition with `r` and send some point into the preimage of `O` are
equal. -/
theorem eq_of_comp_eq_of_exists_mem {X Q' Q : Scheme.{u}} [IsIntegral X] [Q'.IsSeparated]
    (a b : X ⟶ Q') (r : Q' ⟶ Q) (O : Q.Opens) [IsIso (r ∣_ O)] (h : a ≫ r = b ≫ r)
    (hne : ∃ x, r (a x) ∈ O) : a = b := by
  let U : X.Opens := a ⁻¹ᵁ r ⁻¹ᵁ O
  have hdom : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense hne)
  refine ext_of_isDominant U.ι (eq_of_comp_eq_of_isIso_restrict r O _ _ ?_ fun z => z.2)
  rw [Category.assoc, Category.assoc, h]

/-- A partial isomorphism from a reduced scheme commutes with two morphisms to a separated
scheme exactly when its rational map does. -/
theorem partialIso_isOver_iff_compHom {X Y Z : Scheme.{u}} [IsReduced X] [Z.IsSeparated]
    (φ : X.PartialIso Y) (g : X ⟶ Z) (h : Y ⟶ Z) :
    φ.IsOver g h ↔ φ.toRationalMap.compHom h = g.toRationalMap := by
  constructor
  · intro e
    have : φ.toPartialMap.IsOver g h := ⟨e⟩
    exact Scheme.RationalMap.isOver_iff.mp inferInstance
  · intro e
    exact (Scheme.PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp
      (Scheme.RationalMap.isOver_iff.mpr e)).over

/-- Compatibility of a birational map with two morphisms to a separated scheme only depends on the
rational map. -/
theorem partialIso_isOver_of_toRationalMap_eq {X Y T : Scheme.{u}} [IsReduced X] [T.IsSeparated]
    {i j : X.PartialIso Y} (h : i.toRationalMap = j.toRationalMap) {g₁ : X ⟶ T} {g₂ : Y ⟶ T}
    (hi : i.IsOver g₁ g₂) : j.IsOver g₁ g₂ := by
  rw [partialIso_isOver_iff_compHom, ← h]
  exact (partialIso_isOver_iff_compHom i g₁ g₂).mp hi

/-- A birational map followed by its inverse is the identity. -/
theorem partialIso_toRationalMap_comp_symm {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (e : X.PartialIso Y) : e.toRationalMap.comp e.symm.toRationalMap = Scheme.RationalMap.id X :=
  (Scheme.RationalMap.toRationalMap_comp e.toPartialMap e.symm.toPartialMap).trans
    ((congrArg Scheme.PartialMap.toRationalMap e.toPartialMap_comp_symm).trans
      (Scheme.PartialMap.restrict_toRationalMap _ _ e.dense_source le_top))

/-- If the birational maps `j : Z₁ ⇢ Z₂` and `i : X₁ ⇢ X₂` commute with the dominant rational map
`h : Z₁ ⇢ X₁` and the birational map `e : Z₂ ⇢ X₂`, then `j` is `h` followed by `i` and the inverse
of `e`. -/
theorem toRationalMap_eq_comp_symm {Z₁ Z₂ X₁ X₂ : Scheme.{u}} [IsIntegral Z₁] [IsIntegral Z₂]
    [IsIntegral X₁] [IsIntegral X₂] (j : Z₁.PartialIso Z₂) (i : X₁.PartialIso X₂)
    (h : Z₁.RationalMap X₁) [h.IsDominant] (e : Z₂.PartialIso X₂)
    (H : j.toRationalMap.comp e.toRationalMap = h.comp i.toRationalMap) :
    j.toRationalMap = h.comp (i.toRationalMap.comp e.symm.toRationalMap) := by
  have comp_congr : ∀ (r r' : Z₁.RationalMap X₂) [r.IsDominant] [r'.IsDominant], r = r' →
      r.comp e.symm.toRationalMap = r'.comp e.symm.toRationalMap := by
    intro r r' _ _ h
    subst h
    rfl
  have h1 := comp_congr _ _ H
  rw [Scheme.RationalMap.comp_assoc, Scheme.RationalMap.comp_assoc,
    partialIso_toRationalMap_comp_symm, Scheme.RationalMap.comp_id] at h1
  exact h1

/-- An isomorphism followed by its inverse is the identity as a rational map. -/
private theorem iso_toRationalMap_comp {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (k : X ≅ Y) : k.hom.toRationalMap.comp k.inv.toRationalMap = Scheme.RationalMap.id X := by
  rw [Scheme.RationalMap.comp_toRationalMap, hom_toRationalMap_compHom, k.hom_inv_id]

/-- The inverse of an isomorphism followed by the isomorphism is the identity as a rational map. -/
private theorem iso_inv_toRationalMap_comp {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (k : X ≅ Y) : k.inv.toRationalMap.comp k.hom.toRationalMap = Scheme.RationalMap.id Y :=
  iso_toRationalMap_comp k.symm

/-- Let the birational maps `o : A₁ ⇢ A₂` and `φ : B₁ ⇢ B₂` correspond under isomorphisms `k₁` and
`k₂`. If `o` is compatible with morphisms `g₁` and `g₂` to a separated scheme, then `φ` is
compatible with the corresponding morphisms. -/
theorem partialIso_isOver_of_iso {A₁ A₂ B₁ B₂ S : Scheme.{u}} [IsIntegral A₁] [IsIntegral A₂]
    [IsIntegral B₁] [IsIntegral B₂] [S.IsSeparated] (k₁ : A₁ ≅ B₁) (k₂ : A₂ ≅ B₂)
    (o : A₁.PartialIso A₂) (φ : B₁.PartialIso B₂)
    (H : o.toRationalMap.comp k₂.hom.toRationalMap = k₁.hom.toRationalMap.comp φ.toRationalMap)
    {g₁ : A₁ ⟶ S} {g₂ : A₂ ⟶ S} (h : o.IsOver g₁ g₂) : φ.IsOver (k₁.inv ≫ g₁) (k₂.inv ≫ g₂) := by
  have t₁ : IsIso (k₁.inv ∣_ (⊤ : A₁.Opens)) := inferInstance
  have t₂ : IsIso (k₂.inv ∣_ (⊤ : A₂.Opens)) := inferInstance
  obtain ⟨j, hj, hc⟩ := exists_partialIso_lift k₁.inv k₂.inv ⊤ ⟨genericPoint A₁, trivial⟩ t₁ ⊤
    ⟨genericPoint A₂, trivial⟩ t₂ o
  refine partialIso_isOver_of_toRationalMap_eq ?_ (hj g₁ g₂ h)
  have comp_congr : ∀ (r r' : B₁.RationalMap A₂) [r.IsDominant] [r'.IsDominant], r = r' →
      r.comp k₂.hom.toRationalMap = r'.comp k₂.hom.toRationalMap := by
    intro r r' _ _ h
    subst h
    rfl
  have h1 := comp_congr _ _ hc
  rw [Scheme.RationalMap.comp_assoc, Scheme.RationalMap.comp_assoc, H,
    iso_inv_toRationalMap_comp k₂, Scheme.RationalMap.comp_id,
    ← Scheme.RationalMap.comp_assoc] at h1
  have comp_congr' : ∀ (r r' : B₁.RationalMap B₁) [r.IsDominant] [r'.IsDominant], r = r' →
      r.comp φ.toRationalMap = r'.comp φ.toRationalMap := by
    intro r r' _ _ h
    subst h
    rfl
  exact h1.trans ((comp_congr' _ _ (iso_inv_toRationalMap_comp k₁)).trans
    (Scheme.RationalMap.id_comp _))

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The birational map between the end quotients of a cobordism over a common target
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- Let `r₁` and `r₂` be the corestrictions to open subschemes of two morphisms `f₁` and `f₂`, with
`f₁` onto its open subscheme, and let `e` be a morphism of the open subschemes over which they
correspond. Then `e` is compatible with morphisms `g₁` and `g₂` to a separated scheme with
`f₁ ≫ g₁ = f₂ ≫ g₂`. -/
private theorem comp_eq_of_corestrict {Z Q₁ Q₂ Y : Scheme} [IsReduced Q₁] [Y.IsSeparated]
    {O₁ : Q₁.Opens} {O₂ : Q₂.Opens} {e : O₁.toScheme ⟶ O₂.toScheme} {r₁ : Z ⟶ O₁.toScheme}
    {r₂ : Z ⟶ O₂.toScheme} {f₁ : Z ⟶ Q₁} {f₂ : Z ⟶ Q₂} (h1 : r₁ ≫ e = r₂) (h2 : r₁ ≫ O₁.ι = f₁)
    (h3 : r₂ ≫ O₂.ι = f₂) (hs : ∀ y ∈ O₁, ∃ z, f₁ z = y) (g₁ : Q₁ ⟶ Y) (g₂ : Q₂ ⟶ Y)
    (h : f₁ ≫ g₁ = f₂ ≫ g₂) : e ≫ O₂.ι ≫ g₂ = O₁.ι ≫ g₁ := by
  subst h1 h2 h3
  have hsurj : Surjective r₁ := by
    refine ⟨fun y => ?_⟩
    obtain ⟨z, hz⟩ := hs y.1 y.2
    exact ⟨z, Subtype.ext hz⟩
  refine ext_of_isDominant r₁ ?_
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← h]

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Let `g₁` and `g₂` be morphisms from the two end quotients of a birational cobordism to a
separated scheme whose compositions with the quotient morphisms agree on the intersection of the two
end open sets. Then the birational map between the end quotients is compatible with `g₁` and
`g₂`. -/
theorem BirationalCobordism.overlap_iso_comp {V : Scheme} {v : V ⟶ 𝐒} [IsIntegral V]
    [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    {normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)} [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} {x₁ : X₁ ⟶ 𝐒} {x₂ : X₂ ⟶ 𝐒} [IsIntegral X₁] [IsSeparated x₁]
    [LocallyOfFiniteType x₁] [QuasiCompact x₁] [IsIntegral X₂] [IsSeparated x₂]
    [LocallyOfFiniteType x₂] [QuasiCompact x₂] {φ : X₁.PartialIso X₂} {hφ : φ.IsOver x₁ x₂}
    (cob : BirationalCobordism v normal x₁ x₂ φ hφ) {Y : Scheme} [Y.IsSeparated]
    (g₁ : cob.Qminus ⟶ Y) (g₂ : cob.Qplus ⟶ Y)
    (h : V.homOfLE (show cob.sourceOpen ⊓ cob.targetOpen ≤ cob.sourceOpen from inf_le_left) ≫
        cob.piMinus.left ≫ g₁ =
      V.homOfLE (show cob.sourceOpen ⊓ cob.targetOpen ≤ cob.targetOpen from inf_le_right) ≫
        cob.piPlus.left ≫ g₂) :
    let overlap := (quotients v normal).2.2.2 cob.sourceOpen cob.targetOpen cob.sourceOpen_nonempty
      cob.targetOpen_nonempty cob.sourceOpen_invariant cob.targetOpen_invariant cob.qminus cob.qplus
      cob.piMinus cob.piPlus cob.geometricMinus cob.geometricPlus cob.overlapOpenMinus
      cob.overlapOpenPlus cob.theta cob.theta_compatible
    overlap.1.iso.hom ≫ overlap.1.target.ι ≫ g₂ = overlap.1.source.ι ≫ g₁ := by
  intro overlap
  have hint : IsIntegral cob.Qminus := cob.geometricMinus.1
  obtain ⟨h1, h2, h3⟩ := overlap.2.property.2.2.2.2.2.2
  refine comp_eq_of_corestrict h1 h2 h3 ?_ g₁ g₂
    ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x.1, x.2, hx⟩, congrArg cob.piMinus.left (Subtype.ext (V.homOfLE_apply _ _))⟩

end HodgeAtoms

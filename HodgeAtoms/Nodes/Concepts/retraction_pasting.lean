module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Iso

public section

namespace HodgeAtoms

open CategoryTheory

/-- A pasting of isomorphisms. Two families `a = 1, 2` of pentagons `p_a` and naturality
squares `n_a` with common last edges, one naturality square `nc` between them and one relation
`cells` between the outer edges give the same isomorphism from `P₁` to `R`. -/
@[blueprint "retraction_pasting"]
theorem retraction_pasting {𝒞 : Type*} [Category 𝒞]
    {X₁ X₂ X₀ Y₁ Y₂ Z₁ Z₂ P₁ P₂ Q₁ Q₂ U₁ U₂ U₀ R : 𝒞}
    {ca₁ : X₁ ≅ Y₁} {C₁ : Y₁ ≅ Z₁} {K₁ : Z₁ ≅ P₁} {A₁ : P₁ ≅ Q₁} {M₁ : X₁ ≅ U₁} {N₁ : U₁ ≅ Q₁}
    {ca₂ : X₂ ≅ Y₂} {C₂ : Y₂ ≅ Z₂} {K₂ : Z₂ ≅ P₂} {A₂ : P₂ ≅ Q₂} {M₂ : X₂ ≅ U₂} {N₂ : U₂ ≅ Q₂}
    {w₁ : X₁ ≅ X₀} {W₁ : U₁ ≅ U₀} {w₂ : X₂ ≅ X₀} {W₂ : U₂ ≅ U₀} {M₀ : X₀ ≅ U₀} {I : U₀ ≅ R}
    {cc : Y₁ ≅ Y₂} {cz : Z₁ ≅ Z₂} {E₁ : Q₁ ≅ R} {E₂ : Q₂ ≅ R} {B : P₁ ≅ P₂}
    (p₁ : ca₁ ≪≫ C₁ ≪≫ K₁ ≪≫ A₁ = M₁ ≪≫ N₁) (p₂ : ca₂ ≪≫ C₂ ≪≫ K₂ ≪≫ A₂ = M₂ ≪≫ N₂)
    (n₁ : w₁ ≪≫ M₀ = M₁ ≪≫ W₁) (n₂ : w₂ ≪≫ M₀ = M₂ ≪≫ W₂)
    (nc : C₁ ≪≫ cz = cc ≪≫ C₂)
    (cells : w₁ = ca₁ ≪≫ cc ≪≫ ca₂.symm ≪≫ w₂)
    (hE₁ : E₁ = N₁.symm ≪≫ W₁ ≪≫ I) (hE₂ : E₂ = N₂.symm ≪≫ W₂ ≪≫ I)
    (hB : B = K₁.symm ≪≫ cz ≪≫ K₂) :
    A₁ ≪≫ E₁ = B ≪≫ A₂ ≪≫ E₂ := by
  subst hE₁ hE₂ hB
  have p₁' : ca₁.hom ≫ C₁.hom ≫ K₁.hom ≫ A₁.hom = M₁.hom ≫ N₁.hom := congrArg Iso.hom p₁
  have p₂' : ca₂.hom ≫ C₂.hom ≫ K₂.hom ≫ A₂.hom = M₂.hom ≫ N₂.hom := congrArg Iso.hom p₂
  have n₁' : w₁.hom ≫ M₀.hom = M₁.hom ≫ W₁.hom := congrArg Iso.hom n₁
  have n₂' : w₂.hom ≫ M₀.hom = M₂.hom ≫ W₂.hom := congrArg Iso.hom n₂
  have nc' : C₁.hom ≫ cz.hom = cc.hom ≫ C₂.hom := congrArg Iso.hom nc
  have c' : w₁.hom = ca₁.hom ≫ cc.hom ≫ ca₂.inv ≫ w₂.hom := congrArg Iso.hom cells
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  have hA₁ : A₁.hom = K₁.inv ≫ C₁.inv ≫ ca₁.inv ≫ M₁.hom ≫ N₁.hom := by
    rw [← p₁']; simp
  have hA₂ : A₂.hom = K₂.inv ≫ C₂.inv ≫ ca₂.inv ≫ M₂.hom ≫ N₂.hom := by
    rw [← p₂']; simp
  have hcz : cz.hom = C₁.inv ≫ cc.hom ≫ C₂.hom := by
    rw [← nc']; simp
  rw [hA₁, hA₂, hcz]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% n₁', ← reassoc_of% n₂', c']
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end HodgeAtoms

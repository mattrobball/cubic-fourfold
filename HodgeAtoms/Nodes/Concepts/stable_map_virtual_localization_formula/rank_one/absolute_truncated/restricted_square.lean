module

public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_square_paste_exact
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell

/-!
# Restricting the source of a base change square
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let `X' ⟶ B'` be the base change of `X ⟶ B` along `B' ⟶ B`, and let `U' ⟶ X'` be the base
change of `U ⟶ X` along `X' ⟶ X`. Then `U' ⟶ B'` is the base change of `U ⟶ B`, with the pasted
2-cell. -/
theorem isObstructionBaseChangeSquare_restrict {S : Scheme.{u}}
    {X X' B B' U U' : StackOver S}
    {p : StackOver.Hom X B} {p' : StackOver.Hom X' B'}
    {g : StackOver.Hom X' X} {f : StackOver.Hom B' B}
    {e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ f.left}
    (h : IsObstructionBaseChangeSquare p p' g f e)
    {m : StackOver.Hom U X} {n : StackOver.Hom U' X'} {g' : StackOver.Hom U' U}
    {θ : Cell(U'.X, X.X; g'.left.vcomp m.left, n.left.vcomp g.left)}
    (hθ : IsTwoCartesianWithCell m.left g.left g'.left n.left θ) :
    IsObstructionBaseChangeSquare
      (@CategoryStruct.comp (Over (schemeStack S)) _ U.toOver X.toOver B.toOver m p)
      (@CategoryStruct.comp (Over (schemeStack S)) _ U'.toOver X'.toOver B'.toOver n p') g' f
      ((Bicategory.associator (B := SchPseudofunctor.{u}) g'.left m.left p.left).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ p.left ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) n.left g.left p.left ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) n.left e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) n.left p'.left f.left).symm) := by
  obtain ⟨sq₁, hA₁, hf₁, hs₁, hc₁⟩ := h
  obtain ⟨sq₂, hA₂, hf₂, hs₂, hc₂⟩ := hθ.exists_square
  obtain ⟨tq₁, kA₁, kf₁, ks₁, kc₁⟩ := twoCartesianSquare_swap_exact sq₁
  obtain ⟨tq₂, kA₂, kf₂, ks₂, kc₂⟩ := twoCartesianSquare_swap_exact sq₂
  have cell_symm : ∀ {F G : SchPseudofunctor.{u}} {F' : SchPseudofunctor.{u}} (_ : F = F')
      {a b : F ⟶ G} {a' b' : F' ⟶ G} (_ : HEq a a') (_ : HEq b b') (x : a ≅ b) (y : a' ≅ b'),
      HEq x y → HEq x.symm y.symm := by
    rintro F G _ rfl a b _ _ ⟨⟩ ⟨⟩ x y ⟨⟩
    rfl
  have comp_heq : ∀ {F F' G H : SchPseudofunctor.{u}} (_ : F = F') {a : F ⟶ G} {a' : F' ⟶ G}
      (_ : HEq a a') (b : G ⟶ H), HEq (a ≫ b) (a' ≫ b) := by
    rintro F _ G H rfl a _ ⟨⟩ b
    rfl
  obtain ⟨sq, hA, hf, hs, hc⟩ := twoCartesianSquare_paste_exact (A := X'.X) (A' := U'.X)
    (top := p'.left) (left := g.left) (right := f.left) (bottom := p.left)
    (mA := n.left) (left' := g'.left) (mC := m.left)
    tq₁ (kA₁.trans hA₁) (kf₁.trans hs₁) (ks₁.trans hf₁)
    tq₂ (kA₂.trans hA₂) (kf₂.trans hs₂) (ks₂.trans hf₂)
    e.symm (kc₁.trans (cell_symm hA₁ (comp_heq hA₁ hf₁ _) (comp_heq hA₁ hs₁ _) _ _ hc₁))
    θ.symm (kc₂.trans (cell_symm hA₂ (comp_heq hA₂ hf₂ _) (comp_heq hA₂ hs₂ _) _ _ hc₂))
  obtain ⟨tq, kA, kf, ks, kc⟩ := twoCartesianSquare_swap_exact sq
  refine ⟨tq, kA.trans hA, kf.trans hs, ks.trans hf, kc.trans ?_⟩
  refine (cell_symm hA (comp_heq hA hf _) (comp_heq hA hs _) _ _ hc).trans (heq_of_eq ?_)
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv]
  rfl

end HodgeAtoms

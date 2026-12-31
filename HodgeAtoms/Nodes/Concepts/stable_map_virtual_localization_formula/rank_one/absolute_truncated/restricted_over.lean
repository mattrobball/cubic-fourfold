module

public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.open_common
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_class

/-!
# Restrictions of obstruction theories for maps of stacks over a scheme
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "comp(" X ", " Y ", " Z "; " f ", " g ")" =>
  @CategoryStruct.comp (Over (schemeStack _)) _ (StackOver.toOver X) (StackOver.toOver Y)
    (StackOver.toOver Z) f g

/-- A relative perfect obstruction theory restricts along a representable étale map of stacks over a
scheme, over the same base and with the same ranks. -/
theorem exists_etaleRestriction_over {S : Scheme.{u}} {Y C Z : StackOver S} {f : StackOver.Hom Y C}
    {hY : IsDeligneMumford Y.X} (hZ : IsDeligneMumford Z.X) {hC : IsAlgebraicStack C.X}
    (F : RelativePerfectObstructionTheory f.left hY hC)
    (j : StackOver.Hom Z Y) (hj : IsRepresentableWith (HoldsViaSome @Etale) j.left) :
    ∃ G : RelativePerfectObstructionTheory (comp(Z, Y, C; j, f)).left hZ hC,
      Nonempty (F.Pullback G j.left (𝟙 C.X.toSchPseudofunctor : StackInGroupoids.Hom C.X C.X)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j.left.vcomp f.left)).symm) ∧
      ∀ s₁ s₀ : ℕ, F.HasRanks s₁ s₀ → G.HasRanks s₁ s₀ :=
  exists_etaleRestriction (f := f.left) hZ F j.left hj

/-- The common pullback of two restricted obstruction theories, for maps of stacks over a scheme. -/
theorem exists_restrictedCommonPullback_over {S : Scheme.{u}}
    {Y₁ Y₂ Y C₁ C₂ C Z₁ Z₂ Z : StackOver S}
    {f₁ : StackOver.Hom Y₁ C₁} {f₂ : StackOver.Hom Y₂ C₂} {f : StackOver.Hom Y C}
    {hY₁ : IsDeligneMumford Y₁.X} {hY₂ : IsDeligneMumford Y₂.X} {hY : IsDeligneMumford Y.X}
    {hZ₁ : IsDeligneMumford Z₁.X} {hZ₂ : IsDeligneMumford Z₂.X} (hZ : IsDeligneMumford Z.X)
    {hC₁ : IsAlgebraicStack C₁.X} {hC₂ : IsAlgebraicStack C₂.X} {hC : IsAlgebraicStack C.X}
    (E₁ : RelativePerfectObstructionTheory f₁.left hY₁ hC₁)
    (E₂ : RelativePerfectObstructionTheory f₂.left hY₂ hC₂)
    (F : RelativePerfectObstructionTheory f.left hY hC)
    {k₁ : StackOver.Hom Y Y₁} {l₁ : StackOver.Hom C C₁}
    {e₁ : Cell(Y.X, C₁.X; k₁.left.vcomp f₁.left, f.left.vcomp l₁.left)}
    (a₁ : E₁.Pullback F k₁.left l₁.left e₁)
    {k₂ : StackOver.Hom Y Y₂} {l₂ : StackOver.Hom C C₂}
    {e₂ : Cell(Y.X, C₂.X; k₂.left.vcomp f₂.left, f.left.vcomp l₂.left)}
    (a₂ : E₂.Pullback F k₂.left l₂.left e₂)
    {j₁ : StackOver.Hom Z₁ Y₁} {j₂ : StackOver.Hom Z₂ Y₂}
    (E₁' : RelativePerfectObstructionTheory (comp(Z₁, Y₁, C₁; j₁, f₁)).left hZ₁ hC₁)
    (E₂' : RelativePerfectObstructionTheory (comp(Z₂, Y₂, C₂; j₂, f₂)).left hZ₂ hC₂)
    (b₁ : E₁.Pullback E₁' j₁.left (𝟙 C₁.X.toSchPseudofunctor : StackInGroupoids.Hom C₁.X C₁.X)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j₁.left.vcomp f₁.left)).symm)
    (b₂ : E₂.Pullback E₂' j₂.left (𝟙 C₂.X.toSchPseudofunctor : StackInGroupoids.Hom C₂.X C₂.X)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (j₂.left.vcomp f₂.left)).symm)
    (j : StackOver.Hom Z Y) (hj : IsRepresentableWith (HoldsViaSome @Etale) j.left)
    (k₁' : StackOver.Hom Z Z₁) (k₂' : StackOver.Hom Z Z₂)
    (θ₁ : Cell(Z.X, Y₁.X; k₁'.left.vcomp j₁.left, j.left.vcomp k₁.left))
    (θ₂ : Cell(Z.X, Y₂.X; k₂'.left.vcomp j₂.left, j.left.vcomp k₂.left)) :
    ∃ G : RelativePerfectObstructionTheory (comp(Z, Y, C; j, f)).left hZ hC,
      Nonempty (E₁'.Pullback G k₁'.left l₁.left
        ((Bicategory.associator (B := SchPseudofunctor.{u}) k₁'.left j₁.left f₁.left).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ₁ f₁.left ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j.left k₁.left f₁.left ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j.left e₁ ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) j.left f.left l₁.left).symm)) ∧
      Nonempty (E₂'.Pullback G k₂'.left l₂.left
        ((Bicategory.associator (B := SchPseudofunctor.{u}) k₂'.left j₂.left f₂.left).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ₂ f₂.left ≪≫
          Bicategory.associator (B := SchPseudofunctor.{u}) j.left k₂.left f₂.left ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j.left e₂ ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{u}) j.left f.left l₂.left).symm)) ∧
      ∀ s₁ s₀ : ℕ, F.HasRanks s₁ s₀ → G.HasRanks s₁ s₀ :=
  exists_restrictedCommonPullback (f₁ := f₁.left) (f₂ := f₂.left) (f := f.left) hZ E₁ E₂ F a₁ a₂
    (j₁ := j₁.left) (j₂ := j₂.left) E₁' E₂' b₁ b₂ j.left hj k₁'.left k₂'.left θ₁ θ₂

/-- A pullback over the identity of the base is a pullback over a self-equivalence of the base which
commutes, up to isomorphism, with a given map out of the base. -/
theorem exists_pullback_over_equiv {X X' B W : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B} {p' : StackInGroupoids.Hom X' B}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'} {hB : IsAlgebraicStack B}
    {E : RelativePerfectObstructionTheory p hX hB} {E' : RelativePerfectObstructionTheory p' hX' hB}
    {g : StackInGroupoids.Hom X' X}
    {e : Cell(X', B; g.vcomp p, p'.vcomp (𝟙 B.toSchPseudofunctor : StackInGroupoids.Hom B B))}
    (pull : E.Pullback E' g (𝟙 B.toSchPseudofunctor : StackInGroupoids.Hom B B) e)
    (s : StackInGroupoids.Hom B W) :
    ∃ (l : StackInGroupoids.Hom B B) (_ : l.IsFiberwiseEquiv)
      (_ : Nonempty (Cell(B, W; l.vcomp s, s)))
      (e : (g ≫ p : X'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ p' ≫ l),
      Nonempty (E.Pullback E' g l e) :=
  ⟨𝟙 B.toSchPseudofunctor, StackInGroupoids.Hom.isFiberwiseEquiv_id _,
    ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{u}) s⟩, e, ⟨pull⟩⟩

/-- The virtual class of the pullback of an obstruction theory along an open immersion, over the same
base and with the same ranks, is the open restriction of the virtual class. -/
theorem openChowRestriction_virtualClass_of_pullback {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r s : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (hj : representableOpenImmersion X.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left)
    (p : StackOver.Hom X B) (f : StackOver.Hom U B)
    {e : Cell(U.X, B.X; j.left.vcomp p.left,
      f.left.vcomp (𝟙 B.X.toSchPseudofunctor : StackInGroupoids.Hom B.X B.X))}
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory f.left hU.1 hB.1)
    (W : BehrendFantechiConeWitness hX hB p E r s) (V : BehrendFantechiConeWitness hU hB f F r s)
    (pull : E.Pullback F j.left (𝟙 B.X.toSchPseudofunctor : StackInGroupoids.Hom B.X B.X) e) :
    openChowRestriction hU hX j hj _ (behrendFantechiVirtualClass hX hB p E W) =
      behrendFantechiVirtualClass hU hB f F V :=
  (bigJFixed_open_class hX hU hB j hj p f e E F W V ⟨pull.comparison, pull.commutes⟩ rfl).trans rfl

end HodgeAtoms

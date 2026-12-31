module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_stage.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.agree
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.stage.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.assembly.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.stage_cotangent
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- Two termwise marked descents of one obstruction theory, on stages with a
common cover on which their transitions agree and which is Cartesian and flat
over the common base, have a presented comparison on the common stage. -/
theorem AbsoluteMixedStageModel.onCommonCover_of_termwise
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {M X Y Z B C D : StackOver S}
    {act : DmStackGroupAction (G := G) M.X M.toBase}
    {actS : DmStackGroupAction (G := G) (schemeStack S) (𝟙 (schemeStack S).toSchPseudofunctor)}
    {mor : EquivariantDmStackMorphism M.X (schemeStack S) M.toBase
      (𝟙 (schemeStack S).toSchPseudofunctor) M.toBase act actS}
    (hM : IsDeligneMumford M.X) (hGM : IsDeligneMumford (groupSchemeActionProduct G M).X)
    {hS : IsAlgebraicStack (schemeStack S)}
    {hGS : IsAlgebraicStack (groupSchemeActionProduct G
      (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)).X}
    {hFlat : Flat G.hom}
    (Ob : EquivariantPerfectObstructionTheory (X := M)
      (Y := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩) mor hM hS hGM hGS hFlat)
    {p : StackOver.Hom X B} {q : StackOver.Hom Y C} {t : StackOver.Hom Z D}
    {hX : IsDeligneMumford X.X} {hY : IsDeligneMumford Y.X}
    {hB : IsAlgebraicStack B.X} {hC : IsAlgebraicStack C.X}
    {U V W U₁ U₂ T : StackInGroupoids.{0}} {s : StackInGroupoids.Hom U X.X}
    {r : StackInGroupoids.Hom V Y.X}
    (N : AbsoluteMixedStageModel p.left hX hB s) (N' : AbsoluteMixedStageModel q.left hY hC r)
    (hZ : IsDeligneMumford Z.X) (hD : IsAlgebraicStack D.X)
    (g : StackOver.Hom Z X) (i : StackOver.Hom D B)
    (f : StackOver.Hom Z Y) (l : StackOver.Hom D C)
    (e : (g.left ≫ p.left : St Z.X ⟶ St B.X) ≅ t.left ≫ i.left)
    (d : (f.left ≫ q.left : St Z.X ⟶ St C.X) ≅ t.left ≫ l.left)
    (π : StackInGroupoids.Hom W Z.X) (hW : IsDeligneMumford W)
    (hπ : IsRepresentableWith (fun _ _ _ => True) π)
    {A : Scheme.{0}} (a : StackInGroupoids.Hom (schemeStack A) W)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (a.vcomp π))
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) (a.vcomp π))
    {p₁ : StackInGroupoids.Hom U M.X} {p₂ : StackInGroupoids.Hom V M.X}
    {O₁ : DmTorsorActionOverlap s p₁ act} {O₂ : DmTorsorActionOverlap r p₂ act}
    (hU₁ : IsAlgebraicStack U₁) (hU₂ : IsAlgebraicStack U₂)
    {r₁ : St U ⟶ St U₁} {b₁ : St U₁ ⟶ St B.X} {t₁ : St U₁ ⟶ St (schemeStack S)}
    (cell₁ : (s ≫ p.left : St U ⟶ St B.X) ≅ r₁ ≫ b₁)
    (e₁ : (p₁ ≫ M.toBase : St U ⟶ St (schemeStack S)) ≅ r₁ ≫ t₁)
    (C₁ : RelativeDmCotangentPresentation r₁)
    {r₂ : St V ⟶ St U₂} {b₂ : St U₂ ⟶ St C.X} {t₂ : St U₂ ⟶ St (schemeStack S)}
    (cell₂ : (r ≫ q.left : St V ⟶ St C.X) ≅ r₂ ≫ b₂)
    (e₂ : (p₂ ≫ M.toBase : St V ⟶ St (schemeStack S)) ≅ r₂ ≫ t₂)
    (C₂ : RelativeDmCotangentPresentation r₂)
    (hco₁ : termwiseStageComparisons s p₁ act O₁ hM N.hP hX hGM Ob hB hU₁ p.left r₁ b₁ t₁
      cell₁ e₁ C₁ N)
    (hco₂ : termwiseStageComparisons r p₂ act O₂ hM N'.hP hY hGM Ob hC hU₂ q.left r₂ b₂ t₂
      cell₂ e₂ C₂ N')
    {h : St W ⟶ St T} {b' : St T ⟶ St D.X} (cell' : (π ≫ t.left : St W ⟶ St D.X) ≅ h ≫ b')
    (hT : IsAlgebraicStack T) (hflat : IsRepresentableWith (HoldsViaSome @Flat) b')
    (hcart : IsTwoCartesianWithCell t.left b' π h cell')
    {u : St W ⟶ St U} {v : St W ⟶ St V} {ρ₁ : St T ⟶ St U₁} {ρ₂ : St T ⟶ St U₂}
    (c₁ : u ≫ r₁ ≅ h ≫ ρ₁) (c₂ : v ≫ r₂ ≅ h ≫ ρ₂)
    (σ₁ : (π ≫ g.left : St W ⟶ St X.X) ≅ u ≫ s) (σ₂ : (π ≫ f.left : St W ⟶ St Y.X) ≅ v ≫ r)
    (β₁ : b' ≫ i.left ≅ ρ₁ ≫ b₁) (β₂ : b' ≫ l.left ≅ ρ₂ ≫ b₂) (β₀ : ρ₂ ≫ t₂ ≅ ρ₁ ≫ t₁)
    (thin₁ : ∀ {x y : St W ⟶ St B.X} (c c' : x ≅ y), c = c')
    (thin₂ : ∀ {x y : St W ⟶ St C.X} (c c' : x ≅ y), c = c')
    (κ : (v ≫ p₂ : St W ⟶ St M.X) ≅ u ≫ p₁)
    (hO : TransitionsAgree σ₁ σ₂ κ O₁ O₂) :
    AbsoluteMixedStageModel.onCommonCover (p := p) (q := q) (t := t)
      N N' hZ hD g i f l e d π hW := by
  refine termwiseStageComparisons.elim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hco₁
    (fun j₁ hw₁ n₁ o₁ hc₁ hn₁ ho₁ => ?_)
  refine termwiseStageComparisons.elim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hco₂
    (fun j₂ hw₂ n₂ o₂ hc₂ hn₂ ho₂ => ?_)
  obtain ⟨j, hj, hjj⟩ := commonSource_of_transitionsAgree hM hGM hZ
    hX hY N.hP N'.hP hW hπ a he hs σ₁ σ₂ κ O₁ O₂ hO N.R N'.R Ob.underlying.resolution
    N.lo N.hi N'.lo N'.hi Ob.underlying.boundedBelow Ob.underlying.boundedAbove
    N.neg N.zero N'.neg N'.zero
    Ob.underlying.finiteLocallyFreeMinusOne Ob.underlying.finiteLocallyFreeZero
    (twoTermPresentation_neg Ob.underlying) (twoTermPresentation_zero Ob.underlying)
    Ob.linearization.linNeg.lin Ob.linearization.linZero.lin j₁ j₂ n₁ o₁ n₂ o₂ hc₁ hc₂
    hn₁ ho₁ hn₂ ho₂
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := t.left) hZ hD
    hD.nonempty_smoothAtlas.some
  let K := RelativeDmCotangentPresentation.ofSmoothAtlas (f := h) hW hT hT.nonempty_smoothAtlas.some
  have hK := cotangentDescent_isIso_of_flatCell hZ hW hD hT hflat hcart P K
  exact AbsoluteMixedStageModel.onCommonCover_of_marked N N' hZ hD g i f l e d π hW hM hS hT
    hU₁ hU₂ Ob.underlying.presentation Ob.underlying.morphism cell₁ e₁ C₁ cell₂ e₂ C₂ j₁ j₂
    hw₁ hw₂ cell' c₁ c₂ σ₁ σ₂ β₁ β₂ β₀ thin₁ thin₂ κ P K hK j hj hjj

end HodgeAtoms

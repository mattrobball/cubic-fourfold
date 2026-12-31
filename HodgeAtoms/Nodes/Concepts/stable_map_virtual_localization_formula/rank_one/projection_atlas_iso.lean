module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.projection_rigidity
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.dual_square

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}
local notation "Tov" => (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
local notation "ProdT" F:max => StackOver.X (groupSchemeActionProduct Tov F)

/-- Two maps out of a quotient with a torus atlas square and into a separated DM stack
induce isomorphic pullbacks if they agree up to isomorphism on the atlas. -/
theorem exists_projection_pullback_iso_of_atlas
    (F : StackOver (Spec (CommRingCat.of k)))
    (action : DmStackGroupAction (G := Tov) F.X F.toBase)
    {Q : StackInGroupoids.{0}} (t : StackInGroupoids.Hom F.X Q)
    (p : StackInGroupoids.Hom (ProdT F) F.X)
    (cell : (p ≫ t : (ProdT F).toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t)
    (hu : ∀ x : F.X.toSchPseudofunctor.CoGrothendieck,
      squareCellComponent (W := ProdT F) (F := F.X) (Z := F.X) (X := Q) p t p t cell
        ((Pseudofunctor.CoGrothendieck.map action.unitMap).obj x) = 𝟙 _)
    (Z : StackOver (Spec (CommRingCat.of k))) (hD : IsDeligneMumford Z.X)
    (hS : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (cart : IsTwoCartesianWithCell (F := F.X) (X := Q) (F' := ProdT F) (X' := F.X)
      t t p p cell)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.X.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    {Y Y' : StackInGroupoids.{0}} (j : StackInGroupoids.Hom Q Y)
    (a : StackInGroupoids.Hom Y Z.X) (j' : StackInGroupoids.Hom Q Y')
    (a' : StackInGroupoids.Hom Y' Z.X)
    (σ : (t ≫ (j ≫ a) : F.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ t ≫ (j' ≫ a'))
    (B : StackFiniteLocallyFreeModule Z.X) :
    Nonempty ((stackFiniteLocallyFree_pullback j (stackFiniteLocallyFree_pullback a B)).carrier ≅
      (stackFiniteLocallyFree_pullback j' (stackFiniteLocallyFree_pullback a' B)).carrier) := by
  let q : StackInGroupoids.Hom Q Z.X := j.vcomp a
  let q' : StackInGroupoids.Hom Q Z.X := j'.vcomp a'
  have := stackModuleCellMap_isIso (P := F.X) (M := Q) (F := Q) (Q := Z.X) t q t q' σ B
  let φ := (asIso (stackModuleCellMap (W := F.X) (F := Q) (Z := Q) (X := Z.X) t q t q' σ B)).symm
  refine (exists_carrierIso_of_atlasIso t p p cell cart cover
    (stackFiniteLocallyFree_pullback q B) (stackFiniteLocallyFree_pullback q' B) φ ?_).elim
      fun e _ => ⟨stackFiniteLocallyFree_pullbackCompIso j a B ≪≫ e ≪≫
        (stackFiniteLocallyFree_pullbackCompIso j' a' B).symm⟩
  rw [stackModuleCellMap_pullback_eq_id_of_unit F action t p cell hu Z hD hS q' B,
    stackModuleCellMap_pullback_eq_id_of_unit F action t p cell hu Z hD hS q B,
    Category.id_comp, Category.comp_id]

end HodgeAtoms

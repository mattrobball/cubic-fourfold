module

public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.cover_restriction.atlas_square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.cover_restriction.cube
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_stage_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace

/-!
# The map of mixed stages given by an equivariant map
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- For an equivariant map `α` of stacks with torus action and a good pair, the principal
cover of the mixed stage of the source is the base change of that of the target along the map of mixed
stages, over the torsor of the pair, and every projection of the target cover which is the base change of the
atlas, and which presents the target cover as a product, restricts to such a projection of the source cover. -/
theorem exists_principalCover_restriction {k : Type} [Field k] {r : ℕ}
    (Z X : AffineEquivariantDMStack k r) (α : Z.action.action ⟶ X.action.action) {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let qX := stackActionQuotientForget T X.stack X.action
    let qZ := stackActionQuotientForget T Z.stack Z.action
    let i₀ := coherentActionUnderlyingMap T Z.stack Z.action X.stack X.action α
    let i : StackInGroupoids.Hom Z.toStackOver.X X.toStackOver.X := i₀.left
    let m : StackInGroupoids.Hom (a.mixed qZ).X (a.mixed qX).X := (a.mixedMap Z X α).left
    let P := a.principalCover qX
    let P' := a.principalCover qZ
    let U := a.pair.torsorObject
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd qX a.classifying).left
        (schemeStackMap U.π.left)
    let u' : StackInGroupoids.Hom P'.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd qZ a.classifying).left
        (schemeStackMap U.π.left)
    let cover := (a.principalProjection qX).left
    let cover' := (a.principalProjection qZ).left
    ∀ p : StackInGroupoids.Hom P.X X.toStackOver.X,
      IsTwoCartesian cover p (a.toQuotient qX).left
        (stackActionQuotientAtlasMap T X.stack X.action).left →
      IsTwoCartesian p u X.toStackOver.toBase (schemeStackMap U.E.hom) →
    ∃ (κ : StackInGroupoids.Hom P'.X P.X) (p' : StackInGroupoids.Hom P'.X Z.toStackOver.X),
      Nonempty (Cell(P'.X, (a.mixed qX).X; cover'.vcomp m, κ.vcomp cover)) ∧
      κ.vcomp u = u' ∧
      Nonempty (Cell(P'.X, X.toStackOver.X; κ.vcomp p, p'.vcomp i)) ∧
      IsTwoCartesian cover' κ m cover ∧
      IsTwoCartesian cover' p' (a.toQuotient qZ).left
        (stackActionQuotientAtlasMap T Z.stack Z.action).left ∧
      IsTwoCartesian p' u' Z.toStackOver.toBase (schemeStackMap U.E.hom) := by
  intro T qX qZ i₀ i m P P' U u u' cover cover' p atlas product
  obtain ⟨e⟩ := a.mixedMap_snd Z X α
  let π : StackOver.Hom (schemeOverStack U.E) (schemeOverStack a.pair.quotient) :=
    StackOver.Hom.mk' (overStackMap U.π) (fun T x => by
      change (pt (yoneda.obj U.E.left) x ≫ U.π.left) ≫ a.pair.quotient.hom =
        pt (yoneda.obj U.E.left) x ≫ U.E.hom
      rw [Category.assoc, U.π.w])
  let κ₀ : StackOver.Hom P' P := StackOver.twoFibreProductBaseChange
    (StackOver.twoFibreProductSnd qZ a.classifying) (StackOver.twoFibreProductSnd qX a.classifying)
    π (a.mixedMap Z X α) e
  let κ : StackInGroupoids.Hom P'.X P.X := κ₀.left
  obtain ⟨sq, l, -⟩ := StackOver.twoFibreProductBaseChange_isTwoCartesian
    (StackOver.twoFibreProductSnd qZ a.classifying) (StackOver.twoFibreProductSnd qX a.classifying)
    π (a.mixedMap Z X α) e
  have hκ : κ.vcomp u = u' := strongTrans_eq_of_modification_ofAlgSpace ⟨l⟩
  have cartκ : IsTwoCartesian κ cover' cover m := sq
  obtain ⟨p', h₁, h₂⟩ := exists_isTwoCartesian_cube cartκ atlas
    (stackActionQuotientAtlasMap_isTwoCartesian T Z.stack X.stack Z.action X.action α)
    (a.mixedMap_isTwoCartesian Z X α)
  obtain ⟨c₁⟩ := (isTwoCartesian_swap cartκ).twoCell
  obtain ⟨c₂⟩ := h₂.twoCell
  exact ⟨κ, p', ⟨c₁⟩, hκ, ⟨c₂⟩, isTwoCartesian_swap cartκ, h₁,
    isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap product) h₂ hκ.symm i₀.w.symm)⟩

end HodgeAtoms

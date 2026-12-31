module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.projection_atlas_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_cover
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_labels
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.face_points
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

variable {k : Type} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => splitTorusOver S (ULift.{0} (Fin 1))
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Bundle pullbacks along maps from a trivial torus quotient to a separated DM stack
are determined up to isomorphism by the maps on the atlas. -/
theorem exists_projection_pullback_iso_of_trivial_action
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (e : T ≅ G)
    (Z : StackOver S) (hD : IsDeligneMumford Z.X)
    (hS : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {Y Y' : StackInGroupoids.{0}} :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let Q := (stackActionQuotient G F A).X
    let t : StackInGroupoids.Hom (OnBase F).X Q := (stackActionQuotientAtlasMap G F A).left
    ∀ (j : StackInGroupoids.Hom Q Y) (a : StackInGroupoids.Hom Y Z.X)
      (j' : StackInGroupoids.Hom Q Y') (a' : StackInGroupoids.Hom Y' Z.X)
      (_ : (t ≫ (j ≫ a) : (OnBase F).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅
        t ≫ (j' ≫ a')) (B : StackFiniteLocallyFreeModule Z.X),
    Nonempty ((stackFiniteLocallyFree_pullback j (stackFiniteLocallyFree_pullback a B)).carrier ≅
      (stackFiniteLocallyFree_pullback j' (stackFiniteLocallyFree_pullback a' B)).carrier) := by
  intro A Q t j a j' a' σ B
  let P := (groupSchemeActionProduct (T).X (OnBase F)).X
  let p : StackInGroupoids.Hom P (OnBase F).X := groupSchemeActionProjectionPseudofunctor (T).X (OnBase F)
  let act := trivialDmStackGroupAction T F
  refine (stackActionQuotientLabelledCell_exists G F T e p act.smul rfl rfl).elim fun w => ?_
  suffices key : ∀ (b : StackInGroupoids.Hom P (OnBase F).X) (_ : b = p)
      (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ b ≫ t),
      HEq cell w.cell →
      IsTwoCartesianWithCell (F := (OnBase F).X) (X := Q) (F' := P) (X' := (OnBase F).X)
        t t p b cell →
      Nonempty ((stackFiniteLocallyFree_pullback j (stackFiniteLocallyFree_pullback a B)).carrier ≅
        (stackFiniteLocallyFree_pullback j' (stackFiniteLocallyFree_pullback a' B)).carrier) from
    key act.smul (trivialDmStackGroupAction_smul_eq_proj T F) w.cell HEq.rfl
      (splitTorus_labelledCell_cartesian F T e w)
  rintro _ rfl cell hc cart
  refine exists_projection_pullback_iso_of_atlas (OnBase F) act t p cell ?_ Z hD hS cart
    (stackActionQuotientAtlasMap_fppf_cover F A) j a j' a' σ B
  intro x
  obtain ⟨g, hg⟩ := exists_label_of_groupPoint F T x 1
  rw [unitMap_point F T x g hg]
  exact labelledCell_component_one G F T e w cell hc x g hg

end HodgeAtoms

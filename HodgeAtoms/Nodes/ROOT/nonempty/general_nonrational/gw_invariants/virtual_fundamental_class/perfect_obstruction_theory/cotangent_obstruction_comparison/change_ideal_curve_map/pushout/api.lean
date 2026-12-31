module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
public import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.cell

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The comparison cell for a pushout of thickenings is the pullback cell
after removing the identity on the closed scheme. -/
theorem squareZeroLiftingCellPullback_pushout
    {X K : StackInGroupoids.{u}} {T U V : Scheme.{u}}
    (i : T ⟶ U) (j : T ⟶ V) (b : V ⟶ U) (hb : j ≫ b = i)
    (p : StackInGroupoids.Hom X K) (g : StackInGroupoids.Hom (schemeStack T) X)
    (h : StackInGroupoids.Hom (schemeStack U) K)
    (γ : Cell(schemeStack T, K; g.vcomp p, (schemeStackMap i).vcomp h)) :
    let δ : Cell(schemeStack T, schemeStack U; schemeStackMap i,
        (schemeStackMap j).vcomp (schemeStackMap b)) := eqToIso (congrArg schemeStackMap hb.symm) ≪≫
      eqToIso (congrArg algebraicSpaceStackMap (Functor.map_comp AlgSpace.ofScheme j b)) ≪≫
      (algebraicSpaceStackMapCompIso (AlgSpace.ofScheme.map j) (AlgSpace.ofScheme.map b)).symm
    let αg : Cell(schemeStack T, X; (schemeStackMap (𝟙 T)).vcomp g, g) := eqToIso (congrArg (fun s => s.vcomp g) schemeStackMap_id_eq) ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g
    Bicategory.whiskerRight (B := SchPseudofunctor.{u}) αg.hom p ≫ (γ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ h ≪≫ Pseudofunctor.StrongTrans.associator (schemeStackMap j)
        (schemeStackMap b) h).hom =
      (squareZeroLiftingCellPullback ((Category.id_comp i).trans hb.symm) p g h γ).hom ≫
        Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap j)
          (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack V).toSchPseudofunctor) (G := K.toSchPseudofunctor))
            ((schemeStackMap b).vcomp h)).hom := by
  intro δ αg
  let θ : Cell(schemeStack T, schemeStack U; (schemeStackMap (𝟙 T)).vcomp (schemeStackMap i),
      (schemeStackMap j).vcomp (schemeStackMap b)) := eqToIso ((schemeStackMap_comp_eq (𝟙 T) i).symm.trans
    ((congrArg (fun k : T ⟶ U => schemeStackMap k) ((Category.id_comp i).trans hb.symm)).trans
      (schemeStackMap_comp_eq j b)))
  have thin := subsingleton_strongTrans_hom_schemeStack (C := T) (T := U)
    ((schemeStackMap (𝟙 T)).vcomp (schemeStackMap i))
    ((schemeStackMap j).vcomp (schemeStackMap b))
  have hh := pushoutLiftingCellCoherence (B := SchPseudofunctor.{u})
    (T := (schemeStack T).toSchPseudofunctor) (U := (schemeStack U).toSchPseudofunctor)
    (V := (schemeStack V).toSchPseudofunctor) (X := X.toSchPseudofunctor)
    (K := K.toSchPseudofunctor) (schemeStackMap (𝟙 T))
    schemeStackMap_id_eq g p (schemeStackMap i) (schemeStackMap j) (schemeStackMap b) h γ δ θ thin
  exact hh

end HodgeAtoms.Stack

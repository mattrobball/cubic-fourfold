module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.CodimensionGysinRational
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalCorrespondence

public section

open AlgebraicGeometry CategoryTheory Stacks.Chow Stacks.WeilCohomology

namespace HodgeAtoms

theorem trrChow_gysin {k : Type} [Field k] {X Y : Scheme.{0}}
    (sX : X ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sX] [Smooth sX]
    (sY : Y ⟶ (fieldChowSituation k).S) [LocallyOfFiniteType sY] [Smooth sY]
    {f : X ⟶ Y} [LocallyOfFiniteType f] (hf : f ≫ sY = sX)
    {d e : ℕ} (hX : Stacks.AlgebraicGeometry.RelativeDimension sX d)
    (hY : Stacks.AlgebraicGeometry.RelativeDimension sY e)
    (i c q : ℤ) (hi : i + c = e) (hq : q = (e : ℤ) - d)
    (y : chowGroup (fieldChowSituation k) sY i) :
    chowGroupToCodimension sX (i - q) c
      (smoothGysinChow (fieldChowSituation k) sX sY hf q i y) =
    codimensionGysin sX sY hf c (chowGroupToCodimension sY i c y) := by
  subst q
  obtain rfl : i = (e : ℤ) - c := by omega
  funext d'
  rcases eq_or_ne d' d with rfl | hd
  swap
  · have := isEmpty_dimPart_of_ne sX hX hd
    have := subsingleton_chowGroup_of_isEmpty (fieldChowSituation k) (partBase sX d') (d' - c)
    exact Subsingleton.elim _ _
  refine (chowGroupDimPartPieceEquiv sX sY (f := f) d' (d' - c)).injective
    (funext fun e' => ?_)
  obtain ⟨e'⟩ := e'
  rw [chowGroupDimPartPieceEquiv_apply, chowGroupDimPartPieceEquiv_apply,
    chowGroupRestrict_codimensionGysin]
  rcases eq_or_ne e' e with rfl | he
  swap
  · have hemp := isEmpty_dimPart_of_ne sY hY he
    have : IsEmpty (dimPartPiece sX sY f d' e').toScheme :=
      ⟨fun w => hemp.false ⟨_, w.property⟩⟩
    have := subsingleton_chowGroup_of_isEmpty (fieldChowSituation k)
      (dimPartPieceBase sX sY f d' e') (d' - c)
    exact Subsingleton.elim _ _
  rw [chowGroupToCodimension_apply_of_eq sX _ _ _ d' (by omega),
    chowGroupRestrict_chowGroupDegreeEquiv, chowGroupRestrict_comp,
    chowGroupRestrict_dimPartPiece_smoothGysinChow sX sY hf,
    chowGroupToCodimension_apply_of_eq sY _ _ _ e' rfl, dimPartPieceGysin,
    AddMonoidHom.comp_apply]
  refine eq_of_heq ((chowGroupDegreeEquiv_heq _ _ _ _).trans ?_)
  refine HEq.trans ?_ (chowGroupDegreeEquiv_heq _ _ _ _).symm
  rw [BivariantClass.capTargetHom_apply]
  exact (dimPartPieceGysinClass_capTarget_heq sX sY hf d' e' _ _).symm

end HodgeAtoms

module

public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
public import StacksFrontier.AlgebraicGeometry.Divisors.TensorPower
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.Basic
import StacksFrontier.AlgebraicGeometry.FormalGeometry.FormalCurve.SectionLifting
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIdealSequence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

public section
open CategoryTheory Limits AlgebraicGeometry Stacks.SheafOfModules.Invertible
open AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms

/-- The kernel of restriction of a line bundle to a closed subscheme is its twist
by the defining ideal. -/
theorem qrrCoverResidue_kernelTensor {B Z : Scheme.{0}} (s : Z ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion s] (L : B.Modules)
    (hL : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} L 1) :
    Nonempty (kernel ((pullbackPushforwardAdjunction s).unit.app L) ≅
      tensorProduct B.presheaf B.ringCatSheaf.property
        (Stacks.ClosedImmersion.idealSheaf s.toLRSHom.toShHom) L) := by
  let O : B.Modules := SheafOfModules.unit B.ringCatSheaf
  let η := (pullbackPushforwardAdjunction s).unit
  let T : B.Modules ⥤ B.Modules := (Stacks.SheafOfModules.Tensor.sheafTensor B.sheaf).flip.obj L
  have h := (Stacks.Chow.GenuineChern.isInvertible_iff_isFiniteLocallyFreeOfRank_one L).mpr hL
  have := Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry B.presheaf
    B.ringCatSheaf.property L h
  have : T.IsEquivalence := Stacks.FormalCurve.isEquivalence_tensorRight (Y := B) L
  have : T.Additive := Stacks.FormalCurve.additive_tensorRight (Y := B) L
  -- The structure sheaf restriction is the unit up to the pullback unitor.
  let u := (pushforward s).mapIso (asIso (Stacks.Divisors.unitComparison s))
  let i : kernel (η.app O) ≅ Stacks.ClosedImmersion.idealSheaf s.toLRSHom.toShHom :=
    kernel.mapIso (η.app O) (SheafOfModules.unitToPushforwardObjUnit s.toRingCatSheafHom)
      (Iso.refl O) u (by
        have a := Stacks.AlgebraicGeometry.unitToPushforwardObjUnit_eq_unit_comp_pullback
          s O (Iso.refl O)
        erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at a
        erw [Iso.refl_hom, Category.id_comp]
        exact a.symm)
  let l : T.obj O ≅ L := tensorProductLeftUnitor B.presheaf B.ringCatSheaf.property L
  let p := Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso s
    ((Scheme.Modules.pullback s).obj O) L
  have hc := Stacks.RingedSpace.comparisonNatTrans_app_isIso s.toLRSHom.toShHom (O, L)
  let c := (pushforward s).mapIso
    (@asIso _ _ _ _ _ hc)
  -- The projection formula compares the tensorized unit with the unit on the tensor.
  have hp : T.map (η.app O) ≫ p.hom = η.app (T.obj O) ≫ c.hom := by
    have a := Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso_hom_natural_unit
      s O L
    erw [Adjunction.homEquiv_unit, CategoryTheory.Functor.uncurry_obj_map] at a
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at a
    exact a
  refine ⟨kernel.mapIso (η.app L) (η.app (T.obj O)) l.symm
    ((Scheme.Modules.pullback s ⋙ pushforward s).mapIso l.symm) (η.naturality l.inv).symm ≪≫
    (kernel.mapIso (T.map (η.app O)) (η.app (T.obj O)) (Iso.refl _) (p ≪≫ c.symm) ?_).symm ≪≫
    (PreservesKernel.iso T (η.app O)).symm ≪≫ T.mapIso i⟩
  erw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hp, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms

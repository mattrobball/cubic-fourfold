module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.derived_sheaf_modules_coproducts_idempotent_complete
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import StacksFrontier.Homology.DerivedCategory.LocallySmall

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

variable {S : Scheme.{u}}
variable (r : ℕ) (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
variable (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)

/-- The canonical morphism from the coproduct, indexed by the character group, of the single
degree-zero complexes of the structure sheaf unit to the single degree-zero complex of the
group algebra sheaf is an isomorphism. -/
theorem derivedGroupAlgebra_isIso_sigmaDesc :
    let X := (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
    let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    letI : HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules X)) :=
      (derivedSheafModules_hasCoproducts_and_isIdempotentComplete R).1
    IsIso (Limits.Sigma.desc (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map
        (groupAlgebraCoordIncl X r χ.down))) := by
  classical
  let X := (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  let s := DerivedCategory.singleFunctor (DifferentialStackModules X) 0
  letI : HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules X)) :=
    (derivedSheafModules_hasCoproducts_and_isIdempotentComplete R).1
  have h₁ : PreservesColimitsOfShape (Discrete I)
      (CochainComplex.singleFunctor (DifferentialStackModules X) 0) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete I)
      (HomologicalComplex.single (DifferentialStackModules X) (ComplexShape.up ℤ) 0))
  have h₂ : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.Q (C := DifferentialStackModules X)) :=
    Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts
      (DifferentialStackModules X) I
  have h₃ : PreservesColimitsOfShape (Discrete I)
      (CochainComplex.singleFunctor (DifferentialStackModules X) 0 ⋙ DerivedCategory.Q) :=
    comp_preservesColimitsOfShape _ _
  have h₄ : PreservesColimitsOfShape (Discrete I) s :=
    (preservesColimitsOfShape_iff_of_natIso
      (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules X) 0)).2 h₃
  let hfree := SheafOfModules.isColimitFreeCofan (R := R) I
  let hc := SheafOfModules.freeCofan (R := R) I
  haveI : PreservesColimitsOfShape (Discrete I) s := h₄
  have hpres : IsColimit (s.mapCocone hc) :=
    isColimitOfPreserves s hfree
  let Xfam : I → DerivedCategory.{u + 1} (DifferentialStackModules X) :=
    fun _ => s.obj (SheafOfModules.unit R)
  let Q := coproductIsCoproduct Xfam
  let w : ((Discrete.functor (fun _ : I => SheafOfModules.unit R)) ⋙ s) ≅
      Discrete.functor Xfam :=
    Discrete.natIso fun _ => Iso.refl _
  let e : s.obj (groupAlgebraSheaf X r) ≅ ∐ Xfam :=
    hpres.coconePointsIsoOfNatIso Q w
  have hcomp : (Limits.Sigma.desc fun χ : I =>
      s.map (groupAlgebraCoordIncl X r χ.down)) = e.inv := by
    refine Sigma.hom_ext (f := Xfam) _ _ fun χ => ?_
    rw [Sigma.ι_comp_desc]
    have hι' : Sigma.ι Xfam χ ≫ e.inv =
        s.map (groupAlgebraCoordIncl X r χ.down) := by
      have hleg : (s.mapCocone hc).ι.app (Discrete.mk χ) =
          s.map (Sigma.ι (fun _ : I => SheafOfModules.unit R) χ) := by
        change s.map ((SheafOfModules.freeCofan (R := R) I).inj χ) =
          s.map (Sigma.ι (fun _ : I => SheafOfModules.unit R) χ)
        rw [SheafOfModules.freeCofan_inj]
        rfl
      have hι := IsColimit.comp_coconePointsIsoOfNatIso_inv hpres Q w (Discrete.mk χ)
      rw [hleg, IsColimit.coconePointsIsoOfNatIso_inv] at hι
      have he : e.inv = Q.map (s.mapCocone hc) w.inv := by
        dsimp only [e]
        rw [IsColimit.coconePointsIsoOfNatIso_inv]
      rw [he]
      simpa [Q, w, Xfam, groupAlgebraCoordIncl_def, ULift.up_down,
        Category.id_comp] using hι
    exact hι'.symm
  change IsIso (Limits.Sigma.desc fun χ : I =>
    s.map (groupAlgebraCoordIncl X r χ.down))
  rw [hcomp]
  exact e.isIso_inv

end HodgeAtoms

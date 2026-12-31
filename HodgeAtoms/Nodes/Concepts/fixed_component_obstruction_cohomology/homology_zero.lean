module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.differentials.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The map on degree-zero homology of cotangent descent identifies with
the ordinary map on differentials via the canonical augmentations. -/
theorem dmCotangent_homologyZero_square
    {S T : Scheme.{u}} (X : StackOver S) (F : StackOver T)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X)
    (i : StackInGroupoids.Hom F.X X.X) (b : StackInGroupoids.Hom (schemeStack T) (schemeStack S))
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := F.X.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (i.vcomp X.toBase) (F.toBase.vcomp b))
    (A : RelativeDmCotangentPresentation X.toBase) (C : RelativeDmCotangentPresentation F.toBase) :
    let hS := schemeStack_isDeligneMumford S
    let hT := schemeStack_isDeligneMumford T
    let δ := (RelativeDmCotangentDescent hX hF hS.isAlgebraicStack hT.isAlgebraicStack
      X.toBase F.toBase i b cell A C).val
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules F.X) 0
    let ε := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules F.X) 0
    let Ω := dmBaseDifferentials hX X.toBase
    let Ω' := dmBaseDifferentials hF F.toBase
    let P := dmStackDerivedPullback i hX hF
    let x := A.cotangentObject hX hS.isAlgebraicStack
    let y := C.cotangentObject hF hT.isAlgebraicStack
    ∃ (d : (dmModulePullback i hX hF).obj Ω ⟶ Ω')
      (w : H.obj (P.obj x) ≅ (dmModulePullback i hX hF).obj Ω)
      (z : H.obj y ≅ Ω'),
      DmRelativeDifferentialOnSections hS hX hT hF X.toBase F.toBase i d ∧
      w.hom = H.map (P.map (dmCotangentToDifferentials (X := X) hX A) ≫
        dmDegreeZeroPullback i hX hF Ω) ≫ ε.hom.app _ ∧
      z.hom = H.map (dmCotangentToDifferentials (X := F) hF C) ≫ ε.hom.app Ω' ∧
      H.map δ ≫ z.hom = w.hom ≫ d := by
  intro hS hT δ H ε Ω Ω' P x y
  let q := dmCotangentToDifferentials (X := X) hX A
  let q' := dmCotangentToDifferentials (X := F) hF C
  let j := dmDegreeZeroPullback i hX hF Ω
  have hq := isIso_homologyFunctor_zero_dmCotangentToDifferentials (X := X) hX A
  have hp : IsIso (H.map (P.map q)) :=
    isIso_homologyFunctor_zero_dmStackDerivedPullback_map i hX hF
      (relativeDmCotangent_isLE A hX hS.isAlgebraicStack) (by infer_instance) q hq
  have hj : IsIso (H.map j) := isIso_homologyFunctor_zero_dmDegreeZeroPullback i hX hF Ω
  have hpj : IsIso (H.map (P.map q ≫ j)) := by rw [Functor.map_comp]; infer_instance
  have hq' : IsIso (H.map q') :=
    isIso_homologyFunctor_zero_dmCotangentToDifferentials (X := F) hF C
  obtain ⟨d, hd, he⟩ := dmCotangentToDifferentials_square X F hX hF i b cell A C
  refine ⟨d, asIso (H.map (P.map q ≫ j)) ≪≫ ε.app _,
    asIso (H.map q') ≪≫ ε.app Ω', hd, ?_, ?_, ?_⟩
  · exact Iso.trans_hom _ _
  · exact Iso.trans_hom _ _
  change H.map δ ≫ H.map q' ≫ ε.hom.app Ω' = (H.map (P.map q ≫ j) ≫ ε.hom.app _) ≫ d
  rw [← Category.assoc, ← H.map_comp, he, ← Category.assoc (P.map q),
    H.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun f => H.map (P.map q ≫ j) ≫ f) (ε.hom.naturality d)

end HodgeAtoms

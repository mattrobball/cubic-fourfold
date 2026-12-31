module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_degree_one
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_embedding.normalConeDegreeOneOfIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_canonical_chart_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_native_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.api
import TauCeti.AlgebraicGeometry.NormalCone.Regular.NormalBundle

/-!
# Degree-one canonical comparison and regular normal-cone-to-bundle isomorphism

For a closed immersion of schemes `i : U ⟶ P`:
1. The sealed degree-one embedding `normalConeDegreeOneOfIso i (normalConeAmbientGluingIso i)`
   equals the canonical native degree-one map `normalConeCanonicalDegreeOne i`.
2. Consequently, the morphism `φ` from `Over.mk i.normalConeToBase` to the total space of a
   finite locally free sheaf `E` built from `normalConeDegreeOneOfIso` and `q : E^∨ ⟶ i.conormal`
   equals `normalConeToTotalSpace i E q`.
3. When `i` is a regular immersion of codimension `d` and `q` is an isomorphism,
   `normalConeToTotalSpace i E q` is an isomorphism.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For the canonical ambient gluing isomorphism `normalConeAmbientGluingIso i`, the sealed
degree-one map `normalConeDegreeOneOfIso` coincides with `normalConeCanonicalDegreeOne i`. -/
theorem normalConeDegreeOneOfIso_ambientGluing_eq_canonical {U P : Scheme.{u}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i] :
    normalConeDegreeOneOfIso i (HodgeAtoms.normalConeAmbientGluingIso i) =
      normalConeCanonicalDegreeOne i := by
  apply NatTrans.ext
  funext T
  ext c
  exact normalConeDegreeOne_eq_of_chart_eval i (HodgeAtoms.normalConeAmbientGluingIso i)
    (normalConeDegreeOneOfIso i (HodgeAtoms.normalConeAmbientGluingIso i))
    (normalConeCanonicalDegreeOne i)
    (normalConeDegreeOneOfIso_spec i (HodgeAtoms.normalConeAmbientGluingIso i)).chart_eval
    (isNormalConeDegreeOneEmbedding_canonical i).chart_eval T.unop c

/-- The morphism from the normal cone of `i` to the total space of `E` defined using
`normalConeDegreeOneOfIso i (normalConeAmbientGluingIso i)` equals `normalConeToTotalSpace i E q`. -/
theorem normalConeToTotalSpace_eq_degreeOneOfIso {U P : Scheme.{u}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i] (E : FiniteLocallyFreeSheaf U) (q : E.dual.obj ⟶ i.conormal.obj) :
    let C := Over.mk i.normalConeToBase
    let deg1 : (Scheme.Modules.pullback C.hom).obj i.conormal.obj ⟶
        (Scheme.Modules.pullback C.hom).obj (𝟙_ U.Modules) :=
      (normalConeDegreeOneOfIso i (HodgeAtoms.normalConeAmbientGluingIso i)).app (op C) (𝟙 C)
    (relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) C).symm
      ((Scheme.Modules.pullback C.hom).map q ≫ deg1 ≫
        (Scheme.Modules.pullbackObjUnitIso C.hom).hom) =
      normalConeToTotalSpace i E q := by
  dsimp only
  let C := Over.mk i.normalConeToBase
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv
    ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) C).injective
  rw [Equiv.apply_symm_apply, normalConeDegreeOneOfIso_ambientGluing_eq_canonical i,
    normalConeCanonicalDegreeOne_app i C (𝟙 C), Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := normalConeToTotalSpace_linearForm i E q (S := C) (𝟙 C)
  exact (congrArg (fun m => (Scheme.Modules.pullback C.hom).map q ≫
    relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal C m) rfl).trans
    (h.symm.trans (congrArg _ (Category.id_comp _)))

/-- For a regular closed immersion `i : U ⟶ P` of codimension `d`, a finite locally free sheaf
`E` on `U`, and an isomorphism `q : E^∨ ⟶ i.conormal`, the induced morphism
`normalConeToTotalSpace i E q` from the normal cone of `i` to the total space of `E` is an
isomorphism. -/
theorem isIso_normalConeToTotalSpace {U P : Scheme.{u}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i]
    {d : ℕ} (hi : i.IsRegularImmersion d) (E : FiniteLocallyFreeSheaf U)
    (q : E.dual.obj ⟶ i.conormal.obj) [IsIso q] :
    IsIso (normalConeToTotalSpace i E q) := by
  let q' : (FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual ⟶ i.conormal :=
    ObjectProperty.homMk q
  let C := Over.mk i.normalConeToBase
  let ε := (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver
  let σ := (MorphismProperty.Over.forget _ _ U).map
    ((relativeSpec U).map ((symmetricAlgebra U).map q').op)
  have h : normalConeToTotalSpace i E q = ε ≫ σ := by
    apply (relativeSpecSymmetricAlgebraPullbackHomEquiv
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj E.dual) C).injective
    have h₁ := normalConeToTotalSpace_linearForm i E q (S := C) (𝟙 C)
    refine (congrArg _ (Category.id_comp _).symm).trans (h₁.trans ?_)
    refine Eq.trans (congrArg (fun m => (Scheme.Modules.pullback C.hom).map q ≫
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal C m) (Category.id_comp ε)) ?_
    exact (relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map q' C ε).symm
  have : IsIso i.normalConeToNormalSheafOver := hi.isIso_normalConeToNormalSheafOver
  have : IsIso q' := (ObjectProperty.isIso_hom_iff q').mp ‹IsIso q›
  have hε : IsIso ε := Functor.map_isIso _ _
  have hσ : IsIso σ := Functor.map_isIso _ _
  rw [h]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hε hσ

end HodgeAtoms.Stack

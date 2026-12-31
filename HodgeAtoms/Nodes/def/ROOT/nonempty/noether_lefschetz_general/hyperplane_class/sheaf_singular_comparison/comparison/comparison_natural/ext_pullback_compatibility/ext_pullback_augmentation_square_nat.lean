module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Functors
public import Oka.Topology.Sheaves.Cohomology.Pullback
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainRestriction
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.ext_pullback_compatibility.singular_cochain_restriction_mate
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.comparison_natural.augmentation_pullback_square
import StacksFrontier.CategoryTheory.Adjunction.UniqueComp
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
namespace HodgeAtoms.SheafSingular

universe u

/-- For a commutative ring `R` in universe `u` and a continuous map `g : Y' ⟶ Z'` of
topological spaces in universe `u` whose inverse-image functor on sheaves of abelian
groups in universe `u` is additive, the augmentation square in degree zero of the
`ℕ`-indexed complexes: the degree-zero single complex of the constant sheaf `R_Y'`
mapped through the canonical identification `e : g^* R_Z' ≅ R_Y'` (uniqueness of left
adjoints for the constant-sheaf adjunctions), followed by the canonical single-functor
comparison, followed by the inverse image of the augmentation of the singular-cochain
sheaf complex of `Z'` and the counit mate `singularCochainRestrictionMate R g` of the
singular-cochain restriction map, equals the augmentation
`constantsToSingularCochainSheafComplex R Y'` of the singular-cochain sheaf complex of
`Y'`. -/
@[blueprint "ext_pullback_augmentation_square_nat"]
theorem ext_pullback_augmentation_square_nat (R : Type u) [CommRing R]
    {Y' Z' : TopCat.{u}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{u} g).Additive] :
    let F := TopCat.Sheaf.pullback AddCommGrpCat.{u} g
    let CY := TopCat.Sheaf AddCommGrpCat.{u} Y'
    let CZ := TopCat.Sheaf AddCommGrpCat.{u} Z'
    let e := TopCat.Sheaf.pullbackConstantSheafIso g
    (HomologicalComplex.single CY (ComplexShape.up ℕ) 0).map (e.inv.app (AddCommGrpCat.of R)) ≫
      (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app
        (TopCat.Sheaf.const Z' (AddCommGrpCat.of R)) ≫
      (F.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (constantsToSingularCochainSheafComplex R Z') ≫
      singularCochainRestrictionMate R g =
    constantsToSingularCochainSheafComplex R Y' := by
  intro F CY CZ e
  apply HomologicalComplex.from_single_hom_ext (c := ComplexShape.up ℕ) (j := 0)
  have h := augmentation_pullback_square R Y' Z' g 0
  rw [Stacks.CategoryTheory.Adjunction.ofNatIsoRight_refl] at h
  simp [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    CochainComplex.single₀ObjXSelf,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    Functor.mapHomologicalComplex_map_f] at h ⊢
  have h' : F.map ((constantsToSingularCochainSheafComplex R Z').f 0 ≫
        (singularRestrictionSheafComplex R g).f 0) ≫
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).counit.app
        ((singularCochainSheafComplex R Y').X 0) =
      e.hom.app (AddCommGrpCat.of R) ≫
        (constantsToSingularCochainSheafComplex R Y').f 0 := by
    rw [Functor.map_comp, Category.assoc]
    exact h
  trans e.inv.app (AddCommGrpCat.of R) ≫
      (F.map ((constantsToSingularCochainSheafComplex R Z').f 0) ≫
        (F.map ((singularRestrictionSheafComplex R g).f 0) ≫
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g).counit.app
            ((singularCochainSheafComplex R Y').X 0)))
  · exact congrArg (fun H => e.inv.app (AddCommGrpCat.of R) ≫ H) (Category.id_comp _)
  · rw [← Functor.map_comp_assoc, h', ← Category.assoc, Iso.inv_hom_id_app]
    exact Category.id_comp _

end HodgeAtoms.SheafSingular

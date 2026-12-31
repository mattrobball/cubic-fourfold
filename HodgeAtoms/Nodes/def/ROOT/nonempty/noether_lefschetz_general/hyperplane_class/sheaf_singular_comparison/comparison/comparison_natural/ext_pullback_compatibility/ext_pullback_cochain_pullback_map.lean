module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.SmallShiftedHom
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Sheaves.Functors
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainRestriction
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.sheaf_singular_comparison.comparison.singular_to_sheaf
@[expose] public section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicTopology.Singular
open scoped Manifold ContDiff
open HodgeAtoms.SheafSingular

universe u

namespace HodgeAtoms.SheafSingular

/-- For a commutative ring `R` in universe `u` and a continuous map `g : Y' ⟶ Z'` of
topological spaces in universe `u`, the counit mate of singular-cochain restriction
with coefficients in `R` extended from `ℕ` to `ℤ`-indexed cochain complexes of sheaves
of abelian groups on `Y'`. -/
@[blueprint "ext_pullback_cochain_pullback_map"]
noncomputable def singularCochainSheafPullbackMap (R : Type u) [CommRing R]
    {Y' Z' : TopCat.{u}} (g : Y' ⟶ Z')
    [(TopCat.Sheaf.pullback AddCommGrpCat.{u} g).Additive] :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} g).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((singularCochainSheafComplex R Z').extend ComplexShape.embeddingUpNat) ⟶
      (singularCochainSheafComplex R Y').extend ComplexShape.embeddingUpNat :=
  let F := TopCat.Sheaf.pullback AddCommGrpCat.{u} g
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} g
  let ρ_N : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (singularCochainSheafComplex R Z') ⟶
      singularCochainSheafComplex R Y' :=
    { f := fun p => F.map ((singularRestrictionSheafComplex R g).f p) ≫
        adj.counit.app ((singularCochainSheafComplex R Y').X p)
      comm' := fun p q _ => by
        dsimp only [Functor.mapHomologicalComplex_obj_d]
        have hn := adj.counit.naturality ((singularCochainSheafComplex R Y').d p q)
        dsimp only [Functor.id_map, Functor.comp_map] at hn
        rw [Category.assoc, ← hn]
        change F.map ((singularRestrictionSheafComplex R g).f p) ≫
            F.map ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} g).map
              ((singularCochainSheafComplex R Y').d p q)) ≫
            adj.counit.app ((singularCochainSheafComplex R Y').X q) = _
        rw [← F.map_comp_assoc]
        have h := (singularRestrictionSheafComplex R g).comm p q
        dsimp only [Functor.mapHomologicalComplex_obj_d] at h
        rw [h, F.map_comp, Category.assoc] }
  (HomologicalComplex.mapExtendCanonicalIso F (singularCochainSheafComplex R Z')
      ComplexShape.embeddingUpNat).hom ≫
    HomologicalComplex.extendMap ρ_N ComplexShape.embeddingUpNat

end HodgeAtoms.SheafSingular

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_low
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.WeilDeRham.StructureSheafRetraction
import StacksFrontier.Algebra.Homology.DerivedCategory.Ext.BoundedBelowSplitting

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option quotPrecheck false in
local notation "Mod[" X "]" => DifferentialStackModules X
set_option quotPrecheck false in
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
set_option quotPrecheck false in
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M

/-- The derived pullback of a vector bundle placed in degree zero has no
homology outside degree zero. -/
theorem bigJFixed_pullback_single_zero {X W : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hW : IsDeligneMumford W) (x : StackInGroupoids.Hom W X)
    {Ω : Mod[X]}
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Ω)
    {L : DerivedCategory Mod[X]} (φ : (deg(X,0)).obj Ω ≅ L) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((homologyFunctor _ n).obj ((dmStackDerivedPullback x hX hW).obj L)) := by
  have h : IsIso (single(x,hX,hW,0,Ω)) :=
    singlePullbackIsIsoOfFiniteLocallyFree _ _ (inducedEtaleRingedToposMorphism x hX hW) _ hΩ
  exact (Stacks.DerivedCategory.isZero_homologyFunctor_obj_singleFunctor_obj _ (Ne.symm hn)).of_iso
    ((homologyFunctor _ n).mapIso
      ((dmStackDerivedPullback x hX hW).mapIso φ.symm ≪≫ @asIso _ _ _ _ _ h))

/-- **The cotangent complex of a product of smooth stacks.** For a product
`W = X × Y` over a field, lying over a product of bases, if the relative
cotangent complexes of `X`, `Y` and `W` are modules in degree zero, those of
`X` and `Y` vector bundles, then the two cotangent comparisons along the
projections present the cotangent complex of `W` as the direct sum of the
pullbacks of those of `X` and `Y`. -/
theorem bigJFixed_product_cotangent {K : Type} [Field K]
    {W X Y A B D : StackOver (Spec (CommRingCat.of K))}
    (hW : IsDeligneMumford W.X) (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    (hA : IsAlgebraicStack A.X) (hB : IsAlgebraicStack B.X) (hD : IsAlgebraicStack D.X)
    (x : StackOver.Hom W X) (y : StackOver.Hom W Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : StackOver.Hom X A) (q : StackOver.Hom Y B) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (f : (y.left ≫ q.left : St W.X ⟶ St B.X) ≅ k.left ≫ v.left)
    (P : RelativeDmCotangentPresentation p.left) (Q : RelativeDmCotangentPresentation q.left)
    (L : RelativeDmCotangentPresentation k.left)
    {ΩX : Mod[X.X]}
    (hΩX : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) ΩX)
    (φX : (deg(X.X,0)).obj ΩX ≅ P.cotangentObject hX hA)
    {ΩY : Mod[Y.X]}
    (hΩY : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)) ΩY)
    (φY : (deg(Y.X,0)).obj ΩY ≅ Q.cotangentObject hY hB)
    {ΩW : Mod[W.X]} (φW : (deg(W.X,0)).obj ΩW ≅ L.cotangentObject hW hD) :
    IsIso (biprod.desc
      (RelativeDmCotangentDescent hX hW hA hD p.left k.left x.left u.left e P L).val
      (RelativeDmCotangentDescent hY hW hB hD q.left k.left y.left v.left f Q L).val) := by
  obtain ⟨h0, -⟩ := bigJFixed_product_low hW hX hY hA hB hD x y xy u v uv p q k e f P Q L
  refine Stacks.WeilDeRham.isIso_of_isIso_homologyFunctor_zero _ h0 (fun n hn => ?_) (fun n hn => ?_)
  · have hz := Stacks.WeilDeRham.isIso_homologyFunctor_map_biprod_fst
      ((dmStackDerivedPullback x.left hX hW).obj (P.cotangentObject hX hA))
      ((dmStackDerivedPullback y.left hY hW).obj (Q.cotangentObject hY hB)) n
      (bigJFixed_pullback_single_zero hY hW y.left hΩY φY n hn)
    exact (bigJFixed_pullback_single_zero hX hW x.left hΩX φX n hn).of_iso (@asIso _ _ _ _ _ hz)
  · exact (Stacks.DerivedCategory.isZero_homologyFunctor_obj_singleFunctor_obj _ (Ne.symm hn)).of_iso
      ((homologyFunctor _ n).mapIso φW.symm)

end HodgeAtoms

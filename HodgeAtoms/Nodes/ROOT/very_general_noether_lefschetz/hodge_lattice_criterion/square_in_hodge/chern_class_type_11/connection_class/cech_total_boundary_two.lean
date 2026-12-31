module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.boundary
public import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic
public import StacksFrontier.Topology.Sheaves.Cohomology.CechToCohomology.DegreeOneComparison

public section

noncomputable section

open CategoryTheory TopologicalSpace Limits HomologicalComplex Opposite

namespace HodgeAtoms

/-- Bidegree boundary comparison in degree two: given a Čech 2-cycle `z`, elements
`t10` in bidegree `(1, 0)` and `t01` in bidegree `(0, 1)` whose Čech and resolution
differentials match the image of `z`, each other, and the restriction of a
global-sections 2-cycle `y`, the resolution augmentation of `[z]` and the restriction
augmentation of `[y]` give opposite classes in the homology of the total
Čech-resolution complex (after the canonical identification of the integer-indexed
and natural-number-indexed total complexes). -/
theorem cech_total_boundary_comparison_two
    (X : TopCat.{0}) (A : Type) (U : A → TopologicalSpace.Opens X)
    {F : CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (R : CategoryTheory.InjectiveResolution F)
    (z : (((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
        (A := AddCommGrpCat.{0}) U).obj
      ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
        AddCommGrpCat.{0}).obj F))).cycles 2)
    (t10 : CategoryTheory.ToType
      ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
          AddCommGrpCat.{0}).obj (R.cocomplex.X 0))).X 1)))
    (t01 : CategoryTheory.ToType
      ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
          (A := AddCommGrpCat.{0}) U).obj
        ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
          AddCommGrpCat.{0}).obj (R.cocomplex.X 1))).X 0)))
    (ht : ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 0))).d 1 2)) t10 =
      ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).map
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).map R.ι₀)).f 2))
        (ConcreteCategory.hom
          ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
              (A := AddCommGrpCat.{0}) U).obj
            ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
              AddCommGrpCat.{0}).obj F)).iCycles 2)) z))
    (hmid : ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 1))).d 0 1)) t01 =
      ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).map
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).map (R.cocomplex.d 0 1))).f 1)) t10)
    (y : (((((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
        AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj R.cocomplex)).cycles 2)
    (hy : ConcreteCategory.hom
        (Limits.Pi.lift (fun s : Fin 1 → A =>
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (R.cocomplex.X 2)).map
            (homOfLE (show (∏ᶜ fun j : Fin 1 => U (s j)) ≤ ⊤ from le_top)).op))
        (ConcreteCategory.hom
          (((((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
              AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
              (ComplexShape.up ℕ)).obj R.cocomplex).iCycles 2) y) =
      ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).map
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).map (R.cocomplex.d 1 2))).f 0)) t01) :
    ConcreteCategory.hom
        (((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj F)).extendHomologyIso
          ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap (cechResolutionAugmentation A U F R) (2 : ℤ) ≫
          (cechToSheafCohomologyComparison_total_homology_iso X A U R 2).hom))
      (ConcreteCategory.hom
        ((((CategoryTheory.cechComplexFunctor (C := TopologicalSpace.Opens X)
            (A := AddCommGrpCat.{0}) U).obj
          ((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj F)).homologyπ 2)) z) =
    -ConcreteCategory.hom
        (HomologicalComplex.homologyMap (restrictionAugmentation X A U R.cocomplex) 2)
      (ConcreteCategory.hom
        (((((CategoryTheory.sheafSections (Opens.grothendieckTopology X)
            AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj R.cocomplex).homologyπ 2) y) := by
  have h := cechDeRham_boundaryComparison X A U R z (-y) (-t01) (-t10)
    (by
      rw [map_neg]
      exact congrArg Neg.neg ht)
    (by
      rw [map_neg, map_neg]
      exact congrArg Neg.neg hmid)
    (by
      rw [map_neg, map_neg, map_neg]
      exact congrArg Neg.neg hy)
  dsimp only at h
  rw [map_neg, map_neg] at h
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  exact h.symm

end HodgeAtoms

end

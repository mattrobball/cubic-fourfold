module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u



/-- A scheme morphism `s` from the normal cone of a closed immersion `i : U ⟶ T` to the
deformation space of `i.ker` is the canonical special-fibre inclusion if it lies over the zero
section `t = 0` of `𝔸¹_T` through `U ↪ T` and, on every affine open `W ⊆ T`, pulls back `x · t⁻¹`
(for `x ∈ I(W)`) to the degree-one class `[x]` in `gr_{I(W)}(𝒪_T(W))`, where the chart
factorization on the normal-cone side uses the canonical comparison
`HodgeAtoms.normalConeAmbientComparison i` to `Spec_T(gr_I(𝒪_T))`, specified by
`HodgeAtoms.normalConeAmbientComparison_spec`. -/
def IsCanonicalDeformationSpecialFibre {U T : Scheme.{u}} (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s : ((Over.mk i.normalConeToBase)).left ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left) : Prop :=
  let cGlue := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
  let dGlue := Scheme.AffineZariskiSite.relativeGluingData
    (Scheme.IdealSheafData.extReesStructureMap_coequifibered i.ker)
  s ≫ (Scheme.IdealSheafData.deformationSpace i.ker).hom =
      ((Over.mk i.normalConeToBase)).hom ≫ i ≫ AffineSpace.homOfVector (𝟙 T) (fun _ => 0) ∧
    ∀ (W : T.AffineZariskiSite) (Q : Scheme.{u})
      (q : Q ⟶ ((Over.mk i.normalConeToBase)).left)
      (χC : Q ⟶ Spec (CommRingCat.of (i.ker.ideal ⟨W.1, W.2⟩).AssociatedGraded))
      (χD : Q ⟶ Spec (CommRingCat.of (extendedReesAlgebra (i.ker.ideal ⟨W.1, W.2⟩)))),
      q ≫ HodgeAtoms.normalConeAmbientComparison i = χC ≫ cGlue.cover.f W →
      q ≫ s = χD ≫ dGlue.cover.f W →
      ∀ x : ↥(i.ker.ideal ⟨W.1, W.2⟩ ^ 1),
        let xtInv : extendedReesAlgebra (i.ker.ideal ⟨W.1, W.2⟩) :=
          ⟨AddMonoidAlgebra.single (-1) x.1, fun m => by
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
            split_ifs with hm
            · subst hm; simpa using x.2
            · exact Ideal.zero_mem _⟩
        χD.appTop ((Scheme.ΓSpecIso _).inv xtInv) =
          χC.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))





end HodgeAtoms.Stack

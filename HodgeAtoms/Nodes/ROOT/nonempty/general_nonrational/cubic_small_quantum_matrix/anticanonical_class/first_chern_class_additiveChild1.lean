module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child2

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- The canonical rational first Chern class of an invertible sheaf on the complex points of a
smooth separated finite-type complex scheme, including schemes whose components have different
relative dimensions. It is the unique global class whose restrictions to every finite disjoint
clopen decomposition by constant relative dimension are the rationalized classes defined by the
exponential sequence on those pieces. The gluing proposition is a separate proof obligation. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.first_chern_class_additive.child1"]
noncomputable def rationalAlgebraicLineBundleFirstChernClass
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.QuasiCompact Y.hom]
    (hSeparated : AlgebraicGeometry.Scheme.IsSeparated Y.left)
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    ((forget₂ (ModuleCat ℚ) AddCommGrpCat).obj
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) 2).obj
          (Opposite.op (TopCat.of (AlgebraicGeometry.ComplexPoint Y))))) :=
  Classical.choose
    (rationalAlgebraicLineBundleFirstChernClass_gluing_existsUnique Y hSeparated N).exists

end HodgeAtoms


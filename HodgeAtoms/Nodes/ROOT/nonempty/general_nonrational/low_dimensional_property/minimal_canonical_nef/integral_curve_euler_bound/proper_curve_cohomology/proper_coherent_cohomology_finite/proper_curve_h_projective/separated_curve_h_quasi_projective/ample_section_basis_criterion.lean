module

public meta import HodgeAtoms.Blueprint.Attr

public import TauCeti.AlgebraicGeometry.LineBundle.Class

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/-!
`HasAffineSectionBasis` is the affine distinguished-open basis criterion of Stacks Project,
Properties, Proposition 28.27.13, Tag 01Q3(4). For every point in an open neighborhood, a
section of a positive tensor power has an affine nonvanishing locus containing the point and
contained in that neighborhood. Tensor powers are expressed using the existing monoid of
line-bundle classes: equality of classes means isomorphism of invertible sheaves. A section
is nonvanishing at a point precisely when it restricts to a local basis on some neighborhood.
Quasi-compactness is imposed by the users, rather than by this basis predicate.
-/

/-- An explicit ample-sheaf criterion: the affine nonvanishing loci of global sections of
positive tensor powers of an invertible sheaf form a basis for the topology. Every point in
every open neighborhood lies in such a locus contained in that neighborhood. The locus is
encoded by the condition that the section locally agrees with a basis of its invertible sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion"]
def HodgeAtoms.HasAffineSectionBasis (X : Scheme.{u})
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X) : Prop :=
  ∀ (W : X.Opens) (x : X), x ∈ W →
    ∃ (n : ℕ) (K : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
      (s : Γ(K.obj, ⊤)) (U : X.Opens),
      1 ≤ n ∧
        TauCeti.AlgebraicGeometry.LineBundleClass.mk K =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n ∧
        IsAffineOpen U ∧ x ∈ U ∧ U ≤ W ∧
        ∀ y : X, y ∈ U ↔
          ∃ (V : X.Opens), y ∈ V ∧
            ∃ (e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ K.obj.over V),
              K.obj.presheaf.map V.leTop.op s =
                Scheme.Modules.trivializationGenerator K.obj e

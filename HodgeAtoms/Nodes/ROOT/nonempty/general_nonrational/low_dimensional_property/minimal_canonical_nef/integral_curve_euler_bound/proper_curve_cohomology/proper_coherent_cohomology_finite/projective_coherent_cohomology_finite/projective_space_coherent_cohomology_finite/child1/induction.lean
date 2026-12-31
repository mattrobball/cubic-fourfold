module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.Algebra.UniformMulAction
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Topology.Sheaves.Cohomology.Instances

public section

-- Finding the sheafification instances behind `IsCoherent` over `Proj` takes longer than the
-- default limit.
set_option synthInstance.maxHeartbeats 200000

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

-- Elaborating `(kernel q).IsCoherent` over `Proj` needs more than the default limit.
set_option maxHeartbeats 1000000 in
/-- The long-exact-sequence induction for coherent cohomology: finite-dimensional twist
cohomology, coherent finite-twist presentations, and vanishing above dimension imply
finite-dimensional cohomology for every coherent module. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.induction"]
theorem projective_space_finite_dimensional_from_twists_and_presentations
    (k : Type u) [Field k] (n : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    let X := Proj A
    let f : X ⟶ Spec (.of k) :=
      Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))
    letI : X.Over (Spec (.of k)) := (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k) (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
    (∀ (m : ℤ) (j : ℕ),
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (Proj.twistingSheaf A m) j)) →
      (∀ (G : X.Modules), (SheafOfModules.IsCoherent G) →
        ∃ (r : ℕ) (m : Fin r → ℤ)
          (q : (∐ fun a : Fin r => Proj.twistingSheaf A (m a)) ⟶ G),
          Epi q ∧ (SheafOfModules.IsCoherent (kernel q))) →
      (∀ (G : X.Modules), (SheafOfModules.IsCoherent G) → ∀ (j : ℕ), n < j →
        Subsingleton (Sheaf.H
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj G) j)) →
      ∀ (G : X.Modules), (SheafOfModules.IsCoherent G) → ∀ (j : ℕ),
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G j) := by
  intro A X f htwists hpres hvan
  let : X.Over (Spec (.of k)) :=
    (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from
      ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k)
        (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
  have hstep : ∀ (j : ℕ),
      (∀ (K : X.Modules), (SheafOfModules.IsCoherent K) →
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology K (j + 1))) →
      ∀ (G : X.Modules), (SheafOfModules.IsCoherent G) →
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G j) := by
    intro j ih G hG
    obtain ⟨r, m, q, hq_epi, hK_coh⟩ := hpres G hG
    let F : Fin r → X.Modules := fun a => Proj.twistingSheaf A (m a)
    have : HasBiproduct F := HasBiproduct.of_hasCoproduct F
    have : ∀ a : Fin r,
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (F a) j) :=
      fun a => htwists (m a) j
    have : FiniteDimensional k
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (⨁ F) j) :=
      Module.Finite.equiv (Scheme.Modules.cohomologyBiproductLinearEquiv k F j).symm
    have : FiniteDimensional k
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (∐ F) j) :=
      Module.Finite.equiv
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso k (biproduct.isoCoproduct F) j)
    have : FiniteDimensional k
        (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (kernel q) (j + 1)) :=
      ih (kernel q) hK_coh
    let S : ShortComplex X.Modules := ShortComplex.mk (kernel.ι q) q (kernel.condition q)
    have hS : S.ShortExact := by
      refine
        { exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel q)
          mono_f := inferInstance
          epi_g := hq_epi }
    exact (TauCeti.AlgebraicGeometry.Scheme.Modules.exact_cohomologyMapBaseLinear_cohomologyδBaseLinear
      k X hS j).moduleFinite
  have hdesc : ∀ (d j : ℕ), n < j + d →
      ∀ (G : X.Modules), (SheafOfModules.IsCoherent G) →
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G j) := by
    intro d
    induction d with
    | zero =>
      intro j hj G hG
      have : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G j) :=
        hvan G hG j hj
      refine Module.Finite.of_fg_top ⟨∅, Submodule.ext fun x => ?_⟩
      simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot, Submodule.mem_top,
        iff_true]
      exact Subsingleton.elim x 0
    | succ d ih =>
      intro j hj
      exact hstep j (ih (j + 1) (by omega))
  intro G hG j
  exact hdesc (n + 1) j (by omega) G hG

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.RingTheory.GradedAlgebra.FiniteType

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms



section InvariantSections

variable {X Y : Scheme}

/-- The union of the nonvanishing loci of the positive-degree invariant sections. -/
def chamberSemistableLocus
    (p : X ⟶ Y) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y) (sectionMap : (W : Y.affineOpens) → (d : ℕ) →
      A.obj.gradedSectionsGrading W.1 d → Γ(TauCeti.tensorPow L.obj d, p ⁻¹ᵁ W.1)) : X.Opens :=
  ⨆ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
    (letI := isInvertible_lineBundleTensorPow L d
     (TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s))

/-- Chart equations for the chamber quotient morphism to the relative Proj of the
graded algebra. -/
def IsChamberQuotientOnCharts
    (p : X ⟶ Y) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y) (sectionMap : (W : Y.affineOpens) → (d : ℕ) →
      A.obj.gradedSectionsGrading W.1 d → Γ(TauCeti.tensorPow L.obj d, p ⁻¹ᵁ W.1))
    (π : (chamberSemistableLocus p L A sectionMap).toScheme ⟶
      CategoryTheory.CommMon.relativeProj A.obj) : Prop :=
  let V := chamberSemistableLocus p L A sectionMap
  ∀ (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
    let U := (letI := isInvertible_lineBundleTensorPow L d
      (TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s))
    let j := Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫ A.obj.relativeProjCover.f ⟨W.1, W.2⟩
    ∃ (hUV : U ≤ V) (hUW : U ≤ p ⁻¹ᵁ W.1)
      (φ : U.toScheme ⟶ Spec (.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1))),
      IsPullback (X.homOfLE hUV) φ π j ∧
      ∀ (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n • d)),
        let α := (Scheme.ΓSpecIso _).inv ≫ φ.appTop ≫
          (IsOpenImmersion.ΓIsoTop U.ι).hom ≫
          X.presheaf.map (eqToHom (Scheme.Opens.opensRange_ι U).symm).op
        let f := α (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1 t.2)
        let res := (TauCeti.tensorPow L.obj (n • d)).presheaf.map (homOfLE hUW).op
        res (sectionMap W (n • d) t) =
          f • res (sectionMap W (n • d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)

end InvariantSections




end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus
import all HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)

namespace HodgeAtoms

/-- The chamber semistable locus is the supremum of the nonvanishing loci of the
positive-degree sections from `A`. -/
theorem chamberSemistableLocus_eq_iSup {X Y : Scheme}
    (p : X ⟶ Y) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y) (sectionMap : (W : Y.affineOpens) → (d : ℕ) →
      A.obj.gradedSectionsGrading W.1 d → Γ(TauCeti.tensorPow L.obj d, p ⁻¹ᵁ W.1)) :
    chamberSemistableLocus p L A sectionMap =
      ⨆ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
        (letI := isInvertible_lineBundleTensorPow L d
         (TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s)) := by
  rfl

/-- The chart conditions for a morphism from the chamber semistable locus to the relative Proj:
each nonvanishing locus is the pullback of the standard chart, with the chart equations. -/
theorem isChamberQuotientOnCharts_iff {X Y : Scheme}
    (p : X ⟶ Y) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y) (sectionMap : (W : Y.affineOpens) → (d : ℕ) →
      A.obj.gradedSectionsGrading W.1 d → Γ(TauCeti.tensorPow L.obj d, p ⁻¹ᵁ W.1))
    (π : (chamberSemistableLocus p L A sectionMap).toScheme ⟶
      CategoryTheory.CommMon.relativeProj A.obj) :
    IsChamberQuotientOnCharts p L A sectionMap π ↔
      let V := chamberSemistableLocus p L A sectionMap
      ∀ (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
        let U := (letI := isInvertible_lineBundleTensorPow L d
          (TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s))
        let j := Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩
        ∃ (hUV : U ≤ V) (hUW : U ≤ p ⁻¹ᵁ W.1)
          (φ : U.toScheme ⟶
            Spec (.of (HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1))),
          IsPullback (X.homOfLE hUV) φ π j ∧
          ∀ (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n • d)),
            let α := (Scheme.ΓSpecIso _).inv ≫ φ.appTop ≫
              (IsOpenImmersion.ΓIsoTop U.ι).hom ≫
              X.presheaf.map (eqToHom (Scheme.Opens.opensRange_ι U).symm).op
            let f := α (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1)
              s.2 n t.1 t.2)
            let res := (TauCeti.tensorPow L.obj (n • d)).presheaf.map (homOfLE hUW).op
            res (sectionMap W (n • d) t) =
              f • res (sectionMap W (n • d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩) := by
  rfl

end HodgeAtoms

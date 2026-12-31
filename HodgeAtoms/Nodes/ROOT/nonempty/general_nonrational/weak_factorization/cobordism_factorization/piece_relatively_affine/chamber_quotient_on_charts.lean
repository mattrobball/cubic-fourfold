module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus.api

/-!
# Recognizing a chamber quotient on its standard charts
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)

namespace HodgeAtoms

/-- A morphism `q` from the chamber semistable locus to the relative Proj satisfies the chart
conditions of a chamber quotient if, for every section of positive degree, it pulls the standard
chart back to the nonvanishing locus through a ring map satisfying the chart equations. -/
theorem isChamberQuotientOnCharts_of_ringHom {X Y : Scheme}
    (p : X ⟶ Y) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (A : QuasiCoherentGradedAlgebra Y) (sectionMap : (W : Y.affineOpens) → (d : ℕ) →
      A.obj.gradedSectionsGrading W.1 d → Γ(TauCeti.tensorPow L.obj d, p ⁻¹ᵁ W.1))
    (q : (chamberSemistableLocus p L A sectionMap).toScheme ⟶ A.obj.relativeProj)
    (φ : ∀ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
      HomogeneousLocalization.Away (A.obj.gradedSectionsGrading W.1) s.1 →+*
        Γ(X, (TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s)))
    (hle : ∀ (W : Y.affineOpens) (d : ℕ) (_ : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
      (TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s) ≤
        chamberSemistableLocus p L A sectionMap)
    (hpb : ∀ (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d),
      IsPullback (X.homOfLE (hle W d hd s))
        (((TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s)).toSpecΓ ≫
          Spec.map (CommRingCat.ofHom (φ W d hd s))) q
        (Proj.awayι (A.obj.gradedSectionsGrading W.1) s.1 s.2 hd ≫
          A.obj.relativeProjCover.f ⟨W.1, W.2⟩))
    (heq : ∀ (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d)
      (n : ℕ) (t : A.obj.gradedSectionsGrading W.1 (n • d)),
      (TauCeti.tensorPow L.obj (n • d)).presheaf.map
          (homOfLE ((TauCeti.tensorPow L.obj d).nonvanishingLocus_le
            (sectionMap W d s))).op (sectionMap W (n • d) t) =
        (((Scheme.ΓSpecIso _).inv ≫
            (((TauCeti.tensorPow L.obj d).nonvanishingLocus
              (sectionMap W d s)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ W d hd s))).appTop ≫
            (IsOpenImmersion.ΓIsoTop
              ((TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s)).ι).hom ≫
          X.presheaf.map
            (eqToHom (Scheme.Opens.opensRange_ι
              ((TauCeti.tensorPow L.obj d).nonvanishingLocus (sectionMap W d s))).symm).op)
          (HomogeneousLocalization.Away.mk (A.obj.gradedSectionsGrading W.1) s.2 n t.1
            t.2)) •
          (TauCeti.tensorPow L.obj (n • d)).presheaf.map
            (homOfLE ((TauCeti.tensorPow L.obj d).nonvanishingLocus_le
              (sectionMap W d s))).op
            (sectionMap W (n • d) ⟨s.1 ^ n, SetLike.pow_mem_graded n s.2⟩)) :
    IsChamberQuotientOnCharts p L A sectionMap q := by
  rw [isChamberQuotientOnCharts_iff]
  intro V W d hd s
  exact ⟨hle W d hd s, (TauCeti.tensorPow L.obj d).nonvanishingLocus_le _, _, hpb W d hd s,
    heq W d hd s⟩

end HodgeAtoms

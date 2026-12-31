module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data

public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The defining property of the coordinate inclusion: over every affine open there is an
injective graded map into the homogeneous coordinate quotient, whose degree-`d` image consists of
the classes of the forms of weight `d * r` and which is compatible with the section inclusions. -/
theorem isTwistedCoordinateInclusion_iff {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p)
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) (hi : i ≫ A.relativeProjToBase = p.left)
    (Q : RelativeProjCoordinateQuotient A i p.left hi)
    (weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W))
    (twistingIso : ∀ d : ℕ, (Scheme.Modules.pullback i).obj
      (A.relativeProjTwistingSheaf (d : ℤ)) ≅ chamber.gradedSheaf d)
    (r : ℤ) (hr : r ∈ chamber.twists) {D : QuasiCoherentGradedAlgebra Y}
    (φ : D.obj ⟶ (chamber.invariantGradedAlgebra r hr).obj) :
    IsTwistedCoordinateInclusion chamber A i hi Q weight twistingIso r hr φ ↔
    ∀ W : Y.affineOpens,
    ∃ j : D.obj.gradedSectionsGrading W.1 →ₐᵍ[Γ(Y, W.1)] (Q.ideal W).quotientGrading,
      Function.Injective j ∧ ∀ d : ℕ,
        let toQuotient (s : D.obj.gradedSectionsGrading W.1 d) :
            (Q.ideal W).quotientGrading d :=
          ⟨j s.1, j.map_mem s.2⟩
        let f (s : D.obj.gradedSectionsGrading W.1 d) :
            (chamber.invariantGradedAlgebra r hr).obj.gradedSectionsGrading W.1 d :=
          ⟨CommMon.gradedSectionsGradedHom φ W.1 s.1,
            (CommMon.gradedSectionsGradedHom φ W.1).map_mem s.2⟩
        Set.range toQuotient =
          Set.range (fun s : {s : Γ(A.X d, W.1) // s ∈ weight W.1 d ((d : ℤ) * r)} =>
            (⟨Ideal.Quotient.mk (Q.ideal W).toIdeal (DirectSum.of _ d s.1),
              TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
                (A.of_mem_gradedSectionsGrading d s.1)⟩ : (Q.ideal W).quotientGrading d)) ∧
        ∀ s : D.obj.gradedSectionsGrading W.1 d,
          chamber.sectionMap r hr W d (f s) =
            (twistingIso d).hom.app (p.left ⁻¹ᵁ W.1) (Q.restrict W d (toQuotient s)) := by
  rfl

/-- The defining property of the comparison of relative `Proj` schemes induced by a graded map:
on every basic open of positive degree it is the map of degree-zero localizations. -/
theorem isCoordinateProjComparison_iff {Y : Scheme}
    (D E : QuasiCoherentGradedAlgebra Y) (φ : D.obj ⟶ E.obj)
    (e : Over.mk E.obj.relativeProjToBase ≅ Over.mk D.obj.relativeProjToBase) :
    IsCoordinateProjComparison D E φ e ↔
    ∀ (W : Y.AffineZariskiSite) (d : ℕ) (hd : 0 < d)
      (s : D.obj.gradedSectionsGrading W.toOpens d),
      let f := CommMon.gradedSectionsGradedHom φ W.toOpens
      Proj.awayι (E.obj.gradedSectionsGrading W.toOpens) (f s.1) (f.map_mem s.2) hd ≫
          colimit.ι E.obj.relativeProjGluingData.functor W ≫ e.hom.left =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map f s.1)) ≫
          Proj.awayι (D.obj.gradedSectionsGrading W.toOpens) s.1 s.2 hd ≫
          colimit.ι D.obj.relativeProjGluingData.functor W := by
  rfl

end HodgeAtoms

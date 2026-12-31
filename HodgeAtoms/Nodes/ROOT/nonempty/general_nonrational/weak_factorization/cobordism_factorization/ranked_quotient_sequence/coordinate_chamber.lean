module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.coordinate_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.restricted_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.section_homs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.image_subalgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_comparison
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import StacksFrontier.AlgebraicGeometry.Modules.SectionsLeftExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.coordinate_subalgebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.eventual_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.semistable_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.proj_comparison

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open Scheme.Modules
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj DirectSum

namespace HodgeAtoms

/-- A twist of a relative GIT chamber on an embedded scheme has a coordinate chamber, once the
restricted coordinates of pure weight are sections of pure weight. -/
@[blueprint "HodgeAtoms.nonempty_relativeGitCoordinateChamber"]
theorem nonempty_relativeGitCoordinateChamber {K : Type} [Field K] [Infinite K] {X Y : Scheme.{0}}
    {x : X ⟶ Spec (.of K)} {y : Y ⟶ Spec (.of K)}
    [ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver (Spec (.of K)) (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p)
    [QuasiCompact (p.left : X ⟶ Y)] [QuasiSeparated (p.left : X ⟶ Y)] [CompactSpace Y]
    (A : CommMon (GradedObject ℕ Y.Modules)) [∀ d, (A.X d).IsQuasicoherent]
    (i : X ⟶ A.relativeProj) [IsClosedImmersion i] (hi : i ≫ A.relativeProjToBase = p.left)
    (Q : RelativeProjCoordinateQuotient A i p.left hi)
    (weight : (W : Y.Opens) → (d : ℕ) → ℤ → Set Γ(A.X d, W))
    (tw : ∀ d : ℕ, (Scheme.Modules.pullback i).obj
      (A.relativeProjTwistingSheaf (d : ℤ)) ≅ chamber.gradedSheaf d)
    (r : ℤ) (hr : r ∈ chamber.twists)
    (hone : ∀ W : Y.affineOpens,
      (tw 0).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p.left hi
          W.1 0 (GradedMonoid.GOne.one (A := fun n => Γ(A.X n, W.1)))) =
        (1 : Γ(X, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)))
    (hmul : ∀ (W : Y.affineOpens) (m n : ℕ) (a : Γ(A.X m, W.1)) (b : Γ(A.X n, W.1)),
      (tw (m + n)).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i p.left
          hi W.1 (m + n) (GradedMonoid.GMul.mul (A := fun n => Γ(A.X n, W.1)) a b)) =
        (TauCeti.tensorPowAddIso chamber.lineBundle.obj n m).hom.app
          ((p.left : X ⟶ Y) ⁻¹ᵁ W.1)
          (tmulRight (TauCeti.tensorPow chamber.lineBundle.obj n)
            (L := TauCeti.tensorPow chamber.lineBundle.obj m)
            (U := (p.left : X ⟶ Y) ⁻¹ᵁ W.1)
            ((tw m).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1)
              (restrictedProjCoordinateSection A i p.left hi W.1 m a))
            ((tw n).hom.app ((p.left : X ⟶ Y) ⁻¹ᵁ W.1)
              (restrictedProjCoordinateSection A i p.left hi W.1 n b))))
    (hweight : ∀ (W : Y.affineOpens) (d : ℕ) (χ : ℤ) (a : Γ(A.X d, W.1)), a ∈ weight W.1 d χ →
      let G := (splitTorusOver (Spec (.of K)) (Fin 1)).X
      let pX : X ⟶ Y := p.left
      let P : Scheme.{0} := (G ⊗ Over.mk x).left
      let a_X : P ⟶ X := (Over.forget _).map (ModObj.smul (M := G) (X := Over.mk x))
      let q_X : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
      let π : P ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
      let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of K)))).counit.app
        (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
      ∀ hpre : q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) ≤ a_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1),
        let u : Γ(TauCeti.tensorPow chamber.lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
          (tw d).hom.app (pX ⁻¹ᵁ W.1) (restrictedProjCoordinateSection A i pX hi W.1 d a)
        (chamber.characterTwist 0 d).pullbackIso.hom.app (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1))
            (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow chamber.lineBundle.obj d)
              (pX ⁻¹ᵁ W.1) (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre u) =
          rankOneTorusCharacterOnOpen (π ≫ prZ) (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) χ •
            Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow chamber.lineBundle.obj d)
              (pX ⁻¹ᵁ W.1) u)
    (hzero : ∀ (W : Y.affineOpens) (d : ℕ) (χ : ℤ), (0 : Γ(A.X d, W.1)) ∈ weight W.1 d χ)
    (hdecomp : ∀ (W : Y.affineOpens) (d : ℕ) (a : Γ(A.X d, W.1)),
      ∃ (t : Finset ℤ) (f : ℤ → Γ(A.X d, W.1)),
        (∀ χ ∈ t, f χ ∈ weight W.1 d χ) ∧ a = ∑ χ ∈ t, f χ)
    [∀ d, (chamber.gradedSheaf d).IsQuasicoherent]
    (hcover : ∀ y : Y, ∃ U : Y.AffineZariskiSite, y ∈ U.toOpens ∧
      IsNoetherianRing (A.gradedSectionsGrading U.toOpens 0) ∧
      ∃ (k : ℕ) (x : Fin k → DirectSum ℕ fun d => Γ(A.X d, U.toOpens)),
        (∀ j, x j ∈ A.gradedSectionsGrading U.toOpens 1) ∧
        Algebra.adjoin (A.gradedSectionsGrading U.toOpens 0) (Set.range x) = ⊤) :
    Nonempty (RelativeGitCoordinateChamber chamber A i hi Q weight tw r hr) := by
  obtain ⟨D, φ, hinc, hiso⟩ := exists_twistedCoordinateInclusion chamber A i hi Q weight tw r hr
    hone hmul hweight hzero hdecomp
  obtain ⟨n₀, hn₀, hsurj⟩ := exists_forall_affine_surjective_restrictedProjCoordinateSection A i
    p.left hi (fun d => chamber.gradedSheaf d) tw hcover
  have hev : ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ d : ℕ, n₀ ≤ d → IsIso (φ.hom.hom d) :=
    ⟨n₀, hn₀, fun d hd => hiso d (hsurj d hd)⟩
  obtain ⟨e, he⟩ := exists_relativeProjComparison D (chamber.invariantGradedAlgebra r hr) φ hev
  exact ⟨⟨D, φ, hinc, hev,
    iSup_nonvanishingLocus_coordinate_eq_semistableLocus chamber r hr D φ hev, e, he⟩⟩

end HodgeAtoms

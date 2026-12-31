module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.invariant_graded_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.twisted_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.invertible_oka_coherent
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- For a linearized line bundle on a scheme with a multiplicative-group action and a quasi-compact
quasi-separated invariant morphism `p`, the character twists of all tensor powers exist, and for
every twist the invariant sections of the tensor powers form a quasi-coherent graded algebra on the
target, with the section inclusions of relative GIT chamber data. -/
theorem twistedInvariantAlgebra_exists
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S) [IsLocallyNoetherian X]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    (p : Over.mk x ⟶ Over.mk y) [QuasiCompact p.left] [QuasiSeparated p.left]
    (p_invariant :
      ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x) ≫ p =
        snd (splitTorusOver S (Fin 1)).X (Over.mk x) ≫ p)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (linearization :
      CoherentLinearizationGeneral (G := (splitTorusOver S (Fin 1)).X) x L.obj) :
    let G := (splitTorusOver S (Fin 1)).X
    let P : Scheme.{0} := (G ⊗ Over.mk x).left
    let a_X : P ⟶ X := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
    let q_X : P ⟶ X := (Over.forget S).map (snd G (Over.mk x))
    let π : P ⟶ G.left := (Over.forget S).map (fst G (Over.mk x))
    let prZ : G.left ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1))).left :=
      ((Over.mapPullbackAdj (specULiftZIsTerminal.from S)).counit.app
        (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
    let pX : X ⟶ Y := p.left
    ∃ characterTwist : ∀ (_ : ℤ) (d : ℕ),
        CoherentLinearizationGeneral (G := G) x (TauCeti.tensorPow L.obj d),
      (∀ (r : ℤ) (d : ℕ) (U : P.Opens)
        (m : Γ((Scheme.Modules.pullback a_X).obj (TauCeti.tensorPow L.obj d), U)),
        (pullbackTensorPowComparison q_X L.obj d).app U
            ((characterTwist r d).pullbackIso.hom.app U m) =
          rankOneTorusCharacterOnOpen (π ≫ prZ) U (-((d : ℤ) * r)) •
            (TauCeti.tensorPowMap linearization.pullbackIso.hom d).app U
              ((pullbackTensorPowComparison a_X L.obj d).app U m)) ∧
      ∀ r : ℤ, ∃ (A : QuasiCoherentGradedAlgebra Y)
        (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
          letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow L.obj d, pX ⁻¹ᵁ W.1) :=
            Module.compHom _ (pX.app W.1).hom
          A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
            Γ(TauCeti.tensorPow L.obj d, pX ⁻¹ᵁ W.1)),
        (∀ (W : Y.affineOpens) (d : ℕ), Function.Injective (sectionMap W d)) ∧
        (∀ {W W' : Y.affineOpens} (h : W ≤ W') (d : ℕ)
          (s : A.obj.gradedSectionsGrading W'.1 d),
          sectionMap W d
            ⟨A.obj.restrictGradedSectionsGradedHom (homOfLE h) s.1,
              (A.obj.restrictGradedSectionsGradedHom (homOfLE h)).map_mem s.2⟩ =
            (TauCeti.tensorPow L.obj d).presheaf.map
              (homOfLE (Set.preimage_mono h : pX ⁻¹ᵁ W.1 ≤ pX ⁻¹ᵁ W'.1)).op
              (sectionMap W' d s)) ∧
        (∀ (W : Y.affineOpens) (d : ℕ)
          (s : Γ(TauCeti.tensorPow L.obj d, pX ⁻¹ᵁ W.1)),
          s ∈ Set.range (sectionMap W d) ↔
            (let hpre : q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) ≤ a_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) :=
              (congrArg (fun f : (G ⊗ Over.mk x) ⟶ Over.mk y =>
                (f.left : P ⟶ Y) ⁻¹ᵁ W.1) p_invariant).symm.le
             (characterTwist r d).pullbackIso.hom.app (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1))
               (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow L.obj d) (pX ⁻¹ᵁ W.1)
                 (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre s) =
               Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow L.obj d) (pX ⁻¹ᵁ W.1) s)) ∧
        (∀ W : Y.affineOpens,
          sectionMap W 0 ⟨1, SetLike.one_mem_graded _⟩ = (1 : Γ(X, pX ⁻¹ᵁ W.1))) ∧
        (∀ (W : Y.affineOpens) (m n : ℕ)
          (s : A.obj.gradedSectionsGrading W.1 m)
          (t : A.obj.gradedSectionsGrading W.1 n),
          sectionMap W (n + m) ⟨t.1 * s.1, SetLike.mul_mem_graded t.2 s.2⟩ =
            (TauCeti.tensorPowAddIso L.obj m n).hom.app _
              (tmulRight (TauCeti.tensorPow L.obj m) (sectionMap W n t) (sectionMap W m s))) := by
  intro G P a_X q_X π prZ pX
  have hcoh : ∀ d : ℕ, SheafOfModules.IsCoherent (TauCeti.tensorPow L.obj d) := fun d => by
    have := isInvertible_lineBundleTensorPow L d
    exact invertibleOkaCoherent (TauCeti.tensorPow L.obj d)
  choose characterTwist hspec using fun (r : ℤ) (d : ℕ) =>
    characterTwist_exists x L.obj linearization r d (hcoh d)
  refine ⟨characterTwist, hspec, fun r => ?_⟩
  have : IsAffineHom q_X :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (splitTorusOver S (Fin 1)).X.hom x) inferInstance
  have hπ : a_X ≫ pX = q_X ≫ pX := congrArg CommaMorphism.left p_invariant
  obtain ⟨h1, hmul⟩ := characterTwistedFamily_unit_mul L.obj linearization.pullbackIso
    (π ≫ prZ) r (fun d => (characterTwist r d).pullbackIso) (fun d U m => hspec r d U m)
  exact invariantGradedAlgebra_exists hπ L (fun d => (characterTwist r d).pullbackIso) h1 hmul

end HodgeAtoms

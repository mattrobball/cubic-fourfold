module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The nonvanishing locus of a section coming from the invariant graded algebra at
the twist `r` is invariant under the action: its projection preimage in
`G ×_S X` is contained in its action preimage. -/
theorem chartOpen_invariant
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (p_invariant :
      ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x) ≫ p =
        snd (splitTorusOver S (Fin 1)).X (Over.mk x) ≫ p)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (characterTwist : ∀ (d : ℕ),
      @CoherentLinearizationGeneral S (splitTorusOver S (Fin 1)).X inferInstance
        X x instX (TauCeti.tensorPow lineBundle.obj d))
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (sectionMap_range_iff_invariant : ∀ (W : Y.affineOpens) (d : ℕ)
      (s : Γ(TauCeti.tensorPow lineBundle.obj d, (p.left : X ⟶ Y) ⁻¹ᵁ W.1)),
      s ∈ Set.range (sectionMap W d) ↔
        (let G := (splitTorusOver S (Fin 1)).X
         let pX : X ⟶ Y := p.left
         let a_X : (G ⊗ Over.mk x).left ⟶ X :=
           (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
         let q_X : (G ⊗ Over.mk x).left ⟶ X :=
           (Over.forget S).map (snd G (Over.mk x))
         let hpre : q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) ≤ a_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) :=
           (congrArg (fun f : (G ⊗ Over.mk x) ⟶ Over.mk y =>
             (f.left : (G ⊗ Over.mk x).left ⟶ Y) ⁻¹ᵁ W.1) p_invariant).symm.le
         (characterTwist d).pullbackIso.hom.app (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1))
           (Scheme.Hom.pullbackSectionsLE a_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1)
             (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre s) =
           Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1) s))
    (W : Y.affineOpens) (d : ℕ) (s : A.obj.gradedSectionsGrading W.1 d) :
    (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ
        ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
      ≤ (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left ⁻¹ᵁ
        ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) := by
  classical
  let G := (splitTorusOver S (Fin 1)).X
  let pX : X ⟶ Y := p.left
  let a_X : (G ⊗ Over.mk x).left ⟶ X :=
    (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk x))
  let q_X : (G ⊗ Over.mk x).left ⟶ X :=
    (Over.forget S).map (snd G (Over.mk x))
  let hpre : q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) ≤ a_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) :=
    (congrArg (fun f : (G ⊗ Over.mk x) ⟶ Over.mk y =>
      (f.left : (G ⊗ Over.mk x).left ⟶ Y) ⁻¹ᵁ W.1) p_invariant).symm.le
  letI := isInvertible_lineBundleTensorPow lineBundle d
  have hinv := (sectionMap_range_iff_invariant W d (sectionMap W d s)).mp ⟨s, rfl⟩
  have h1 : ((Scheme.Modules.pullback a_X).obj (TauCeti.tensorPow lineBundle.obj d)).nonvanishingLocus
        (a_X.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1)
          (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre (sectionMap W d s))
      = (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) ⊓
        a_X ⁻¹ᵁ ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) :=
    a_X.nonvanishingLocus_pullbackSectionsLE hpre _
  have h2 : ((Scheme.Modules.pullback q_X).obj (TauCeti.tensorPow lineBundle.obj d)).nonvanishingLocus
        ((characterTwist d).pullbackIso.hom.app (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1))
          (a_X.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1)
            (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre (sectionMap W d s)))
      = ((Scheme.Modules.pullback a_X).obj (TauCeti.tensorPow lineBundle.obj d)).nonvanishingLocus
        (a_X.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1)
          (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) hpre (sectionMap W d s)) :=
    Scheme.Modules.nonvanishingLocus_hom_app (characterTwist d).pullbackIso _
  have h3 : ((Scheme.Modules.pullback q_X).obj (TauCeti.tensorPow lineBundle.obj d)).nonvanishingLocus
        (Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1)
          (sectionMap W d s))
      = q_X ⁻¹ᵁ ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) :=
    q_X.nonvanishingLocus_pullbackSections _
  have heq : (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) ⊓
        a_X ⁻¹ᵁ ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s))
      = q_X ⁻¹ᵁ ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) := by
    rw [← h1, ← h2, hinv, h3]
  intro z hz
  have hzW : z ∈ q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1) := by
    have hle := Scheme.Modules.nonvanishingLocus_le (sectionMap W d s)
    exact Set.preimage_mono hle hz
  have hmem : z ∈ (q_X ⁻¹ᵁ (pX ⁻¹ᵁ W.1)) ⊓
      a_X ⁻¹ᵁ ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) := by
    rw [heq]
    exact hz
  exact hmem.2

end HodgeAtoms

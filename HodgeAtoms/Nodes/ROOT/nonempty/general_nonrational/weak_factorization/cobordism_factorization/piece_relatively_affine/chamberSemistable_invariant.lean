module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartOpen_invariant
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.chamberSemistableLocus.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- The chamber semistable locus is invariant under the action: its projection
preimage in `G ×_S X` is contained in its action preimage, as each chart
nonvanishing locus in the supremum is. -/
theorem chamberSemistable_invariant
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
           Scheme.Hom.pullbackSections q_X (TauCeti.tensorPow lineBundle.obj d) (pX ⁻¹ᵁ W.1) s)) :
    (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ
        (chamberSemistableLocus p.left lineBundle A (fun W d s => sectionMap W d s))
      ≤ (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left ⁻¹ᵁ
        (chamberSemistableLocus p.left lineBundle A (fun W d s => sectionMap W d s)) := by
  intro z hz
  have hz' : (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left z ∈
      chamberSemistableLocus p.left lineBundle A (fun W d s => sectionMap W d s) := hz
  rw [chamberSemistableLocus_eq_iSup] at hz'
  obtain ⟨W, hW⟩ := TopologicalSpace.Opens.mem_iSup.mp hz'
  obtain ⟨d, hd'⟩ := TopologicalSpace.Opens.mem_iSup.mp hW
  obtain ⟨hd, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp hd'
  obtain ⟨s, hs⟩ := TopologicalSpace.Opens.mem_iSup.mp hs
  have hinv := chartOpen_invariant x y p p_invariant lineBundle characterTwist A sectionMap
    sectionMap_range_iff_invariant W d s
  have hmem := hinv hs
  show (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left z ∈
    chamberSemistableLocus p.left lineBundle A (fun W' d' s' => sectionMap W' d' s')
  rw [chamberSemistableLocus_eq_iSup]
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨W, TopologicalSpace.Opens.mem_iSup.mpr
    ⟨d, TopologicalSpace.Opens.mem_iSup.mpr ⟨hd, TopologicalSpace.Opens.mem_iSup.mpr ⟨s, hmem⟩⟩⟩⟩

end HodgeAtoms

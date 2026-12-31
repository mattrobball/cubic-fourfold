module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceCoordinates
public import StacksFrontier.LinearAlgebra.SymmetricPower.Presentation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped AlgebraicGeometry
namespace HodgeAtoms

universe u

/-- The projective spectrum of the symmetric algebra exists in two gradings, by symmetric
powers and by the TauCeti homogeneous submodules; the identity of the symmetric algebra
is a graded isomorphism between them over `Spec R`. -/
theorem nodalEtaleProjIso (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M]
    [Module R M] :
    ∃ e : AlgebraicGeometry.Proj (fun n => Stacks.SymPow.symmetricPower n R M) ≅
        AlgebraicGeometry.Proj (homogeneousSubmodule R M),
      e.hom ≫ projToSpec R M =
        Stacks.AlgebraicGeometry.projectiveSpaceOfModuleToSpec R M := by
  let Φ : (fun n => Stacks.SymPow.symmetricPower n R M) →+*ᵍ homogeneousSubmodule R M :=
    { toRingHom := RingHom.id _
      map_mem := by
        intro n x hx
        exact hx }
  let Ψ : homogeneousSubmodule R M →+*ᵍ (fun n => Stacks.SymPow.symmetricPower n R M) :=
    { toRingHom := RingHom.id _
      map_mem := by
        intro n x hx
        exact hx }
  have hΦΨ : Φ.comp Ψ = GradedRingHom.id _ := by
    ext x
    rfl
  have hΨΦ : Ψ.comp Φ = GradedRingHom.id _ := by
    ext x
    rfl
  have hfΦ := HomogeneousIdeal.irrelevant_le_map_of_surjective Φ (fun x => ⟨x, rfl⟩)
  have hfΨ := HomogeneousIdeal.irrelevant_le_map_of_surjective Ψ (fun x => ⟨x, rfl⟩)
  refine ⟨⟨AlgebraicGeometry.Proj.map Ψ hfΨ, AlgebraicGeometry.Proj.map Φ hfΦ, ?_, ?_⟩, ?_⟩
  · rw [← AlgebraicGeometry.Proj.map_comp]
    simp only [hΨΦ]
    exact AlgebraicGeometry.Proj.map_id
  · rw [← AlgebraicGeometry.Proj.map_comp]
    simp only [hΦΨ]
    exact AlgebraicGeometry.Proj.map_id
  · have hzero : (Ψ.gradedZeroRingHom).comp (algebraMap R ↥(homogeneousSubmodule R M 0)) =
        algebraMap R ↥(Stacks.SymPow.symmetricPower 0 R M) := by
      ext r
      rfl
    rw [TauCeti.SymmetricAlgebra.projToSpec_def, ← Category.assoc,
      AlgebraicGeometry.Proj.map_toSpecZero, Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, hzero]
    rfl

/-- Projective `n`-space embeds over `R` into the projective spectrum of the symmetric
algebra on `n + 2` coordinate copies of `R`, by projecting away the last coordinate. -/
theorem nodalEtaleProjEmbedding (R : Type u) [CommRing R] (n : ℕ) :
    ∃ j : AlgebraicGeometry.Proj (homogeneousSubmodule R (Fin (n + 1) → R)) ⟶
        AlgebraicGeometry.Proj (homogeneousSubmodule R (ULift.{u} (Fin (n + 2)) → R)),
      IsClosedImmersion j ∧
        j ≫ projToSpec R (ULift.{u} (Fin (n + 2)) → R) = projToSpec R (Fin (n + 1) → R) := by
  have hψ : ∃ ψ : (ULift.{u} (Fin (n + 2)) → R) →ₗ[R] (Fin (n + 1) → R),
      Function.Surjective ψ := by
    refine ⟨LinearMap.pi (fun i => LinearMap.proj (ULift.up (Fin.castSucc i))), fun g =>
      ⟨fun j => if h : j.down.val < n + 1 then g ⟨j.down.val, h⟩ else 0, ?_⟩⟩
    funext i
    have hi : (Fin.castSucc i).val < n + 1 := i.isLt
    simp only [LinearMap.pi_apply, LinearMap.proj_apply, dif_pos hi]
    exact congrArg g (Fin.ext rfl)
  obtain ⟨ψ, hψ⟩ := hψ
  exact ⟨AlgebraicGeometry.Proj.map (SymmetricAlgebra.gradedMap R ψ)
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (SymmetricAlgebra.gradedMap_surjective R ψ hψ)),
    AlgebraicGeometry.Proj.isClosedImmersion_map _ _
      (SymmetricAlgebra.gradedMap_surjective R ψ hψ),
    AlgebraicGeometry.Proj.map_gradedMap_projToSpec R ψ _⟩

/-- A closed immersion into projective `n`-space over a ring `R` gives a closed immersion
into the projective spectrum of the symmetric algebra on at least two coordinates of `R`,
over `Spec R`. -/
theorem nodalEtaleProj {R : Type u} [CommRing R] {Z : Scheme.{u}} {n : ℕ}
    (h : Z ⟶ Spec (CommRingCat.of R))
    (i : Z ⟶ Stacks.AlgebraicGeometry.projectiveSpaceOverRing n (CommRingCat.of R))
    [IsClosedImmersion i]
    (hi : i ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverRing n (CommRingCat.of R) ↘
      Spec (CommRingCat.of R)) = h) :
    ∃ c : ℕ, ∃ j : Z ⟶ AlgebraicGeometry.Proj
        (homogeneousSubmodule R (ULift.{u} (Fin (c + 2)) → R)),
      IsClosedImmersion j ∧ j ≫ projToSpec R (ULift.{u} (Fin (c + 2)) → R) = h := by
  obtain ⟨e1, he1⟩ : ∃ e : Stacks.AlgebraicGeometry.projectiveSpaceOverRing n
        (CommRingCat.of R) ≅
        Stacks.AlgebraicGeometry.projectiveSpaceOfModule R (Fin (n + 1) → R),
      e.hom ≫ Stacks.AlgebraicGeometry.projectiveSpaceOfModuleToSpec R (Fin (n + 1) → R) =
        (Stacks.AlgebraicGeometry.projectiveSpaceOverRing n (CommRingCat.of R) ↘
          Spec (CommRingCat.of R)) := by
    let b := Pi.basisFun R (Fin (n + 1))
    let e := Stacks.AlgebraicGeometry.basisProjectiveSpaceOfModuleIso b
    have hw : e.hom.left ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverRing n
          (CommRingCat.of R) ↘ Spec (CommRingCat.of R)) =
        (Stacks.AlgebraicGeometry.projectiveSpaceOfModule R (Fin (n + 1) → R) ↘
          Spec (CommRingCat.of R)) := by
      simpa using e.hom.w
    have hid : e.inv.left ≫ e.hom.left = 𝟙 _ := by
      have h := congrArg (Over.forget (Spec (CommRingCat.of R))).map (Iso.inv_hom_id e)
      simpa using h
    refine ⟨(Over.forget (Spec (CommRingCat.of R))).mapIso e |>.symm, ?_⟩
    show e.inv.left ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOfModule R
        (Fin (n + 1) → R) ↘ Spec (CommRingCat.of R)) = _
    exact (congrArg (fun t => e.inv.left ≫ t) hw.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOverRing n
            (CommRingCat.of R) ↘ Spec (CommRingCat.of R))) hid).trans
          (Category.id_comp _)))
  obtain ⟨e2, he2⟩ := nodalEtaleProjIso R (Fin (n + 1) → R)
  obtain ⟨j0, hj0closed, hj0over⟩ := nodalEtaleProjEmbedding R n
  refine ⟨n, i ≫ e1.hom ≫ e2.hom ≫ j0, ?_, ?_⟩
  · haveI := hj0closed
    exact inferInstance
  · simp only [Category.assoc, hj0over, he2, he1, hi]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.cartier_section_kernel_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.invertibleSheaf_iso_obj
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Naturality
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.LinearAlgebra.FreeModule.PID

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The conormal of the standard zero section of the projective line is trivial
over an arbitrary base. We descend the calculation to the integer base. -/
@[blueprint "scaling_endpoint_zero_conormal_trivial"]
theorem scalingEndpointZeroConormalTrivial (X : Scheme.{0}) :
    let t : X ⟶ ProjectiveSpace (Fin 2) X := (scalingActionEndpoint (B := X) (0 : Fin 2)).left
    Nonempty ((Scheme.Modules.pullback t).obj t.ker.sheaf ≅ 𝟙_ X.Modules) := by
  classical
  intro t
  let S := Spec (CommRingCat.of ℤ)
  let f : X ⟶ S := specZIsTerminal.from X
  let s : S ⟶ ProjectiveSpace (Fin 2) S := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  let p := ProjectiveSpace.toBase (Fin 2) S
  let q := ProjectiveSpace.toBase (Fin 2) X
  have hs : s ≫ p = 𝟙 S := (scalingActionEndpoint (B := S) (0 : Fin 2)).w
  have ht : t ≫ q = 𝟙 X := (scalingActionEndpoint (B := X) (0 : Fin 2)).w
  let D := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
  let P := Proj D
  let b := terminal.from P
  let u : ProjectiveSpace (Fin 2) X ⟶ P := pullback.snd (terminal.from X) b
  let v : ProjectiveSpace (Fin 2) S ⟶ P := pullback.snd (terminal.from S) b
  let g : ProjectiveSpace (Fin 2) X ⟶ ProjectiveSpace (Fin 2) S :=
    pullback.lift (q ≫ f) u (terminal.hom_ext _ _)
  have hg : g ≫ p = q ≫ f := pullback.lift_fst _ _ _
  have hv : g ≫ v = u := pullback.lift_snd _ _ _
  have hsq : IsPullback q g f p := by
    refine IsPullback.of_bot ?_ hg.symm (IsPullback.of_hasPullback (terminal.from S) b)
    rw [hv, show f ≫ terminal.from S = terminal.from X from terminal.hom_ext _ _]
    exact IsPullback.of_hasPullback (terminal.from X) b
  set_option backward.isDefEq.respectTransparency false in
  have hc : t ≫ g = f ≫ s := by
    apply (IsPullback.of_hasPullback (terminal.from S) b).hom_ext
    · change (t ≫ g) ≫ p = (f ≫ s) ≫ p
      rw [Category.assoc, hg, ← Category.assoc, ht, Category.id_comp,
        Category.assoc, hs, Category.comp_id]
    · change (t ≫ g) ≫ v = (f ≫ s) ≫ v
      rw [Category.assoc, hv, Category.assoc]
      dsimp only [t, s, u, v, b, P, D, scalingActionEndpoint]
      simp only [Over.homMk_left, pullback.lift_snd, Proj.fromOfGlobalSections_naturality]
      congr 1
      ext j <;> simp [apply_ite]
      split <;> simp [*]
  have : SmoothOfRelativeDimension 1 p := projective_space_smooth_relative_dimension 1
  have : SmoothOfRelativeDimension 1 q := projective_space_smooth_relative_dimension 1
  have : IsSeparated p := inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  have : IsSeparated q := inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) X))
  obtain ⟨hker, hiso⟩ := cartierSectionKernelBaseChange q g f p hsq s t hs ht hc
  have : IsClosedImmersion s := Scheme.Hom.isClosedImmersion_of_comp_eq_id s hs
  have hCartier : s.ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id s hs ⊤ (fun _ _ => Set.mem_univ _)
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf S :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback s).obj hCartier.toInvertibleSheaf
  let M := AlgebraicGeometry.moduleSpecΓFunctor.obj L.obj
  have : Module.Invertible ℤ M :=
    TauCeti.AlgebraicGeometry.InvertibleSheaf.invertible_moduleSpecΓ L
  have hfree : Module.Free ℤ M :=
    Module.Free.of_injective_of_projective_of_isPrincipalIdealRing
      (LinearMap.id : M →ₗ[ℤ] M) Function.injective_id
  obtain ⟨eL⟩ :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_iso_trivial_iff_free L).2 hfree
  obtain ⟨e⟩ := invertibleSheaf_iso_obj L
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial S) eL
  have he : L.obj = (Scheme.Modules.pullback s).obj s.ker.sheaf := by simp [L]
  let e0 : (Scheme.Modules.pullback s).obj s.ker.sheaf ≅ 𝟙_ S.Modules :=
    eqToIso he.symm ≪≫ e ≪≫ TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialObjIsoUnit S
  exact ⟨(Scheme.IdealSheafData.pullbackCompComapSheafIso s.ker g t hker.symm).symm ≪≫
    eqToIso (congrArg (fun a => (Scheme.Modules.pullback a).obj s.ker.sheaf) hc) ≪≫
    (Scheme.Modules.pullbackComp f s).symm.app s.ker.sheaf ≪≫
    (Scheme.Modules.pullback f).mapIso e0 ≪≫ Scheme.Modules.pullbackObjUnitIso f⟩

end HodgeAtoms

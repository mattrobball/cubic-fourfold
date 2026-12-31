module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphismChild3
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Graded.Shift

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TopCat
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The explicit localized section maps form a morphism of presheaves of modules. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism.child4"]
def gradedModuleInducedSheafMorphismAsPresheafHom
    {M N : Type}
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝]
    [SetLike.GradedSMul 𝒜ℤ 𝓝]
    (ψ : M →ₗ[R] N)
    (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0) :
    (associatedGradedModuleSheafOnProj 𝓜).val ⟶
      (associatedGradedModuleSheafOnProj 𝓝).val := by
  let O := (Proj 𝒜).ringCatSheaf.obj
  -- Package native module maps with abstract presheaves. This keeps elaboration
  -- from reconstructing the local fraction data at the categorical boundary.
  let build (P Q : PresheafOfModules O)
      (maps : ∀ U, P.obj U → Q.obj U)
      (hadd : ∀ U s t, maps U (s + t) = maps U s + maps U t)
      (hsmul : ∀ U (r : O.obj U) s, maps U (r • s) = r • maps U s)
      (hres : ∀ {U V} (f : U ⟶ V) s,
        maps V (P.map f s) = Q.map f (maps U s)) : P ⟶ Q := by
    let app (U) : P.obj U ⟶ Q.obj U :=
      (ModuleCat.homEquiv (M := P.obj U) (N := Q.obj U)).symm
        { toFun := maps U
          map_add' := hadd U
          map_smul' := hsmul U }
    refine PresheafOfModules.Hom.mk app ?_
    intro U V f
    ext s
    exact hres f s
  let F := gradedModuleInducedSheafMorphismSectionMap 𝓜 𝓝 ψ hψ
  apply build (associatedGradedModuleSheafOnProj 𝓜).val
    (associatedGradedModuleSheafOnProj 𝓝).val (fun U => (F U).1)
  · intro U s t
    apply Subtype.ext
    funext x
    change ((F U).1 (s + t)).1 x = ((F U).1 s).1 x + ((F U).1 t).1 x
    let L := LocalizedModule.map
      (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) ψ
    exact ((F U).2.1 (s + t) x).trans
      ((L.map_add (s.1 x) (t.1 x)).trans
        (congrArg₂ (· + ·) ((F U).2.1 s x).symm ((F U).2.1 t x).symm))
  · exact fun U => (F U).2.2
  · intro U V f s
    apply Subtype.ext
    funext x
    change ((F V).1 ((associatedGradedModuleSheafOnProj 𝓜).val.map f s)).1 x =
      ((F U).1 s).1 (f.unop x)
    have hleft := (F V).2.1 ((associatedGradedModuleSheafOnProj 𝓜).val.map f s) x
    have hright := (F U).2.1 s (f.unop x)
    exact hleft.trans hright.symm

end HodgeAtoms

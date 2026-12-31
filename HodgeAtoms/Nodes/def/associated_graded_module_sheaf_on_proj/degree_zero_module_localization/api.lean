module

public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization
import all HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization

public section

/-- Membership in the degree-zero localization is membership in the span of degree-zero fractions. -/
theorem mem_associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization_iff
    {k A M : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [AddCommMonoid M] [Module A M] [Module k M] [IsScalarTower k A M]
    (𝒜 : ℤ → Submodule k A) (𝓜 : ℤ → Submodule k M)
    [GradedRing 𝒜] [SetLike.GradedSMul 𝒜 𝓜]
    (d : {d : ℤ // 0 < d}) (g : {g : A // g ∈ 𝒜 d.val}) (x : LocalizedModule.Away g.val M) :
    x ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜 𝓜 d g ↔
      letI : Module (HomogeneousLocalization.Away 𝒜 g.val) (LocalizedModule.Away g.val M) :=
        @Module.compHom (Localization (Submonoid.powers g.val))
          (HomogeneousLocalization.Away 𝒜 g.val) (LocalizedModule.Away g.val M)
          inferInstance inferInstance
          (LocalizedModule.moduleOfIsLocalization
            (S := Submonoid.powers g.val) (M := M) (T := Localization (Submonoid.powers g.val)))
          inferInstance
          (algebraMap (HomogeneousLocalization.Away 𝒜 g.val)
            (Localization (Submonoid.powers g.val)))
      x ∈ Submodule.span (HomogeneousLocalization.Away 𝒜 g.val)
    {z | ∃ n : ℕ, ∃ m : M, m ∈ 𝓜 (n • d.val) ∧
      g.val ^ n ∈ 𝒜 (n • d.val) ∧
      z = LocalizedModule.mk m ⟨g.val ^ n, (Submonoid.mem_powers_iff _ _).2 ⟨n, rfl⟩⟩} :=
  Iff.rfl

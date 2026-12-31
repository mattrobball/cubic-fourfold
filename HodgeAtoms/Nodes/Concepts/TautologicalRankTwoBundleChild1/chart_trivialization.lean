module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1.chart_trivialization.kernel_free
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1.chart_trivialization.pullback_iso_tilde_kernel

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

variable (𝕜 : Type u) [Field 𝕜] (V : Type u) [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]

set_option quotPrecheck false in
local notation "Gr" => Module.Grassmannian.scheme 𝕜 V (Module.finrank 𝕜 V - 2)
set_option quotPrecheck false in
local notation "p" => Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)
set_option quotPrecheck false in
local notation "V₀" => ModuleCat.of (CommRingCat.of 𝕜) V
set_option quotPrecheck false in
local notation "T" => (Scheme.Modules.pullback p).obj (tilde V₀)

/-- The stalkwise tautological submodule is free on two generators on each standard chart. -/
@[blueprint "grassmannian_rank_two_chart_trivialization"]
theorem tautologicalRankTwoBundle_chart_trivialization
    (hV : 2 ≤ Module.finrank 𝕜 V)
    (sub : SheafOfModules.Submodule T)
    (stalkMap :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ x : Gr, ((Gr).presheaf.stalk x ⊗[𝕜] V) →ₗ[(Gr).presheaf.stalk x] (T).presheaf.stalk x)
    (hStalkMap :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ (x : Gr) (v : V), stalkMap x (1 ⊗ₜ[𝕜] v) =
        (T).presheaf.germ (p ⁻¹ᵁ ⊤) x trivial
          ((p).pullbackSections (tilde V₀) ⊤ ((tilde.toOpen V₀ ⊤).hom v)))
    (hsub :
      letI : (Gr).Over (Spec (.of 𝕜)) := ⟨p⟩
      ∀ U : (Gr).Opensᵒᵖ, sub.toSubmodule.obj U =
        ⨅ x : U.unop, Submodule.comap ((T).germₗ x)
          ((Submodule.map (stalkMap x.1)
            ((Module.Grassmannian.schemeHomEquiv 𝕜 V (Module.finrank 𝕜 V - 2) ((Gr).presheaf.stalk x.1)).symm
              ⟨(Gr).fromSpecStalk x.1, (Gr).fromSpecStalk_comp_over (k := 𝕜) x.1⟩).toSubmodule
            ).restrictScalars Γ(Gr, U.unop)))
    (a : Fin (Module.finrank 𝕜 V - 2) → V) :
    Nonempty ((Scheme.Modules.pullback (Module.Grassmannian.chartι 𝕜 a)).obj
      sub.toSheafOfModules ≅ SheafOfModules.free (ULift.{u} (Fin 2))) := by
  obtain ⟨e⟩ := grassmannianChartUniversalKernel_free 𝕜 V hV a
  obtain ⟨hPull⟩ :=
    grassmannianChartPullback_iso_tildeKernel 𝕜 V sub stalkMap hStalkMap hsub a
  let A := Module.Grassmannian.ChartAlgebra 𝕜 a
  let R : CommRingCat.{u} := CommRingCat.of A
  let ι : Type u := ULift.{u} (Fin 2)
  let eIso :
      ModuleCat.of R (ι →₀ A) ≅
        ModuleCat.of R (LinearMap.ker
          ((Module.Grassmannian.ChartAlgebra.universalLinearMap 𝕜 a).liftBaseChange A)) :=
    LinearEquiv.toModuleIso e
  let eTilde :
      AlgebraicGeometry.tilde (ModuleCat.of R (ι →₀ A)) ≅
        AlgebraicGeometry.tilde (ModuleCat.of R (LinearMap.ker
          ((Module.Grassmannian.ChartAlgebra.universalLinearMap 𝕜 a).liftBaseChange A))) :=
    (AlgebraicGeometry.tilde.functor R).mapIso eIso
  exact ⟨hPull ≪≫ eTilde.symm ≪≫ AlgebraicGeometry.tildeFinsupp (R := R) ι⟩

end HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle

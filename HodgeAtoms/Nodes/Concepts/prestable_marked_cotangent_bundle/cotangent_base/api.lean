module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
import all HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.DifferentialSections

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Nodes.Concepts

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Factor the section comparison through a differential map carrying the
universal differential of each local function to that of its pullback. -/
theorem schemeSectionCotangentPullback_factor_d
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U) (π' : U' ⟶ M') (σ' : S' ⟶ U')
    (f : S' ⟶ S) (φ : U' ⟶ U) (g : M' ⟶ M)
    (hπ : φ ≫ π = π' ≫ g) (hσ : σ' ≫ φ = f ≫ σ) :
    let Ω := (HodgeAtoms.schemeDifferentialPair π).1
    let Ω' := (HodgeAtoms.schemeDifferentialPair π').1
    ∃ δ : (Scheme.Modules.pullback φ).obj Ω ⟶ Ω',
      schemeSectionCotangentPullback π σ π' σ' f φ g hπ hσ =
        (Scheme.Modules.pullback f).map (eqToHom (gwMarkedSectionCotangentLine_eq π σ)) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hσ.symm)).hom.app Ω ≫
        (Scheme.Modules.pullback σ').map δ ≫ eqToHom (gwMarkedSectionCotangentLine_eq π' σ').symm ∧
      ∀ (V : U.Opens) (x : Γ(U, V)),
        δ.app (φ ⁻¹ᵁ V) (φ.pullbackSections Ω V ((HodgeAtoms.schemeDifferentialPair π).2.d x)) =
          (HodgeAtoms.schemeDifferentialPair π').2.d (φ.app V x) := by
  intro Ω Ω'
  let κ := (Scheme.Modules.pullback φ).map (gwToRelativeDifferentials π) ≫
    Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap φ π π' g hπ ≫
      ofRelativeDifferentials π'
  refine ⟨κ, ?_, fun V x => ?_⟩
  · rw [schemeSectionCotangentPullback_eq_relativeDifferentials,
      Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
    simp only [Category.assoc]
    rfl
  · have h₁ : (gwToRelativeDifferentials π).app V ((gwUniversalDerivation π).d x) =
        (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π).d x :=
      congrArg (fun d => d.d x) (gwUniversalDerivation_postcomp_gwToRelativeDifferentials π)
    have h₂ : (ofRelativeDifferentials π').app (φ ⁻¹ᵁ V)
        ((Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation π').d (φ.app V x)) =
        (gwUniversalDerivation π').d (φ.app V x) :=
      congrArg (fun d => d.d (φ.app V x)) (universalRelativeDerivation_postcomp_ofRelativeDifferentials π')
    change κ.app _ (φ.pullbackSections (gwCotangentΩ π) V ((gwUniversalDerivation π).d x)) =
      (gwUniversalDerivation π').d (φ.app V x)
    dsimp only [κ]
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, Scheme.Hom.pullbackSections_naturality, h₁,
      Scheme.Hom.pullbackSections_apply]
    exact (congrArg ((ofRelativeDifferentials π').app (φ ⁻¹ᵁ V))
      (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d g hπ V x)).trans h₂

end HodgeAtoms.Stack

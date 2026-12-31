module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.Sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle.conormal_free_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.exceptional_divisor_smooth.conormal_projective_bundle.conormal_over_eval

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u v

/-- Local generator frames of fixed finite rank give an affine neighborhood with a basis of
sections of that rank. -/
@[blueprint "conormal_local_section_basis"]
theorem conormal_local_section_basis
    {Z : Scheme.{u}} (F : Z.Modules)
    (q : SheafOfModules.LocalGeneratorsData.{v} F)
    (hq : q.IsLocallyFreeData) (r : ℕ)
    (hrank : ∀ j, Nonempty ((q.generators j).I ≃ Fin r)) :
    ∀ z : Z, ∃ U : Z.affineOpens,
      z ∈ (U : Z.Opens) ∧
      Nonempty
        (Γ(F, (U : Z.Opens)) ≃ₗ[Γ(Z, U)] (Fin r → Γ(Z, U))) := by
  intro z
  -- Step 1: find `j` with `z ∈ q.X j`
  obtain ⟨V, _, hV, hzV⟩ := q.coversTop (⊤ : Z.Opens) z (by trivial)
  obtain ⟨j, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hV
  have hzj : z ∈ q.X j := (leOfHom g) hzV
  -- Step 2: an affine open `U` with `z ∈ U ⊆ q.X j`
  obtain ⟨U, hU, hzU, hUj⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens hzj)
  obtain ⟨eI⟩ := hrank j
  refine ⟨⟨U, hU⟩, hzU, ⟨?_⟩⟩
  -- the object `W = (U ⟶ q.X j)` of the over-site of `q.X j`, and evaluation at `W`
  have hiso : IsIso ((q.generators j).π) := hq.isIso j
  haveI : Finite ((q.generators j).I) := Finite.of_injective eI eI.injective
  -- the two identifications of the evaluated sheaves with section modules
  have eB := Classical.choice (conormal_over_eval F (q.X j) (Over.mk (homOfLE hUj)))
  have eA := Classical.choice
    (conormal_free_eval (q.X j) ((q.generators j).I) (Over.mk (homOfLE hUj)))
  -- the generator isomorphism, evaluated at `W`
  have eIso : (SheafOfModules.evaluation (Z.ringCatSheaf.over (q.X j))
      (Opposite.op (Over.mk (homOfLE hUj)))).obj (F.over (q.X j)) ≅
      (SheafOfModules.evaluation (Z.ringCatSheaf.over (q.X j))
        (Opposite.op (Over.mk (homOfLE hUj)))).obj
        (SheafOfModules.free ((q.generators j).I)) :=
    (SheafOfModules.evaluation _ (Opposite.op (Over.mk (homOfLE hUj)))).mapIso
      (asIso ((q.generators j).π)).symm
  have hchain : Γ(F, ((⟨U, hU⟩ : Z.affineOpens) : Z.Opens)) ≃ₗ[Γ(Z, ((⟨U, hU⟩ : Z.affineOpens) : Z.Opens))]
      ((q.generators j).I → Γ(Z, ((⟨U, hU⟩ : Z.affineOpens) : Z.Opens))) :=
    (eB.symm ≪≫ eIso ≪≫ eA).toLinearEquiv
  exact hchain.trans
    (LinearEquiv.piCongrLeft _ (fun _ => Γ(Z, ((⟨U, hU⟩ : Z.affineOpens) : Z.Opens))) eI)

end HodgeAtoms

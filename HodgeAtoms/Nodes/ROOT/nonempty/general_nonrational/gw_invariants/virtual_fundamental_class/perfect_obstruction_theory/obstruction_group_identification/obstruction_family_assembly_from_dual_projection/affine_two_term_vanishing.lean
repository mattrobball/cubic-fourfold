module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.affine_scheme_stack_acyclic
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGEOfIsLESingle

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open DerivedCategory (homologyFunctor singleFunctor)
open DerivedCategory.TStructure (t)

universe u

local notation "ModT[" T "]" => DifferentialStackModules (schemeStack T)

/-- On an affine scheme stack, two adjacent strictly negative degrees of
quasi-coherent cohomology contribute no maps from the derived tensor unit. -/
theorem affine_schemeStack_derivedHom_twoTerm_eq_zero (T : Scheme.{u}) [IsAffine T]
    (K : DerivedCategory (ModT[T])) (q : ℤ) (hq : q + 1 < 0)
    [t.IsGE K q] [t.IsLE K (q + 1)]
    (hQC : ∀ n : ℤ, q ≤ n → n ≤ q + 1 → SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
      ((homologyFunctor (ModT[T]) n).obj K)) :
    letI := derived_monoidal_structure (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    ∀ z : 𝟙_ (DerivedCategory (ModT[T])) ⟶ K, z = 0 := by
  letI := derived_monoidal_structure (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  have vanish (n : ℤ) (hn : q ≤ n) (hn' : n ≤ q + 1) (L : DerivedCategory (ModT[T]))
      (e : L ≅ (singleFunctor (ModT[T]) n).obj ((homologyFunctor (ModT[T]) n).obj K))
      (f : 𝟙_ (DerivedCategory (ModT[T])) ⟶ L) : f = 0 := by
    have hv := affine_schemeStack_derivedHom_single_eq_zero T
      ((homologyFunctor (ModT[T]) n).obj K) (hQC n hn hn') (-n) (by omega)
    rw [neg_neg] at hv
    apply (cancel_mono e.hom).mp
    rw [zero_comp]
    exact hv (f ≫ e.hom)
  haveI : IsIso ((t.truncGEπ q).app ((t.truncLT (q + 1)).obj K)) :=
    (t.isGE_iff_isIso_truncGEπ_app q _).mp inferInstance
  let e₀ : (t.truncLT (q + 1)).obj K ≅
      (singleFunctor (ModT[T]) q).obj ((homologyFunctor (ModT[T]) q).obj K) :=
    asIso ((t.truncGEπ q).app ((t.truncLT (q + 1)).obj K)) ≪≫
      (Stacks.DerivedCategory.truncGELTIsoHomologyFunctorCompSingleFunctor q).app K
  let e₁ := Stacks.DerivedCategory.truncGEIsoSingleHomologyOfIsLE K (q + 1)
  intro z
  obtain ⟨g, hg⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
    (t.triangleLTGE_distinguished (q + 1) K) z
    (vanish (q + 1) (by omega) le_rfl _ e₁ _)
  have hg0 := vanish q le_rfl (by omega) _ e₀ g
  exact hg.trans (by rw [hg0, zero_comp])

end HodgeAtoms.Stack

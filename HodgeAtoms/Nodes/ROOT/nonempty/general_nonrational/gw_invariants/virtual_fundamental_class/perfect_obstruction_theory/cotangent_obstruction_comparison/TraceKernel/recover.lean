module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.etale_single_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Der[" X "]" => DerivedCategory (Mod[X])
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0


/-- Recover the differential through an arbitrary invertible cotangent comparison. -/
theorem traceKernel_recover
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (A V H : Der[U]) :
    let Pπ := inducedEtaleRingedToposMorphism π hM hU
    let R := unboundedTotalDirectImage Pπ
    let L := dmStackDerivedPullback π hM hU
    ∀ (tr : R.obj H ⟶ 𝟙_ Der[M]) (k : A ⟶ L.obj (R.obj (A ⊗ H))),
      (∀ (K : Der[M]) (s : A ⟶ L.obj K)
        (_hV : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 V K))
        (hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 H K)),
        k ≫ L.map (@universalCotangentMorphismComposite U M π hU hM A H (L.obj K) K s
          (𝟙 _) (by infer_instance) tr hp) = s) →
      ∀ (N : Der[U]) (K : Der[M]) (d : A ⟶ N) (c : L.obj K ⟶ N)
        [hc : IsIso c]
        (_hV : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 V K))
        (hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U]) Pπ).1 H K)),
        k ≫ L.map (@universalCotangentMorphismComposite U M π hU hM A H N K d c hc tr hp) =
          d ≫ inv c := by
  intro Pπ R L tr k hid N K d c hc hV hp
  have hi := hid K (d ≫ inv c) hV hp
  rw [universalCotangentMorphismComposite_def, IsIso.inv_id, Category.comp_id] at hi
  rw [universalCotangentMorphismComposite_def]
  exact hi

end HodgeAtoms.Stack

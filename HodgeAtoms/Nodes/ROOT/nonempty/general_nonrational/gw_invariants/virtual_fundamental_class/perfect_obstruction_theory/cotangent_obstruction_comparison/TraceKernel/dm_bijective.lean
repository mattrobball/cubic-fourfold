module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.base_change_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.dm_square_monoidal

public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- On the actual two-fibre product, pulling back a dual counit kernel and applying
it to a test morphism gives a bijection under base change and projection. -/
theorem dmTraceKernel_bijective
    {X M T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X M) (g : StackInGroupoids.Hom T M)
    (hX : IsDeligneMumford X) (hM : IsDeligneMumford M) (hT : IsDeligneMumford T)
    (hY : IsDeligneMumford (twoFibreProductStack f g))
    (E : Der[M]) (A V B : Der[X]) [ExactPairing B V] (K : Der[T]) :
    let Y := twoFibreProductStack f g
    let p : StackInGroupoids.Hom Y X := TauCeti.Stack.twoFiberProduct.fst f g
    let q : StackInGroupoids.Hom Y T := TauCeti.Stack.twoFiberProduct.snd f g
    let F := dmStackDerivedPullback f hM hX
    let G := dmStackDerivedPullback g hM hT
    let P := dmStackDerivedPullback p hX hY
    let Q := dmStackDerivedPullback q hT hY
    let a := (derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism f hM hX)).derivedAdj
    let W := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hM hX)).obj V
    let e := (dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hM hT hY g q).symm ≪≫
      (dmEtaleDerivedTwoMorphism hM hY (twoFibreProductComm f g)).symm ≪≫
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose hM hX hY f p
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI := derivedSheafMonoidalClosedData (Ret[X])
    letI := derivedSheafMonoidalClosedData (Ret[T])
    letI : F.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hM hX)
    letI : G.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hT)
    ∀ (b : A ⟶ (ihom V).obj (𝟙_ Der[X])) [IsIso b]
      (l : E ⟶ (ihom W).obj (𝟙_ Der[M])) [IsIso l] (k : A ⟶ F.obj E)
      (_hk : k ≫ F.map l ≫ monoidalInternalDualComparison F W =
        b ≫ (pre (a.counit.app V)).app (𝟙_ Der[X]))
      (Z : Der[T]) [ExactPairing Z (G.obj W)]
      [IsIso (monoidalInternalDualComparison G W)]
      [IsIso ((dmDerivedBaseChangeComparison f g hX hM hT hY).app V)]
      [IsIso ((canonicalProjectionMorphism (Ret[T]) (Ret[Y])
        (inducedEtaleRingedToposMorphism q hT hY)).1 (P.obj V) K)],
      Function.Bijective (fun x : G.obj E ⟶ K => (P.map k ≫ e.inv.app E) ≫ Q.map x) := by
  intro Y p q F G P Q a W e b hb l hl k hk Z hZ hχ hbc hp
  let cm := derivedSheafMonoidalClosedData (Ret[M])
  let cx := derivedSheafMonoidalClosedData (Ret[X])
  let ct := derivedSheafMonoidalClosedData (Ret[T])
  let bf : F.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hM hX)
  let bg : G.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hT)
  let cy := derivedSheafMonoidalClosedData (Ret[Y])
  let bp : P.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism p hX hY)
  let bq : Q.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism q hT hY)
  let c := (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism q hT hY)).derivedAdj
  have he : NatTrans.IsMonoidal e.hom :=
    dmPullbackSquare_isMonoidal f g p q (twoFibreProductComm f g) hX hM hY hT
  rw [dmDerivedBaseChangeComparison_eq, dmDerivedBaseChangeComparisonOfCell_eq] at hbc
  have hm : IsIso ((mateEquiv a c e.hom).app V) := hbc
  rw [(canonicalProjectionMorphism (Ret[T]) (Ret[Y])
    (inducedEtaleRingedToposMorphism q hT hY)).2.1] at hp
  simp only [tensorHom_id] at hp
  exact @traceKernel_baseChange_bijective (Der[M]) (Der[X]) (Der[T]) (Der[Y])
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ F G P Q _ _ _ _ _ _ a c e he E V A B
    inferInstance b hb l hl k hk Z hZ hχ hm K hp

end HodgeAtoms.Stack

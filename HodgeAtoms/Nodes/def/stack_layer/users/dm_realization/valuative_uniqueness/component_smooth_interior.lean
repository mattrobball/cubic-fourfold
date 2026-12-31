module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import Mathlib.AlgebraicGeometry.Geometrically.Basic
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

universe u

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits in
/-- On a prestable curve over an algebraically closed field `K`, Noetherian with
`H¹(X, 𝒪_X) = 0`, the interior of every irreducible component lies in the smooth locus. -/
theorem interior_subset_smoothLocus_of_mem_irreducibleComponents
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [PrestableFamily f] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    interior E ⊆ f.smoothLocus := by
  have hredX : AlgebraicGeometry.IsReduced X := by
    have hgeom : AlgebraicGeometry.GeometricallyReduced f :=
      TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
        (inferInstance : PrestableFamily f).atWorstNodalOfRelativeDimensionOne
    have hred : AlgebraicGeometry.IsReduced (pullback f (𝟙 (Spec (.of K)))) :=
      AlgebraicGeometry.pullback_of_geometrically hgeom.geometrically_isReduced K (𝟙 _)
    exact AlgebraicGeometry.isReduced_of_isOpenImmersion
      (inv (pullback.fst f (𝟙 (Spec (.of K)))))
  let i := X.irreducibleComponentι E hE
  let U : X.Opens := ⟨interior E, isOpen_interior⟩
  have hsurj : AlgebraicGeometry.Surjective (pullback.snd i U.ι) := by
    refine ⟨?_⟩
    rw [← Set.range_eq_univ, Scheme.Pullback.range_snd, Stacks.AlgebraicGeometry.range_irreducibleComponentι]
    ext y
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    have hy : U.ι y ∈ (U : Set X) := by
      rw [← Scheme.Opens.range_ι U]
      exact Set.mem_range_self y
    exact interior_subset (show U.ι y ∈ interior E from hy)
  have : IsIso (pullback.snd i U.ι) :=
    AlgebraicGeometry.isIso_of_isClosedImmersion_of_surjective _
  have hsm : Smooth (i ≫ f) := smooth_irreducibleComponent_of_prestable_genusZero K f hX hE
  have hU : Smooth (U.ι ≫ f) := by
    have h : U.ι = inv (pullback.snd i U.ι) ≫ pullback.fst i U.ι ≫ i := by
      rw [pullback.condition, IsIso.inv_hom_id_assoc]
    rw [h, Category.assoc, Category.assoc]
    infer_instance
  have hle := (Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus f U).mp hU
  intro x hx
  exact hle hx

end HodgeAtoms.Stack

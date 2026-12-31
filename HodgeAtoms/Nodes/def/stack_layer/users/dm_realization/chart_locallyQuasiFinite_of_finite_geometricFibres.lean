module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.chart_residueField_isAlgebraic_of_finite_geometricFibres
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
import StacksFrontier.AlgebraicGeometry.Spaces.DimensionZeroOverField
import StacksFrontier.AlgebraicGeometry.Spaces.DimensionZeroOverFieldSpecialization

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- If `F` is a presheaf on schemes over `Spec k₀` (`k₀` a field) with an étale presentation
`π`, the composite `f` of the chart with `F`'s structure map is locally of finite type, and
the fibre of `F` over every algebraically closed field point of `Spec k₀` is finite, then `f`
is locally quasi-finite. -/
@[blueprint "def.stack_layer.users.dm_realization.chart_locallyQuasiFinite_of_finite_geometricFibres"]
theorem etalePresentation_locallyQuasiFinite_of_finite_geometricFibres
    {k₀ : Type} [Field k₀] {F : TauCeti.AlgebraicGeometry.SchemePresheaf.{0}}
    (q : F ⟶ yoneda.obj (Spec (CommRingCat.of k₀)))
    (π : HodgeAtoms.Stack.EtalePresentation F)
    (f : π.U ⟶ Spec (CommRingCat.of k₀)) (hf : π.a ≫ q = yoneda.map f)
    [LocallyOfFiniteType f]
    (hfin : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      (t : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of k₀)),
      Finite { y : F.obj (op (Spec (CommRingCat.of Ω))) //
        q.app _ y = (yoneda.map t).app _ (𝟙 _) }) :
    LocallyQuasiFinite f := by
  have halg : ∀ x : π.U,
      letI : Algebra ↥((Spec (CommRingCat.of k₀)).residueField (f x)) ↥(π.U.residueField x) :=
        (f.residueFieldMap x).hom.toAlgebra
      Algebra.IsAlgebraic ↥((Spec (CommRingCat.of k₀)).residueField (f x))
        ↥(π.U.residueField x) :=
    fun x => HodgeAtoms.etalePresentation_residueField_isAlgebraic_of_finite_geometricFibres
      q π f hf hfin x
  have hclosed : ∀ x : π.U, IsClosed ({x} : Set π.U) := by
    intro x
    refine Stacks.AlgebraicGeometry.isClosed_of_isAlgebraic_residueField f x (halg x) ?_
    have huniv : ({f x} : Set (Spec (CommRingCat.of k₀))) = Set.univ :=
      Set.eq_univ_of_forall fun y => Subsingleton.elim y (f x)
    rw [huniv]
    exact isClosed_univ
  rw [Stacks.AlgebraicGeometry.locallyQuasiFinite_iff_discreteTopology_of_subsingleton]
  have hdim : topologicalKrullDim π.U ≤ 0 :=
    Stacks.topologicalKrullDim_le_zero_of_specializes_imp_eq (fun a b hab => by
      have hbmem : b ∈ closure ({a} : Set π.U) := hab.mem_closure
      rw [(hclosed a).closure_eq] at hbmem
      exact (Set.mem_singleton_iff.mp hbmem).symm)
  haveI : IsLocallyNoetherian π.U := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyArtinian π.U :=
    AlgebraicGeometry.IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  infer_instance

end HodgeAtoms

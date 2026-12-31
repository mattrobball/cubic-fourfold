module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_h1_zero
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_structure_h1_finite
import TauCeti.AlgebraicGeometry.Curves.Genus.Normalization
import TauCeti.AlgebraicGeometry.Cohomology.Genus
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Components of a genus-zero prestable curve over an algebraically closed field are smooth

Let `p : X ⟶ Spec K` be a prestable family over an algebraically closed field `K` whose total
space has vanishing `H¹(𝒪_X)`. Every reduced irreducible component `C` of `X`, with its
inclusion into `X`, is smooth over `Spec K`: vanishing of `H¹` passes to `C`, so `C` has genus
zero; `C` is a proper integral curve over `K` (of dimension one by pure relative dimension of a
prestable family); a genus-zero curve over an algebraically closed field is regular; and a
regular scheme locally of finite type over a perfect field is smooth.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Let `K` be an algebraically closed field and `p : X ⟶ Spec K` a prestable family whose total
space is Noetherian with `H¹(X, 𝒪_X) = 0`. Then every reduced irreducible component of `X` is
smooth over `Spec K` through its inclusion into `X` followed by `p`. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.component_smooth"]
theorem smooth_irreducibleComponent_of_prestable_genusZero
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] [AlgebraicGeometry.IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    Smooth (X.irreducibleComponentι E hE ≫ p) := by
  let C := X.irreducibleComponent E hE
  let : C.Over (Spec (.of K)) := ⟨X.irreducibleComponentι E hE ≫ p⟩
  have : IsProper (C ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (X.irreducibleComponentι E hE ≫ p))
  have : LocallyOfFiniteType (C ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (X.irreducibleComponentι E hE ≫ p))
  have : PerfectField K := inferInstance
  have : PureRelativeDimension 1 p := inferInstance
  have hC : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) :=
    HodgeAtoms.subsingleton_cohomology_one_irreducibleComponent_of_subsingleton K p hX hE
  have : FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
    HodgeAtoms.finiteDimensional_cohomology_one_structureSheaf_of_isProper K C
  have hgenus : C.genus K = 0 := by
    rw [Scheme.genus_def, InvertibleSheaf.trivial_obj,
      Scheme.Modules.finrank_cohomology_congr K (TauCeti.SheafOfModules.freePUnitIsoUnit _) 1]
    let := Scheme.Modules.cohomologyBaseModule K C (SheafOfModules.unit C.ringCatSheaf) 1
    have := hC
    exact Module.finrank_zero_of_subsingleton
  have hgeom : AlgebraicGeometry.GeometricallyReduced p :=
    TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.geometricallyReduced
      (inferInstance : TauCeti.AlgebraicGeometry.PrestableFamily p).atWorstNodalOfRelativeDimensionOne
  have : AlgebraicGeometry.IsReduced (pullback p (𝟙 (Spec (.of K)))) :=
    AlgebraicGeometry.pullback_of_geometrically hgeom.geometrically_isReduced K (𝟙 _)
  have : AlgebraicGeometry.IsReduced X :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion (inv (pullback.fst p (𝟙 (Spec (.of K)))))
  have hred : AlgebraicGeometry.IsReduced (X.irreducibleComponentIdeal E hE).subscheme := by
    rw [Scheme.irreducibleComponentIdeal_def]
    exact AlgebraicGeometry.Scheme.Hom.isReduced_image _
  have : IrreducibleSpace (X.irreducibleComponentIdeal E hE).subscheme :=
    inferInstanceAs (IrreducibleSpace (X.irreducibleComponent E hE))
  have : AlgebraicGeometry.IsIntegral (X.irreducibleComponentIdeal E hE).subscheme := by
    have := hred
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  have : AlgebraicGeometry.IsIntegral C :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (X.irreducibleComponentIdeal E hE).subscheme)
  have hpure : TauCeti.IsPureDimensional 1 X :=
    ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field (K := K) (d := 1) p).mp
      inferInstance).2
  have hdimE : topologicalKrullDim E = 1 := by
    have h := TauCeti.isPureDimensional_iff.mp hpure E hE
    exact_mod_cast h
  have hdimC : topologicalKrullDim C = 1 := by
    let I := X.irreducibleComponentIdeal E hE
    have hsupp : (I.support : Set X) = E := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ I.support := hx
        rw [← Scheme.IdealSheafData.mem_supportSet_iff_mem_support] at hx'
        exact hx'
      · intro hx
        have hx' : x ∈ I.supportSet := hx
        rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support] at hx'
        exact hx'
    have hhomeo : I.subscheme ≃ₜ (I.support : Set X) :=
      (Homeomorph.Set.univ I.subscheme).symm.trans
        ((I.subschemeι.isClosedEmbedding.isEmbedding.homeomorphImage _).trans
          (Homeomorph.setCongr (by rw [Set.image_univ, I.range_subschemeι])))
    have h1 := hhomeo.isHomeomorph.topologicalKrullDim_eq
    rw [hsupp] at h1
    exact h1.trans hdimE
  have : Scheme.IsCurveOver (X := C) K :=
    Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstance, hdimC⟩
  have hreg : TauCeti.AlgebraicGeometry.IsRegular C :=
    Scheme.isRegular_of_genus_eq_zero (X := C) hgenus
  have : ∀ x : C, IsRegularLocalRing (C.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.IsRegular.isRegularLocalRing_stalk x
  have hsm : Smooth (C ↘ Spec (.of K)) := Scheme.Hom.smooth_of_isRegularLocalRing_stalk _
  exact hsm

end HodgeAtoms.Stack

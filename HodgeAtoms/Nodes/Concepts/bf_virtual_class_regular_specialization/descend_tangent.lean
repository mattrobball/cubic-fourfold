module

public import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SpecializationTrdeg
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.remove_tangent

public section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct AlgebraicGeometry
namespace HodgeAtoms

/-- For a geometrically integral scheme over a field, the residue field
at a generic point remains a domain after tensoring with a field extension. -/
theorem regularSpecialization_fibreTensorDomain {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) [GeometricallyIntegral p] [IsIntegral X]
    (x : X) (hx : x ∈ genericPoints X) (L : Type) [Field L] [Algebra K L] :
    letI : Algebra K (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ X.Γevaluation x).hom.toAlgebra
    IsDomain ((X.residueField x) ⊗[K] L) := by
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
  subst x
  let : X.Over (Spec (.of K)) := ⟨p⟩
  let : Algebra K (X.residueField (genericPoint X)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop ≫ X.Γevaluation (genericPoint X)).hom.toAlgebra
  have := Stacks.AlgebraicGeometry.isIso_residue_genericPoint X
  let g : X.functionField →ₐ[K] X.residueField (genericPoint X) :=
    { (X.residue (genericPoint X)).hom with
      commutes' := by
        intro c
        rw [Scheme.algebraMap_functionField_eq_baseRingToFunctionField,
          Scheme.baseRingToFunctionField_apply, Scheme.Modules.baseRingToGlobalSections_apply]
        rfl }
  let e := AlgEquiv.ofBijective g (ConcreteCategory.bijective_of_isIso (X.residue (genericPoint X)))
  let j := Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : L ≃ₐ[K] L)
  have : GeometricallyIntegral (X ↘ Spec (.of K)) := inferInstanceAs (GeometricallyIntegral p)
  exact Function.Injective.isDomain j j.injective

/-- A unit in a field extension with integral tensor square descends if its
values agree on every pair of field points over the smaller field. -/
theorem regularSpecialization_fieldUnitEqualizer {K L : Type} [Field K] [Field L]
    [Algebra K L] [IsDomain (L ⊗[K] L)] (s : Lˣ)
    (h : ∀ (F : Type) [Field F] (a b : Spec (.of F) ⟶ Spec (.of L)),
      a ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) →
      a.appTop ((Scheme.ΓSpecIso _).inv s.val) = b.appTop ((Scheme.ΓSpecIso _).inv s.val)) :
    ∃ v : Kˣ, Units.map (algebraMap K L).toMonoidHom v = s := by
  let R := L ⊗[K] L
  let F := FractionRing R
  let j := algebraMap R F
  let l : L →ₐ[K] R := Algebra.TensorProduct.includeLeft
  let r : L →ₐ[K] R := Algebra.TensorProduct.includeRight
  let a := CommRingCat.ofHom (j.comp l.toRingHom)
  let b := CommRingCat.ofHom (j.comp r.toRingHom)
  have he : CommRingCat.ofHom (algebraMap K L) ≫ a = CommRingCat.ofHom (algebraMap K L) ≫ b := by
    ext x
    exact congrArg j ((l.commutes x).trans (r.commutes x).symm)
  have hv := h F (Spec.map a) (Spec.map b) (by rw [← Spec.map_comp, ← Spec.map_comp, he])
  refine (regularSpecialization_removeTangentUnit j (IsFractionRing.injective R F) s ?_).exists
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of F)).inv).1
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality a) s.val).trans
    (hv.trans (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality b) s.val).symm)

/-- A unit at a generic point of a smooth geometrically integral fibre
descends to the residue field of the base point if all pairs of field lifts
over the base give the same value. -/
theorem regularSpecialization_descendTangent {X Y : Scheme.{0}} (p : X ⟶ Y)
    [Smooth p] [GeometricallyIntegral p] (z : X)
    (hz : p.asFiber z ∈ genericPoints (p.fiber (p z))) (s : (X.residueField z)ˣ)
    (h : ∀ (F : Type) [Field F] (a b : Spec (.of F) ⟶ Spec (X.residueField z)),
      a ≫ Spec.map (p.residueFieldMap z) = b ≫ Spec.map (p.residueFieldMap z) →
      a.appTop ((Scheme.ΓSpecIso _).inv s.val) = b.appTop ((Scheme.ΓSpecIso _).inv s.val)) :
    ∃ v : (Y.residueField (p z))ˣ, Units.map (p.residueFieldMap z).hom.toMonoidHom v = s := by
  let K : Type := Y.residueField (p z)
  let L : Type := X.residueField z
  let : Algebra K L := (p.residueFieldMap z).hom.toAlgebra
  let : Algebra K ((p.fiber (p z)).residueField (p.asFiber z)) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (p.fiberToSpecResidueField (p z)).appTop ≫
      (p.fiber (p z)).Γevaluation (p.asFiber z)).hom.toAlgebra
  obtain ⟨e⟩ := Stacks.AlgebraicGeometry.nonempty_fiberResidueFieldAlgEquiv p z
  have := regularSpecialization_fibreTensorDomain (K := K) (p.fiberToSpecResidueField (p z))
    (p.asFiber z) hz L
  let j := Algebra.TensorProduct.congr e.symm (AlgEquiv.refl : L ≃ₐ[K] L)
  have : IsDomain (L ⊗[K] L) := Function.Injective.isDomain j j.injective
  exact regularSpecialization_fieldUnitEqualizer (K := K) (L := L) s h

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_spec_charts
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Data.Fin.Tuple.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open scoped SymmetricAlgebra

namespace HodgeAtoms.Stack

universe u

/-- Transport the two standard affine charts to prescribed coordinate rings. -/
theorem expansionSheaf_twoCharts {R : Type u} [CommRing R]
    (I J : (Spec (CommRingCat.of R)).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (L : Submodule R (Fin 2 → R))
    (c : ((Fin 2 → R) ⧸ L) ≃ₗ[R] expansionModule R
      ((I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
      ((J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom))
    {U V : Type u} [CommRing U] [CommRing V]
    (e : (SymmetricAlgebra R ((Fin 2 → R) ⧸ L) ⧸ Ideal.span
      {SymmetricAlgebra.ι R _ (L.mkQ (Pi.single 0 1)) - 1}) ≃+* U)
    (f : (SymmetricAlgebra R ((Fin 2 → R) ⧸ L) ⧸ Ideal.span
      {SymmetricAlgebra.ι R _ (L.mkQ (Pi.single 1 1)) - 1}) ≃+* V) :
    let X := Spec (CommRingCat.of R)
    let Y := projectiveBundle X (expansionSheaf X I J)
    let p := projectiveBundle.projection X (expansionSheaf X I J)
    ∃ (i : Spec (CommRingCat.of U) ⟶ Y) (j : Spec (CommRingCat.of V) ⟶ Y),
      IsOpenImmersion i ∧ IsOpenImmersion j ∧
      i ≫ p = Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap R _))) ∧
      j ≫ p = Spec.map (CommRingCat.ofHom (f.toRingHom.comp (algebraMap R _))) ∧
      ∀ x, x ∈ Set.range i ∨ x ∈ Set.range j := by
  intro X Y p
  obtain ⟨k, hk, hp, hc⟩ := expansionSheaf_specCharts I J c
  have h := congrArg (Submodule.map L.mkQ) (Pi.basisFun R (Fin 2)).span_eq
  rw [Fin.range_fin_two, Pi.basisFun_apply, Pi.basisFun_apply, Submodule.map_span,
    Set.image_pair, Submodule.map_top, Submodule.range_mkQ] at h
  let a := L.mkQ (Pi.single 0 1)
  let b := L.mkQ (Pi.single 1 1)
  let E := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let F := Scheme.Spec.mapIso f.toCommRingCatIso.op
  refine ⟨E.hom ≫ k a, F.hom ≫ k b, ?_, ?_, ?_, ?_, ?_⟩
  · have := hk a
    infer_instance
  · have := hk b
    infer_instance
  · rw [Category.assoc, hp]
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R _)) e.toCommRingCatIso.hom).symm
  · rw [Category.assoc, hp]
    exact (Spec.map_comp (CommRingCat.ofHom (algebraMap R _)) f.toCommRingCatIso.hom).symm
  · intro x
    rcases hc a b h x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · left
      refine ⟨E.inv y, ?_⟩
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
    · right
      refine ⟨F.inv y, ?_⟩
      rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack

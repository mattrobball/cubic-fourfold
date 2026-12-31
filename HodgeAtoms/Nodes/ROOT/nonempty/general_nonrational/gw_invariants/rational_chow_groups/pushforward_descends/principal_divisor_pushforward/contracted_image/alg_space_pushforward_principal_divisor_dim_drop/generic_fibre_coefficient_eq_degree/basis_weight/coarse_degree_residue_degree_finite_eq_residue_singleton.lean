module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Morphisms.ResidueFieldFactorization
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A nonempty reduced closed subscheme of `F` supported at a single closed point `x`
of a locally finite-type scheme `pF : F ⟶ Spec κ` over a field `κ` is finite over `Spec κ`,
and its rank at the closed point of `Spec κ` equals the residue degree of `pF` at `x`. -/
@[blueprint "finite_eq_residue_singleton"]
theorem finiteEqResidue_isFinite_and_finrank_eq_residueDegree
    {κ : Type u} [Field κ] {F : Scheme.{u}}
    (pF : F ⟶ Spec (CommRingCat.of κ)) [LocallyOfFiniteType pF]
    {x : F} (hx : IsClosed ({x} : Set F))
    {T : Scheme.{u}} [IsReduced T]
    (ιT : T ⟶ F) [IsClosedImmersion ιT]
    (hrange : Set.range ιT = {x}) :
    IsFinite (ιT ≫ pF) ∧
      (ιT ≫ pF).finrank (IsLocalRing.closedPoint κ) = pF.residueDegree x := by
  have hf : ∀ t : T, ιT t = x := fun t => Set.mem_singleton_iff.mp (hrange ▸ Set.mem_range_self t)
  have hne : Nonempty T := by
    have hx_mem : x ∈ Set.range ιT := hrange ▸ Set.mem_singleton x
    exact ⟨hx_mem.choose⟩
  let j : T ⟶ Spec (F.residueField x) := ιT.toSpecResidueField hf
  have hj : j ≫ F.fromSpecResidueField x = ιT := ιT.toSpecResidueField_fromSpecResidueField hf
  have : IsClosedImmersion (F.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsClosedImmersion (j ≫ F.fromSpecResidueField x) := by
    rwa [hj]
  have : IsClosedImmersion j :=
    IsClosedImmersion.of_comp_isClosedImmersion j (F.fromSpecResidueField x)
  have : Surjective j := ⟨fun y => by
    let t := hne.some
    exact ⟨t, Subsingleton.elim (j t) y⟩⟩
  have : IsIso j := isIso_of_isClosedImmersion_of_surjective j
  have : IsFinite (F.fromSpecResidueField x ≫ pF) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  have hcomp_eq : ιT ≫ pF = j ≫ (F.fromSpecResidueField x ≫ pF) := by
    rw [← Category.assoc, hj]
  have hfin : IsFinite (ιT ≫ pF) := by
    rw [hcomp_eq]
    infer_instance
  refine ⟨hfin, ?_⟩
  have hspec : F.fromSpecResidueField x ≫ pF =
      Spec.map (pF.residueFieldMap x) ≫
        (Spec (CommRingCat.of κ)).fromSpecResidueField (pF x) :=
    (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField pF x).symm
  have : IsIso ((Spec (CommRingCat.of κ)).fromSpecResidueField (pF x)) :=
    Spec.isIso_fromSpecResidueField (pF x)
  let : Algebra ((Spec (CommRingCat.of κ)).residueField (pF x)) (F.residueField x) :=
    (pF.residueFieldMap x).hom.toAlgebra
  have : Flat (Spec.map (pF.residueFieldMap x)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Flat (F.fromSpecResidueField x ≫ pF) := by
    rw [hspec]
    infer_instance
  have hfin_spec : IsFinite (Spec.map (pF.residueFieldMap x)) := by
    have : IsFinite (Spec.map (pF.residueFieldMap x) ≫
        (Spec (CommRingCat.of κ)).fromSpecResidueField (pF x)) := by
      rwa [← hspec]
    exact IsFinite.of_comp _ ((Spec (CommRingCat.of κ)).fromSpecResidueField (pF x))
  have : Module.Finite ((Spec (CommRingCat.of κ)).residueField (pF x)) (F.residueField x) :=
    (IsFinite.SpecMap_iff _).mp hfin_spec
  rw [hcomp_eq, Scheme.Hom.finrank_comp_left_of_isIso]
  rw [hspec]
  let y₀ : ↥(Spec ((Spec (CommRingCat.of κ)).residueField (pF x))) :=
    IsLocalRing.closedPoint ↥((Spec (CommRingCat.of κ)).residueField (pF x))
  have hpt : ((Spec (CommRingCat.of κ)).fromSpecResidueField (pF x)) y₀ =
      IsLocalRing.closedPoint κ := Subsingleton.elim _ _
  rw [← hpt]
  refine (Scheme.Hom.finrank_comp_right_of_isIso (Spec.map (pF.residueFieldMap x))
    ((Spec (CommRingCat.of κ)).fromSpecResidueField (pF x)) y₀).trans ?_
  have hmap : pF.residueFieldMap x = CommRingCat.ofHom
      (algebraMap ((Spec (CommRingCat.of κ)).residueField (pF x)) (F.residueField x)) := rfl
  rw [hmap, Scheme.Hom.finrank_SpecMap_algebraMap]
  simp [Scheme.Hom.residueDegree, Module.rankAtStalk_eq_finrank_of_free]

end HodgeAtoms.Stack

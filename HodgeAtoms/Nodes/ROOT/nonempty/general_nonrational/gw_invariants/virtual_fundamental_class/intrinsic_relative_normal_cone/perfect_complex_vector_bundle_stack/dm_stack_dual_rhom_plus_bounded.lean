module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_tensor_kflat_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions.exists.child1.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.bounded_above_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.api
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import StacksFrontier.Homology.TensorComplex.Monoidal

public section

namespace HodgeAtoms

open CategoryTheory MonoidalCategory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w

/-- On a small site with a sheaf of commutative rings `R`, the derived internal Hom into the
structure sheaf sends objects in `D^{≤n}` to objects in `D^{≥-n}`. -/
@[blueprint "dm_stack_dual_rhom_plus_bounded"]
theorem dmStackDualRHomBounded
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :
    letI := derived_monoidal_structure R
    letI := (derivedSheafMonoidalClosed R).some
    ∀ (n : ℤ) (E : DerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))), E.IsLE n →
      (((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj (Opposite.op E)).IsGE (-n) := by
  let := derived_monoidal_structure R
  let := (derivedSheafMonoidalClosed R).some
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let Q := DerivedCategory.Q (C := A)
  let t := DerivedCategory.TStructure.t (C := A)
  change ∀ (n : ℤ) (E : DerivedCategory.{w} A), E.IsLE n →
    ((ihom E).obj (𝟙_ _)).IsGE (-n)
  intro n E hE
  obtain ⟨unitIso⟩ := derivedMonoidalUnit_nonempty_iso R
  have : (Q.obj (HomologicalComplex.tensorUnit A (.up ℤ))).IsGE 0 := by
    apply (DerivedCategory.isGE_Q_obj_iff _ _).2
    change CochainComplex.IsGE ((HomologicalComplex.single A (.up ℤ) 0).obj (𝟙_ A)) 0
    infer_instance
  have hunit := t.isGE_of_iso unitIso.symm 0
  apply (t.isGE_iff_orthogonal (-n - 1) (-n) (by omega) _).2
  intro Y f hY
  let K := Q.objPreimage E
  let L := Q.objPreimage Y
  let eK := Q.objObjPreimageIso E
  let eL := Q.objObjPreimageIso Y
  have : K.IsLE n := (DerivedCategory.isLE_Q_obj_iff K n).1
    (t.isLE_of_iso eK.symm n)
  have : L.IsLE (-n - 1) := (DerivedCategory.isLE_Q_obj_iff L _).1
    (t.isLE_of_iso eL.symm _)
  obtain ⟨P, p, hBound, hFlat, -, hp⟩ :=
    boundedAboveFlatResolution R (K.truncLE n) n
      (fun i hi => (K.truncLE n).isZero_of_isStrictlyLE n i hi)
  have : P.IsKFlat := FlatKResolution.bounded_above_flat R P n hBound hFlat
  have : P.IsStrictlyLE n := (CochainComplex.isStrictlyLE_iff _ _).2 hBound
  have := hp
  let m := (derivedTensorKFlatModel R P hFlat).some
  let eP : Q.obj P ≅ E :=
    asIso (Q.map p) ≪≫ asIso (Q.map (K.ιTruncLE n)) ≪≫ eK
  let eL' := asIso (Q.map (L.ιTruncLE (-n - 1))) ≪≫ eL
  have hTensor : (E ⊗ Y).IsLE (-1) := by
    let e : E ⊗ Y ≅ Q.obj (HomologicalComplex.tensorObj P (L.truncLE (-n - 1))) :=
      ((curriedTensor _).mapIso eP.symm).app Y ≪≫
      (tensorLeft (Q.obj P)).mapIso eL'.symm ≪≫
      m.app _ ≪≫ P.kFlatTensorModelIso.app _
    have : (Q.obj (HomologicalComplex.tensorObj P (L.truncLE (-n - 1)))).IsLE (-1) := by
      apply (DerivedCategory.isLE_Q_obj_iff _ _).2
      have := Stacks.TotalTensorComplex.tensor_isStrictlyLE P (L.truncLE (-n - 1)) n (-n - 1)
      have heq : n + (-n - 1) = -1 := by omega
      rw [← heq]
      infer_instance
    exact t.isLE_of_iso e.symm (-1)
  let adj := (ihom.adjunction E).homEquiv Y (𝟙_ (DerivedCategory.{w} A))
  have vanish (g : E ⊗ Y ⟶ 𝟙_ (DerivedCategory.{w} A)) : g = 0 :=
    t.zero_of_isLE_of_isGE g (-1) 0 (by decide) hTensor hunit
  exact adj.symm.injective ((vanish (adj.symm f)).trans (vanish (adj.symm 0)).symm)

end HodgeAtoms

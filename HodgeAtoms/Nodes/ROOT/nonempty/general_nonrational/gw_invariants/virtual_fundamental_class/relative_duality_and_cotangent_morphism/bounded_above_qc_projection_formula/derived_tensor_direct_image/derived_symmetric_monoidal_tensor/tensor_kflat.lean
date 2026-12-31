module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- The tensor product of two K-flat complexes is K-flat for the native total tensor. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.tensor_kflat"]
theorem tensor_kflat
    (K G : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hK : CochainComplex.IsKFlat K) (hG : CochainComplex.IsKFlat G) :
    CochainComplex.IsKFlat (HomologicalComplex.tensorObj K G) := by
  refine ⟨fun Q hQ => ?_⟩
  have hGQ : Acyclic (HomologicalComplex.tensorObj G Q) := hG.acyclic_tensor Q hQ
  have hKGQ : Acyclic (HomologicalComplex.tensorObj K (HomologicalComplex.tensorObj G Q)) :=
    hK.acyclic_tensor _ hGQ
  let e : HomologicalComplex.tensorObj (HomologicalComplex.tensorObj K G) Q ≅
      HomologicalComplex.tensorObj K (HomologicalComplex.tensorObj G Q) :=
    HomologicalComplex.associator K G Q
  exact fun i => (hKGQ i).of_iso e.symm

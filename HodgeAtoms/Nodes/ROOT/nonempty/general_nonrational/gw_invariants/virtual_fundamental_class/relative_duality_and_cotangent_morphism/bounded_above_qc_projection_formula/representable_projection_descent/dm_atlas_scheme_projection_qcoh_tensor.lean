module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.tensor_preserves_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.tensor_preserves_qcoh_ring_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_tensor_shift.derived_tensor_cochain_lift

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms.Stack

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] _root_.Child1

local notation "Oet" X => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- The derived tensor product on a Deligne--Mumford stack preserves quasi-coherent
cohomology. -/
@[blueprint "dm_atlas_scheme_projection_qcoh_tensor"]
theorem dmAtlasSchemeProjectionQcohTensor {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U V : DerivedCategory (SheafOfModules.{u + 1} (Oet Y)))
    (hU : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj U).IsQuasicoherent)
    (hV : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj V).IsQuasicoherent) :
    ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (U ⊗ V)).IsQuasicoherent := by
  let R : Sheaf (etaleTopology Y.toSchPseudofunctor) CommRingCat.{u + 1} :=
    ⟨structurePresheaf Y.toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_forget
        (J := etaleTopology Y.toSchPseudofunctor) (P' := structurePresheaf Y.toSchPseudofunctor)
        (s := forget CommRingCat)).2
        ((Presheaf.isSheaf_iff_isSheaf_forget
          (J := etaleTopology Y.toSchPseudofunctor)
          (P' := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
          (s := forget RingCat)).1 (structurePresheaf_isSheaf Y))⟩
  have e₀ : R ≅ structureSheafCommRing Y.toSchPseudofunctor := CategoryTheory.sheafificationIso R
  let e : ringCatSheaf R ≅ Oet Y :=
    (sheafCompose (etaleTopology Y.toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).mapIso e₀
  refine tensorPreservesQcohOfRingIso (R := R) e ?_ U V hU hV
  intro P Q hP hPf hQ hQf hPh hQh i
  let C := SheafOfModules.{u + 1} (ringCatSheaf R)
  let : HasDerivedCategory C := HasDerivedCategory.standard C
  have hq : ∀ (K : CochainComplex C ℤ) (j : ℤ),
      Nonempty ((DerivedCategory.homologyFunctor C j).obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)) ≅
          K.homology j) :=
    fun K j => ⟨(DerivedCategory.homologyFunctor C j).mapIso
        ((DerivedCategory.quotientCompQhIso C).app K) ≪≫
      (DerivedCategory.homologyFunctorFactors C j).app K⟩
  obtain ⟨eL⟩ := derivedTensorBifunctor_cochainLift R
  have eT := (eL.app ⟨P, hP, hPf⟩).app ⟨Q, hQ, hQf⟩
  have key := tensorPreservesQcoh Y hY
    (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj P))
    (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj Q))
    (fun j => by
      obtain ⟨h⟩ := hq P j
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso h.symm (hPh j))
    (fun j => by
      obtain ⟨h⟩ := hq Q j
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso h.symm (hQh j))
    i
  obtain ⟨h⟩ := hq (HomologicalComplex.tensorObj P Q) i
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
    ((DerivedCategory.homologyFunctor C i).mapIso eT ≪≫ h) key

end HodgeAtoms.Stack

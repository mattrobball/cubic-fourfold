module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.total_right_derived_unit_single_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_k_injective_replacement

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- If the derived direct image of `F[0]` has vanishing homology in every nonzero
degree, then `F` admits a degree-zero identification `π_*F[0] ≅ Rπ_*(F[0])`, and
these identifications can be chosen naturally in `F`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.degree_zero.stackDegreeZeroIsoFamily"]
theorem stackDegreeZeroIsoFamily {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) :
    ∃ iDeg0 : ∀ (F : ModEt[C.X]),
      (∀ q : ℤ, q ≠ 0 → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[M.X]) (ComplexShape.up ℤ) q).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj
            ((single₀[C.X]).obj F)))) →
      ((single₀[M.X]).obj
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj F) ≅
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj
          ((single₀[C.X]).obj F)),
    ∀ (F G : ModEt[C.X]) (φ : F ⟶ G)
      (hvF : ∀ q : ℤ, q ≠ 0 → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[M.X]) (ComplexShape.up ℤ) q).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj
            ((single₀[C.X]).obj F))))
      (hvG : ∀ q : ℤ, q ≠ 0 → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[M.X]) (ComplexShape.up ℤ) q).obj
          ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj
            ((single₀[C.X]).obj G)))),
      (single₀[M.X]).map
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).map φ) ≫
        (iDeg0 G hvG).hom =
      (iDeg0 F hvF).hom ≫
        (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).map
          ((single₀[C.X]).map φ) := by
  classical
  let φ := inducedEtaleRingedToposMorphism π.left hM hC
  letI := _root_.Child1 φ
  let ModM := SheafOfModules.{1} (ringCatSheaf (RingEt[M.X]))
  let ModC := SheafOfModules.{1} (ringCatSheaf (RingEt[C.X]))
  let Gc := Functor.mapHomologicalComplex (Sheaf.moduleDirectImage φ) (ComplexShape.up ℤ)
  let QM := DerivedCategory.Q (C := ModM)
  let QC := DerivedCategory.Q (C := ModC)
  let WS := HomologicalComplex.quasiIso ModC (ComplexShape.up ℤ)
  let hReplace : ∀ X : CochainComplex ModC ℤ,
      ∃ (I : CochainComplex ModC ℤ) (i : X ⟶ I), QuasiIso i ∧ I.IsKInjective :=
    fun X => unbounded_k_injective_replacement _ _ _ X
  have _ : (Gc ⋙ QM).HasRightDerivedFunctor WS :=
    (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
  let β : Gc ⋙ QM ⟶ QC ⋙ unboundedTotalDirectImage φ :=
    (Gc ⋙ QM).totalRightDerivedUnit QC WS
  have hβiso : ∀ (F : ModC)
      (hv : ∀ q : ℤ, q ≠ 0 → Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor ModM (ComplexShape.up ℤ) q).obj
          ((unboundedTotalDirectImage φ).obj ((single₀[C.X]).obj F)))) ,
      IsIso (β.app ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj F)) :=
    fun F hv => CategoryTheory.Sheaf.isIso_totalRightDerivedUnit_single_zero φ F hv
  refine ⟨fun F hv => ?_, fun F G ψ hvF hvG => ?_⟩
  · haveI := hβiso F hv
    exact (QM.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (Sheaf.moduleDirectImage φ) (ComplexShape.up ℤ) 0).app F)).symm ≪≫
      asIso (β.app ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj F))
  · haveI := hβiso F hvF
    haveI := hβiso G hvG
    -- abbreviations for the two sides
    set eF := (HomologicalComplex.singleMapHomologicalComplex
      (Sheaf.moduleDirectImage φ) (ComplexShape.up ℤ) 0).app F with heF
    set eG := (HomologicalComplex.singleMapHomologicalComplex
      (Sheaf.moduleDirectImage φ) (ComplexShape.up ℤ) 0).app G with heG
    have hnat_e : Gc.map ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ) ≫
        eG.hom = eF.hom ≫ (HomologicalComplex.single ModM (ComplexShape.up ℤ) 0).map
          ((Sheaf.moduleDirectImage φ).map ψ) :=
      (HomologicalComplex.singleMapHomologicalComplex
        (Sheaf.moduleDirectImage φ) (ComplexShape.up ℤ) 0).hom.naturality ψ
    have hnat_β : QM.map (Gc.map ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ)) ≫
        β.app ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj G) =
      β.app ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj F) ≫
        (unboundedTotalDirectImage φ).map (QC.map
          ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ)) :=
      β.naturality _
    have hQeF : QM.map eF.hom ≫ QM.map
          ((HomologicalComplex.single ModM (ComplexShape.up ℤ) 0).map
            ((Sheaf.moduleDirectImage φ).map ψ)) =
        QM.map (Gc.map ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ)) ≫
          QM.map eG.hom := by
      rw [← Functor.map_comp, ← Functor.map_comp, hnat_e]
    have h2 : QM.map ((HomologicalComplex.single ModM (ComplexShape.up ℤ) 0).map
          ((Sheaf.moduleDirectImage φ).map ψ)) ≫ (QM.mapIso eG).inv =
        (QM.mapIso eF).inv ≫ QM.map (Gc.map
          ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ)) := by
      rw [Iso.comp_inv_eq, Category.assoc, Functor.mapIso_hom, ← Functor.map_comp,
        hnat_e, Functor.map_comp, ← Category.assoc, ← Functor.mapIso_hom,
        Iso.inv_hom_id, Category.id_comp]
    show (single₀[M.X]).map ((Sheaf.moduleDirectImage φ).map ψ) ≫
        (((QM.mapIso eG).symm ≪≫ asIso (β.app
          ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj G))).hom) =
      (((QM.mapIso eF).symm ≪≫ asIso (β.app
          ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj F))).hom) ≫
        (unboundedTotalDirectImage φ).map (QC.map
          ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ))
    rw [← DerivedCategory.Q_map_single_map]
    calc QM.map ((HomologicalComplex.single ModM (ComplexShape.up ℤ) 0).map
            ((Sheaf.moduleDirectImage φ).map ψ)) ≫
          (((QM.mapIso eG).symm ≪≫ asIso (β.app
            ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj G))).hom)
        = (QM.mapIso eF).inv ≫ QM.map (Gc.map
            ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ)) ≫
          β.app ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj G) := by
          rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, ← Category.assoc, h2,
            Category.assoc]
      _ = (QM.mapIso eF).inv ≫ β.app
            ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj F) ≫
          (unboundedTotalDirectImage φ).map (QC.map
            ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ)) := by
          rw [hnat_β]
      _ = (((QM.mapIso eF).symm ≪≫ asIso (β.app
            ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).obj F))).hom) ≫
          (unboundedTotalDirectImage φ).map (QC.map
            ((HomologicalComplex.single ModC (ComplexShape.up ℤ) 0).map ψ)) := by
          rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]

end HodgeAtoms.Stack

module

public import Hironaka.Scheme.Modules.IdealSheafFinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic

public section

universe u

open AlgebraicGeometry TopologicalSpace

/-- On a locally Noetherian scheme, an ideal sheaf is coherent and of finite type. For a closed
immersion, its canonical kernel ideal sheaf is quasi-coherent and of finite type. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal"]
theorem finite_type_ideal {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) :
    (SheafOfModules.IsCoherent I.toModules) ∧
      SheafOfModules.IsFiniteType I.toModules ∧
      ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i],
        SheafOfModules.IsQuasicoherent i.ker.toModules ∧
          SheafOfModules.IsFiniteType i.ker.toModules ∧
          ∀ U : X.affineOpens,
            i.ker.ideal U = RingHom.ker (CommRingCat.Hom.hom (i.app U)) := by
  have hI : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) I.toModules :=
    I.isFinitePresentation_toModules
  obtain ⟨qI, hqI⟩ := hI.exists_quasicoherentData
  have hIqc : SheafOfModules.IsQuasicoherent.{u, u, u} I.toModules :=
    SheafOfModules.QuasicoherentData.isQuasicoherent.{u, u, u, u} qI
  have hIlocal : qI.localGeneratorsData.IsFiniteType := by
    constructor
    intro j
    exact (hqI.isFinite_presentation j).isFiniteType_generators
  have hIft : SheafOfModules.IsFiniteType.{u, u, u} I.toModules :=
    SheafOfModules.IsFiniteType.mk.{u, u, u} (M := I.toModules)
      ⟨qI.localGeneratorsData, hIlocal⟩
  have hIcoherent : SheafOfModules.IsCoherent I.toModules :=
    (HodgeAtoms.locally_noetherian_qc_module_iff_coherent I.toModules).mpr
      ⟨hIqc, hIft⟩
  refine ⟨hIcoherent, hIft, ?_⟩
  intro Z i hi
  have hK : SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf) i.ker.toModules :=
    i.ker.isFinitePresentation_toModules
  obtain ⟨qK, hqK⟩ := hK.exists_quasicoherentData
  have hKqc : SheafOfModules.IsQuasicoherent.{u, u, u} i.ker.toModules :=
    SheafOfModules.QuasicoherentData.isQuasicoherent.{u, u, u, u} qK
  have hKlocal : qK.localGeneratorsData.IsFiniteType := by
    constructor
    intro j
    exact (hqK.isFinite_presentation j).isFiniteType_generators
  have hKft : SheafOfModules.IsFiniteType.{u, u, u} i.ker.toModules :=
    SheafOfModules.IsFiniteType.mk.{u, u, u} (M := i.ker.toModules)
      ⟨qK.localGeneratorsData, hKlocal⟩
  refine ⟨hKqc, hKft, ?_⟩
  intro U
  rw [← Scheme.IdealSheafData.sections_eq_ideal]
  exact Ideal.ext fun s => (Scheme.Hom.mem_ker_sections_iff i).trans RingHom.mem_ker.symm

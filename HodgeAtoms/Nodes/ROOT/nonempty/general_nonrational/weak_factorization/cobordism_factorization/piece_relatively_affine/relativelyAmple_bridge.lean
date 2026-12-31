module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf.api
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The project's relative ampleness of an invertible sheaf implies TauCeti's
relative ampleness of its line-bundle class: locally on the base the sheaf is,
after a positive tensor power, the pullback of the ample twisting sheaf of a
relative Proj along an immersion. -/
theorem isRelativelyAmple_of_isSheafRelativelyAmple {S W : Scheme.{0}} (w : W ⟶ S)
    (hw : IsProper w)
    (L : InvertibleSheaf W) (h : IsSheafRelativelyAmple w L) :
    (LineBundleClass.mk L).IsRelativelyAmple w := by
  classical
  haveI := hw
  rw [isSheafRelativelyAmple_iff] at h
  obtain ⟨_, hloc⟩ := h
  choose V hV m hm F hF j hjImm hjbase hiso using fun s =>
    hloc s
  have hcov : ⨆ s, V s = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hV y⟩
  refine (LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top V hcov).mpr fun s => ?_
  -- The twist class on the relative Proj is relatively ample.
  have hgen : (((gradedSymmetricAlgebra (V s : Scheme)).obj (F s)).obj).IsGeneratedInDegreeOne :=
    isGeneratedInDegreeOne_gradedSymmetricAlgebra (F s)
  haveI : (((gradedSymmetricAlgebra (V s : Scheme)).obj (F s)).obj.X 1).IsFiniteType := by
    haveI : (F s).obj.IsFiniteType :=
      inferInstanceAs ((⟨(F s).obj, hF s⟩ : FiniteLocallyFreeSheaf (V s : Scheme)).obj).IsFiniteType
    rw [gradedSymmetricAlgebra_obj_obj_X]
    exact SheafOfModules.IsFiniteType.of_iso (M := (F s).obj)
      ((SheafOfModules.symmetricPowerOneIso (V s : Scheme).sheaf).app (F s).obj).symm
  have htw := CommMon.isRelativelyAmple_relativeProjTwistingSheaf_of_isGeneratedInDegreeOne_of_isFiniteType
    (((gradedSymmetricAlgebra (V s : Scheme)).obj (F s)).obj) hgen (n := 1) one_pos
  haveI := hjImm s
  haveI : IsProper (j s ≫
      (((gradedSymmetricAlgebra (V s : Scheme)).obj (F s)).obj).relativeProjToBase) :=
    (hjbase s).symm ▸ inferInstance
  haveI : IsProper (j s) := IsProper.of_comp (j s)
    (((gradedSymmetricAlgebra (V s : Scheme)).obj (F s)).obj.relativeProjToBase)
  haveI : IsClosedImmersion (j s) :=
    IsClosedImmersion.of_isPreimmersion _ (Scheme.Hom.isClosedMap _).isClosed_range
  haveI : IsAffineHom (j s) := inferInstance
  have hpull := htw.pullback (j s)
  rw [hjbase s] at hpull
  obtain ⟨iso⟩ := hiso s
  have hclass : LineBundleClass.pullback (j s)
        (LineBundleClass.mk ⟨(((gradedSymmetricAlgebra (V s : Scheme)).obj (F s)).obj).relativeProjTwistingSheaf 1,
          (((gradedSymmetricAlgebra (V s : Scheme)).obj (F s)).obj).isInvertible_relativeProjTwistingSheaf hgen 1⟩)
      = (LineBundleClass.pullback (w ⁻¹ᵁ V s).ι (LineBundleClass.mk L)) ^ (m s) := by
    rw [LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
      ← LineBundleClass.mk_objTensorPow]
    exact LineBundleClass.mk_eq_mk_iff.mpr
      ⟨iso.symm.trans (eqToIso (by rw [InvertibleSheaf.tensorPow_obj,
        InvertibleSheaf.objTensorPow_obj]))⟩
  rw [hclass] at hpull
  exact LineBundleClass.IsRelativelyAmple.of_pow (hm s) hpull

end HodgeAtoms

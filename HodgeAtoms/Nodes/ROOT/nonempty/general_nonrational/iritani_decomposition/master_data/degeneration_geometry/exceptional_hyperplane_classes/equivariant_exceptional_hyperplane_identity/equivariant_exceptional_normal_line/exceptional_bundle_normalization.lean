module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.deformation_exceptional_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_bundle_normalization_alpha_src
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_bundle_normalization_serre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_bundle_normalization_blowup_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_bundle_normalization_rees
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

/-- Exceptional bundle normalization for a regular centre given a conormal
identification: for a centre ideal datum `Ic` on `Y` whose inclusion is a regular
closed immersion (`hreg`), a finite locally free sheaf `E` on `B` with dual `G`,
a centre identification `eZ`, the cartesian exceptional pullback square `sq`, and
an isomorphism `split` of the pullback of `G` with the conormal of the centre, the
exceptional divisor is isomorphic to the projective bundle of `G` over `B`, and the
restricted exceptional ideal line is isomorphic to the pulled-back tautological
`O(1)` compatibly with the Rees quotient `reesQuot` (defined from `split` and `sq`
by the cartesian conormal map) and the pulled-back universal Serre quotient;
`reesQuot` is epi. -/
@[blueprint "exceptional_bundle_normalization"]
theorem exceptional_bundle_normalization
    {Y B : Scheme} (Ic : Y.IdealSheafData) (E : B.Modules)
    (hE : Scheme.Modules.isFiniteLocallyFree B E)
    (eZ : Ic.subscheme ≅ B)
    (sq : IsPullback Ic.exceptionalDivisor.subschemeι
      ((Ic.comapIso Ic.blowUpπ).hom ≫ pullback.snd Ic.blowUpπ Ic.subschemeι)
      Ic.blowUpπ Ic.subschemeι)
    (split : (pback eZ.hom).obj (SheafOfModules.dual E : B.Modules) ≅
      (Scheme.Hom.conormal Ic.subschemeι).obj)
    (hJ : Ic.exceptionalDivisor.IsEffectiveCartier)
    (hreg : IsRegularClosedImmersion Ic.subschemeι) :
    let G : B.Modules := SheafOfModules.dual E
    letI : G.IsQuasicoherent :=
      letI : G.IsLocallyFree :=
        (FiniteLocallyFreeSheaf.dual (⟨E, hE⟩ : FiniteLocallyFreeSheaf B)).property.1
      inferInstance
    let bundle := G.projectiveBundle
    let p := G.projectiveBundleπ
    let Eflf : FiniteLocallyFreeSheaf B := ⟨E, hE⟩
    let serreO1 := Stack.schemeTautologicalO1 (Stack.dualQuasicoherent Eflf)
    let serreQ := Stack.schemeDegreeOneQuotient Eflf
    let J := Ic.exceptionalDivisor
    let j := J.subschemeι
    let πC := (Ic.comapIso Ic.blowUpπ).hom ≫ pullback.snd Ic.blowUpπ Ic.subschemeι
    let πZ := πC ≫ eZ.hom
    ∃ (eHat : J.subscheme ≅ bundle) (hp : eHat.hom ≫ p = πZ),
      let M := (InvertibleSheaf.pullback j).obj hJ.toInvertibleSheaf
      let A := (InvertibleSheaf.pullback eHat.hom).obj serreO1
      let reesQuot : (pback πZ).obj G ⟶ M.obj := (pullbackComp πC eZ.hom).inv.app G ≫
        (pback πC).map split.hom ≫
        @Stack.conormalCartesianMap _ _ _ _ Ic.subschemeι j πC Ic.blowUpπ
          (inferInstanceAs (IsClosedImmersion Ic.subschemeι))
          (inferInstanceAs (IsClosedImmersion J.subschemeι)) sq ≫
        (Scheme.Hom.conormalObjIsoPullbackKer J.subschemeι).hom ≫
        (pback j).map (eqToHom ((congrArg Scheme.IdealSheafData.sheaf
          J.ker_subschemeι).trans hJ.toInvertibleSheaf_obj.symm))
      let serreQuot : (pback πZ).obj G ⟶ A.obj := (pullbackCongr hp.symm).hom.app G ≫
        (pullbackComp eHat.hom p).inv.app G ≫ (pback eHat.hom).map serreQ
      ∃ (iso : M.obj ≅ A.obj), Epi reesQuot ∧ reesQuot ≫ iso.hom = serreQuot := by
  classical
  intro G bundle p Eflf serreO1 serreQ J j πC πZ
  have hGqc : G.IsQuasicoherent :=
    letI : G.IsLocallyFree :=
      (FiniteLocallyFreeSheaf.dual (⟨E, hE⟩ : FiniteLocallyFreeSheaf B)).property.1
    inferInstance
  have hTqc : Ic.toModules.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso (sheafToModulesIso Ic)
      (Scheme.IdealSheafData.isQuasicoherent_sheaf Ic)
  -- The conormal identification `split`, transported along `eZ` to an isomorphism `α` from
  -- the pullback of the centre ideal to `G`.
  obtain ⟨α, hαinv⟩ := exists_pullbackTransportIso eZ Ic.subschemeι G Ic.toModules
    (split ≪≫ Scheme.Hom.conormalObjIsoPullbackKer Ic.subschemeι ≪≫
      (pback Ic.subschemeι).mapIso
        (eqToIso (congrArg Scheme.IdealSheafData.sheaf Ic.ker_subschemeι) ≪≫
          sheafToModulesIso Ic))
    ((split.hom ≫ (Scheme.Hom.conormalObjIsoPullbackKer Ic.subschemeι).hom) ≫
      (pback Ic.subschemeι).map
        (eqToHom (congrArg Scheme.IdealSheafData.sheaf Ic.ker_subschemeι) ≫
          (sheafToModulesIso Ic).hom))
    (Category.assoc _ _ _).symm
  obtain ⟨eHat, hp, heMap, -, -, -, -⟩ := deformationExceptionalComparison Ic G hreg eZ α
  refine ⟨eHat, hp, ?_⟩
  intro M A reesQuot serreQuot
  -- The blowup side, the Serre side and the Rees side.
  obtain ⟨β', hβ'⟩ := exceptionalBundleNormalizationBlowupLine Ic hJ
  obtain ⟨κ, hκ⟩ := exceptionalBundleNormalizationSerre (eZ.inv ≫ Ic.subschemeι)
    ⟨Ic.toModules, hTqc⟩ Eflf α
  have hM : (pback J.subschemeι).obj (Ic.comap Ic.blowUpπ).sheaf =
      (pback J.subschemeι).obj hJ.toInvertibleSheaf.obj :=
    (congrArg ((pback J.subschemeι).obj) hJ.toInvertibleSheaf_obj).symm
  have hrees : reesQuot = _ := exceptionalBundleNormalizationRees Ic.subschemeι J.subschemeι πC
    Ic.blowUpπ sq eZ.hom G split.hom Ic Ic.ker_subschemeι (sheafToModulesIso Ic)
    ((congrArg Scheme.IdealSheafData.sheaf J.ker_subschemeι).trans
      hJ.toInvertibleSheaf_obj.symm) hM
  have hA := exceptionalBundleNormalizationAssembly πC eZ.hom eZ.inv Ic.subschemeι
    Ic.exceptionalDivisor.subschemeι Ic.blowUpπ Ic.blowUpToProjectiveBundle
    Ic.toModules.projectiveBundleπ eHat.hom p _ sq.w Ic.blowUpToProjectiveBundle_π heMap hp
    (Stack.projectiveBundleMap_ofIso_isPullback (eZ.inv ≫ Ic.subschemeι) Ic.toModules G α).w
    eZ.inv_hom_id eZ.hom_inv_id G Ic.subschemeι.ker.sheaf Ic.toModules _
    (split.hom ≫ (Scheme.Hom.conormalObjIsoPullbackKer Ic.subschemeι).hom)
    (eqToHom (congrArg Scheme.IdealSheafData.sheaf Ic.ker_subschemeι) ≫
      (sheafToModulesIso Ic).hom)
    ((pback Ic.blowUpπ).map (sheafToModulesIso Ic).inv ≫ Ic.pullbackSheafHom Ic.blowUpπ)
    β' (Stack.schemeQuasicoherentDegreeOneQuotient ⟨Ic.toModules, hTqc⟩) hβ' α.inv hαinv
    κ.hom serreQ hκ
  -- The comparison isomorphism.
  refine ⟨eqToIso hM.symm ≪≫
    (pback Ic.exceptionalDivisor.subschemeι).mapIso β' ≪≫
    (pullbackComp Ic.exceptionalDivisor.subschemeι Ic.blowUpToProjectiveBundle).app _ ≪≫
    (pullbackCongr heMap.symm).app _ ≪≫
    ((pullbackComp eHat.hom _).app _).symm ≪≫
    (pback eHat.hom).mapIso κ,
    exceptionalBundleNormalizationRees_epi Ic.subschemeι J.subschemeι πC Ic.blowUpπ sq eZ.hom G
      split ((congrArg Scheme.IdealSheafData.sheaf J.ker_subschemeι).trans
        hJ.toInvertibleSheaf_obj.symm), ?_⟩
  rw [hrees]
  exact reesSerreChain.trans hA

end HodgeAtoms

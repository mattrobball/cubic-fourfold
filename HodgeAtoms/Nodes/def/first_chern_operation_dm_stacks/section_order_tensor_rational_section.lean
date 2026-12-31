module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_two_framed_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.binary_tensor_frame_smul
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_module
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import StacksFrontier.AlgebraicGeometry.Divisors.RationalFunctionZeroDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Along a prime substack of the normalization, tensor products add section orders. -/
@[blueprint "section_order_tensor_rational_section"]
theorem sectionOrder_tensorRationalSection
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y) (a : normalizationDatum Y W)
    (A C : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing a.source.X.toSchPseudofunctor)))
    [hA : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing a.source.X.toSchPseudofunctor)) A]
    [hC : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing a.source.X.toSchPseudofunctor)) C]
    (s : rationalSection a.source.X ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison a.source.X).inv).obj A))
    (hs : s ≠ zeroRationalSection a.source.X _)
    (t : rationalSection a.source.X ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison a.source.X).inv).obj C))
    (ht : t ≠ zeroRationalSection a.source.X _)
    (D : IntegralClosedSubstack a.source) :
    let R := structureSheaf a.source.X.toSchPseudofunctor
    let Rc := structureSheafCommRing a.source.X.toSchPseudofunctor
    let tr := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison a.source.X).inv
    let P := TauCeti.SheafOfModules.tensorProduct Rc A C
    let hM := isInvertible_restrictScalars_of_isIso (structureSheafComparison a.source.X).inv A (hM := hA)
    let hN := isInvertible_restrictScalars_of_isIso (structureSheafComparison a.source.X).inv C (hM := hC)
    let hP := isInvertible_restrictScalars_of_isIso (structureSheafComparison a.source.X).inv P
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct (R := Rc) (M := A) (N := C))
    let hst : tensorRationalSection a.sourceWhole.isDeligneMumford A C s t ≠
        zeroRationalSection a.source.X (tr.obj P) :=
      tensorRationalSection_ne_zero a.sourceWhole.isDeligneMumford
        (fun D p hp => etaleChart_isReduced_of_integralClosedSubstack a.source a.sourceWhole
          (fun S x => by rw [a.source_is_whole]; trivial) p hp)
        (by
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
            dmFiniteTypeProperStacks.pointsTopology a.source.X
          letI : TopologicalSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack
          haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
            a.sourceWhole.irreducible
          have hsurj : Function.Surjective a.sourceWhole.W.pointsMap :=
            ClosedSubstack.pointsMap_surjective_of_objects_top a.sourceWhole.W a.source_is_whole
          have hcont : Continuous a.sourceWhole.W.pointsMap :=
            (ClosedSubstack.pointsMap_embedding a.sourceWhole.W).continuous
          exact hsurj.irreducibleSpace hcont)
        A C hA hC s hs t ht
    @sectionOrder _ _ _ _ Y W a (tr.obj P) hP
        (tensorRationalSection a.sourceWhole.isDeligneMumford A C s t) hst D =
      @sectionOrder _ _ _ _ Y W a (tr.obj A) hM s hs D +
      @sectionOrder _ _ _ _ Y W a (tr.obj C) hN t ht D := by
  classical
  intro R Rc tr P hM hN hP hst
  let X := a.source.X
  let hX : IsDeligneMumford X := a.sourceWhole.isDeligneMumford
  letI : TauCeti.SheafOfModules.IsInvertible (R := R) (tr.obj A) := hM
  letI : TauCeti.SheafOfModules.IsInvertible (R := R) (tr.obj C) := hN
  letI : TauCeti.SheafOfModules.IsInvertible (R := R) (tr.obj P) := hP
  letI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf Rc) A := hA
  letI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf Rc) C := hC
  obtain ⟨c, ⟨eA⟩, ⟨eC⟩⟩ := exists_two_framedOrderChart Y W a D A C
  let : IsIntegral c.U := c.hIntegral
  let : IsLocallyNoetherian c.U := c.hLocallyNoetherian
  let U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
  obtain ⟨dA, dC, dP, _, _, hframeTensor⟩ := exists_binary_tensorFrame X A C U eA eC
  obtain ⟨j, ρ, hframe⟩ := exists_chartFrameComparison X hX c.U c.p c.hp
  obtain ⟨mA⟩ := sectionOrderChartTrivialization_exists Y W a (tr.obj A) s hs D c
  obtain ⟨mC⟩ := sectionOrderChartTrivialization_exists Y W a (tr.obj C) t ht D c
  let st := tensorRationalSection hX A C s t
  obtain ⟨mP⟩ := sectionOrderChartTrivialization_exists Y W a (tr.obj P) st hst D c
  letI : SheafOfModules.isInvertible c.U mA.Mchart := mA.hInvertible
  letI : SheafOfModules.isInvertible c.U mC.Mchart := mC.hInvertible
  letI : SheafOfModules.isInvertible c.U mP.Mchart := mP.hInvertible
  obtain ⟨qA⟩ := sectionOrderChartPulled_exists Y W a (tr.obj A) s hs D c mA
  obtain ⟨qC⟩ := sectionOrderChartPulled_exists Y W a (tr.obj C) t ht D c mC
  obtain ⟨qP⟩ := sectionOrderChartPulled_exists Y W a (tr.obj P) st hst D c mP
  have hAorder : sectionOrder Y W a (tr.obj A) s hs D =
      HodgeAtoms.Chow.rationalSectionDivisor mA.Mchart mA.e mA.hDense c.u :=
    sectionOrderChartData_independent Y W a (tr.obj A) s hs D _ ⟨c, mA, qA⟩
  have hCorder : sectionOrder Y W a (tr.obj C) t ht D =
      HodgeAtoms.Chow.rationalSectionDivisor mC.Mchart mC.e mC.hDense c.u :=
    sectionOrderChartData_independent Y W a (tr.obj C) t ht D _ ⟨c, mC, qC⟩
  have hPorder : sectionOrder Y W a (tr.obj P) st hst D =
      HodgeAtoms.Chow.rationalSectionDivisor mP.Mchart mP.e mP.hDense c.u :=
    sectionOrderChartData_independent Y W a (tr.obj P) st hst D _ ⟨c, mP, qP⟩
  have hlocal : HodgeAtoms.Chow.rationalSectionDivisor mP.Mchart mP.e mP.hDense c.u =
      HodgeAtoms.Chow.rationalSectionDivisor mA.Mchart mA.e mA.hDense c.u +
      HodgeAtoms.Chow.rationalSectionDivisor mC.Mchart mC.e mC.hDense c.u := by
    letI : Nonempty mA.O := mA.hDense.nonempty.to_subtype
    letI : Nonempty mC.O := mC.hDense.nonempty.to_subtype
    obtain ⟨bA, hbA⟩ := hframe (tr.obj A) mA.Mchart mA.hMchart dA
    obtain ⟨bC, hbC⟩ := hframe (tr.obj C) mC.Mchart mC.hMchart dC
    obtain ⟨bP, hbP⟩ := hframe (tr.obj P) mP.Mchart mP.hMchart dP
    let iA : mA.O ⟶ (⊤ : c.U.Opens) := homOfLE le_top
    let iC : mC.O ⟶ (⊤ : c.U.Opens) := homOfLE le_top
    obtain ⟨rA, hrA, -⟩ := existsUnique_map_trivializationGenerator_eq_smul mA.Mchart mA.e bA (𝟙 mA.O) iA
    obtain ⟨rC, hrC, -⟩ := existsUnique_map_trivializationGenerator_eq_smul mC.Mchart mC.e bC (𝟙 mC.O) iC
    rw [op_id, mA.Mchart.presheaf.map_id, ConcreteCategory.id_apply] at hrA
    rw [op_id, mC.Mchart.presheaf.map_id, ConcreteCategory.id_apply] at hrC
    let O : c.U.Opens := mA.O ⊓ mC.O
    have hO : Dense (O : Set c.U) := mA.hDense.inter_of_isOpen_right mC.hDense mC.O.isOpen
    letI : Nonempty O := hO.nonempty.to_subtype
    let jA : O ⟶ mA.O := homOfLE inf_le_left
    let jC : O ⟶ mC.O := homOfLE inf_le_right
    let v : Γ(c.U, O) := c.U.presheaf.map jA.op rA.val
    let w : Γ(c.U, O) := c.U.presheaf.map jC.op rC.val
    have hv : IsUnit v := rA.isUnit.map (c.U.presheaf.map jA.op).hom
    have hw : IsUnit w := rC.isUnit.map (c.U.presheaf.map jC.op).hom
    let V := zariskiRestrictionObj X.toSchPseudofunctor c.U c.p c.hp O
    let fA := zariskiRestrictionMap X.toSchPseudofunctor c.U c.p c.hp jA
    let fC := zariskiRestrictionMap X.toSchPseudofunctor c.U c.p c.hp jC
    have hmemA := denseOpenEtale_mem_of_hom mA.sRep.denseOpen.val fA mA.hChartMem
    have hmemC := denseOpenEtale_mem_of_hom mC.sRep.denseOpen.val fC mC.hChartMem
    let xA : (tr.obj A).val.obj (op V) := mA.sRep.sectionData.val (op ⟨V, hmemA⟩)
    let xC : (tr.obj C).val.obj (op V) := mC.sRep.sectionData.val (op ⟨V, hmemC⟩)
    have hxA : xA = ρ O v • (show (tr.obj A).val.obj (op V) from
        dA.hom.val.app (op (Over.mk (j O))) (1 : R.obj.obj (op V))) := by
      let VA := zariskiRestrictionObj X.toSchPseudofunctor c.U c.p c.hp mA.O
      have hsA := Functor.sections_property mA.sRep.sectionData
        (j := op ⟨VA, mA.hChartMem⟩) (j' := op ⟨V, hmemA⟩) ((ObjectProperty.homMk fA).op)
      change (tr.obj A).val.map fA.op
        (mA.sRep.sectionData.val (op ⟨VA, mA.hChartMem⟩)) = xA at hsA
      have hnA := zariskiRestriction_hom_naturality mA.hMchart jA
        (trivializationGenerator mA.Mchart mA.e)
      have hmap : mA.Mchart.val.map jA.op (trivializationGenerator mA.Mchart mA.e) =
          v • mA.Mchart.val.map (homOfLE (le_top : O ≤ ⊤)).op
            (trivializationGenerator mA.Mchart bA) := by
        have hi : jA ≫ iA = homOfLE (le_top : O ≤ ⊤) := Subsingleton.elim _ _
        change mA.Mchart.presheaf.map jA.op (trivializationGenerator mA.Mchart mA.e) =
          v • mA.Mchart.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
            (trivializationGenerator mA.Mchart bA)
        rw [hrA, Scheme.Modules.map_smul mA.Mchart jA rA.val,
          ← Functor.map_comp_apply, ← op_comp, hi]
      have hgA : mA.sRep.sectionData.val (op ⟨VA, mA.hChartMem⟩) =
          mA.hMchart.hom.app (op mA.O)
            (ULift.up (trivializationGenerator mA.Mchart mA.e)) := mA.hGenerator.symm
      have hfirst : xA = (tr.obj A).val.map fA.op
          (mA.hMchart.hom.app (op mA.O)
            (ULift.up (trivializationGenerator mA.Mchart mA.e))) :=
        hsA.symm.trans (congrArg ((tr.obj A).val.map fA.op).hom hgA)
      have hlast : mA.hMchart.hom.app (op O)
          (ULift.up (mA.Mchart.val.map jA.op (trivializationGenerator mA.Mchart mA.e))) =
          ρ O v • (show (tr.obj A).val.obj (op V) from
            dA.hom.val.app (op (Over.mk (j O))) (1 : R.obj.obj (op V))) := by
        rw [hmap]
        exact hbA O v
      exact hfirst.trans (hnA.symm.trans hlast)
    have hxC : xC = ρ O w • (show (tr.obj C).val.obj (op V) from
        dC.hom.val.app (op (Over.mk (j O))) (1 : R.obj.obj (op V))) := by
      let VC := zariskiRestrictionObj X.toSchPseudofunctor c.U c.p c.hp mC.O
      have hsC := Functor.sections_property mC.sRep.sectionData
        (j := op ⟨VC, mC.hChartMem⟩) (j' := op ⟨V, hmemC⟩) ((ObjectProperty.homMk fC).op)
      change (tr.obj C).val.map fC.op
        (mC.sRep.sectionData.val (op ⟨VC, mC.hChartMem⟩)) = xC at hsC
      have hnC := zariskiRestriction_hom_naturality mC.hMchart jC
        (trivializationGenerator mC.Mchart mC.e)
      have hmap : mC.Mchart.val.map jC.op (trivializationGenerator mC.Mchart mC.e) =
          w • mC.Mchart.val.map (homOfLE (le_top : O ≤ ⊤)).op
            (trivializationGenerator mC.Mchart bC) := by
        have hi : jC ≫ iC = homOfLE (le_top : O ≤ ⊤) := Subsingleton.elim _ _
        change mC.Mchart.presheaf.map jC.op (trivializationGenerator mC.Mchart mC.e) =
          w • mC.Mchart.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
            (trivializationGenerator mC.Mchart bC)
        rw [hrC, Scheme.Modules.map_smul mC.Mchart jC rC.val,
          ← Functor.map_comp_apply, ← op_comp, hi]
      have hgC : mC.sRep.sectionData.val (op ⟨VC, mC.hChartMem⟩) =
          mC.hMchart.hom.app (op mC.O)
            (ULift.up (trivializationGenerator mC.Mchart mC.e)) := mC.hGenerator.symm
      have hfirst : xC = (tr.obj C).val.map fC.op
          (mC.hMchart.hom.app (op mC.O)
            (ULift.up (trivializationGenerator mC.Mchart mC.e))) :=
        hsC.symm.trans (congrArg ((tr.obj C).val.map fC.op).hom hgC)
      have hlast : mC.hMchart.hom.app (op O)
          (ULift.up (mC.Mchart.val.map jC.op (trivializationGenerator mC.Mchart mC.e))) =
          ρ O w • (show (tr.obj C).val.obj (op V) from
            dC.hom.val.app (op (Over.mk (j O))) (1 : R.obj.obj (op V))) := by
        rw [hmap]
        exact hbC O w
      exact hfirst.trans (hnC.symm.trans hlast)
    let iO : O ⟶ (⊤ : c.U.Opens) := homOfLE le_top
    let z : Γ(mP.Mchart, O) := (v * w) • mP.Mchart.presheaf.map iO.op
      (trivializationGenerator mP.Mchart bP)
    have hz : O ≤ mP.Mchart.nonvanishingLocus z := by
      have hu : IsUnit (v * w) := hv.mul hw
      dsimp only [z]
      rw [nonvanishingLocus_smul, c.U.basicOpen_of_isUnit hu, nonvanishingLocus_map,
        nonvanishingLocus_trivializationGenerator, inf_top_eq, inf_idem]
    obtain ⟨eP, heP⟩ := HodgeAtoms.exists_trivialization_generator_eq mP.Mchart z hz
    let rp := tensorRepresentative hX A C mA.sRep mC.sRep
    have hrp : rationalSection.mk rp = st := by
      rw [← tensorRationalSection_mk hX A C mA.sRep mC.sRep, mA.sRep_eq, mC.sRep_eq]
    have hmemP : ∀ (S : Scheme.{u}) (g : AlgSpace.ofScheme.obj S ⟶ V.V) (x : S),
        dmFiniteTypeProperStacks.pointOfScheme X S
          (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) V.v) x ∈ rp.denseOpen.val := by
      intro S g x
      rw [tensorRepresentative_denseOpen]
      exact ⟨hmemA S g x, hmemC S g x⟩
    have hgen : mP.hMchart.hom.app (op O) (ULift.up (trivializationGenerator mP.Mchart eP)) =
        rp.sectionData.val (op ⟨V, hmemP⟩) := by
      have heval := tensorRepresentative_sectionData_val_apply hX A C mA.sRep mC.sRep
        V hmemA hmemC hmemP
      have hscale := hbP O (v * w)
      rw [map_mul] at hscale
      have hpair := hframeTensor V (j O) (ρ O v) (ρ O w)
      have hcoord := congrArg₂ (tensorSectionValue Rc A C (op V)) hxA.symm hxC.symm
      exact (congrArg (fun q : Γ(mP.Mchart, O) =>
        mP.hMchart.hom.app (op O) (ULift.up q)) heP).trans
          (hscale.trans (hpair.trans (hcoord.trans heval.symm)))
    let mP' : sectionOrderChartTrivialization Y W a (tr.obj P) st hst D c :=
      { Mchart := mP.Mchart, hMchart := mP.hMchart, hInvertible := mP.hInvertible
        O := O, e := eP, hDense := hO, sRep := rp, sRep_eq := hrp
        hChartMem := hmemP, hGenerator := hgen }
    obtain ⟨qP'⟩ := sectionOrderChartPulled_exists Y W a (tr.obj P) st hst D c mP'
    have hchange := sectionOrderChartData_independent Y W a (tr.obj P) st hst D
      ⟨c, mP, qP⟩ ⟨c, mP', qP'⟩
    have hneA : c.U.germToFunctionField mA.O rA.val ≠ 0 :=
      (rA.isUnit.map (c.U.germToFunctionField mA.O).hom).ne_zero
    have hneC : c.U.germToFunctionField mC.O rC.val ≠ 0 :=
      (rC.isUnit.map (c.U.germToFunctionField mC.O).hom).ne_zero
    rw [hchange, divisor_in_global_frame mP.Mchart eP hO bP (v * w) heP,
      divisor_in_global_frame mA.Mchart mA.e mA.hDense bA rA.val hrA,
      divisor_in_global_frame mC.Mchart mC.e mC.hDense bC rC.val hrC,
      map_mul, Scheme.ord_mul, Stacks.Divisors.germToFunctionField_map jA,
      Stacks.Divisors.germToFunctionField_map jC]
    · change c.U.germToFunctionField O (c.U.presheaf.map jA.op rA.val) ≠ 0
      rw [Stacks.Divisors.germToFunctionField_map jA]
      exact hneA
    · change c.U.germToFunctionField O (c.U.presheaf.map jC.op rC.val) ≠ 0
      rw [Stacks.Divisors.germToFunctionField_map jC]
      exact hneC
  exact hPorder.trans (hlocal.trans (congrArg₂ (· + ·) hAorder.symm hCorder.symm))

end HodgeAtoms.Stack

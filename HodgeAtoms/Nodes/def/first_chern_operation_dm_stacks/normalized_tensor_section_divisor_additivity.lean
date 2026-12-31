module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalized_divisor_tensor_power_smul
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_tensor_rational_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor.api
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The normalized divisor of a tensor of rational sections is the sum of their divisors. -/
private theorem firstChernNormalizedDivisor_tensorRationalSection_aux
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y) (hX : IsDeligneMumford W.W.toStack)
    (EN FN : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor)))
    [hEN : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.W.toStack.toSchPseudofunctor)) EN]
    [hFN : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.W.toStack.toSchPseudofunctor)) FN]
    (sL : rationalSection W.W.toStack ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).obj EN))
    (hsL : sL ≠ zeroRationalSection W.W.toStack _)
    (sM : rationalSection W.W.toStack ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).obj FN))
    (hsM : sM ≠ zeroRationalSection W.W.toStack _)
    (ht : tensorRationalSection hX EN FN sL sM ≠ zeroRationalSection W.W.toStack _)
    (a : normalizationDatum Y W) (d : ℤ)
    (g : StackInGroupoids.Hom a.source.X W.W.toStack) (hg : g = a.nu.left) :
    let X := W.W.toStack
    let R := structureSheafCommRing X.toSchPseudofunctor
    let tr := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv
    let P := TauCeti.SheafOfModules.tensorProduct R EN FN
    let htrP := isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv P
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct (R := R) (M := EN) (N := FN))
    firstChernNormalizedDivisor Y W hX (tr.obj P) htrP (tensorRationalSection hX EN FN sL sM) ht a d =
      firstChernNormalizedDivisor Y W hX (tr.obj EN)
        (isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv EN (hM := hEN)) sL hsL a d +
      firstChernNormalizedDivisor Y W hX (tr.obj FN)
        (isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv FN (hM := hFN)) sM hsM a d := by
  classical
  intro X R tr P htrP
  let t := tensorRationalSection hX EN FN sL sM
  obtain ⟨fPts, ⟨hfPts, hfPtsEq⟩, _⟩ := points_map_continuous_existsUnique g
  let hPullDense := fun D hOpen hDense =>
    normalization_points_dense_preimage Y W a fPts hfPts (hg ▸ hfPtsEq) D hOpen hDense
  let RS := structureSheaf a.source.X.toSchPseudofunctor
  let RC := structureSheafCommRing a.source.X.toSchPseudofunctor
  let toS := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison a.source.X).hom
  let fromS := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison a.source.X).inv
  let toY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom
  let ρ := inducedEtaleRingedToposMorphism g hX a.sourceWhole.isDeligneMumford
  let F := CategoryTheory.Sheaf.modulePullback
    (structureSheafCommRing X.toSchPseudofunctor) RC ρ
  let MA := rationalSectionPullbackTarget g a.sourceWhole.isDeligneMumford hX (tr.obj EN)
  let MB := rationalSectionPullbackTarget g a.sourceWhole.isDeligneMumford hX (tr.obj FN)
  let MP := rationalSectionPullbackTarget g a.sourceWhole.isDeligneMumford hX (tr.obj P)
  let pA := rationalSectionPullback g a.sourceWhole.isDeligneMumford hX (tr.obj EN)
    fPts hfPts hfPtsEq hPullDense sL
  let pB := rationalSectionPullback g a.sourceWhole.isDeligneMumford hX (tr.obj FN)
    fPts hfPts hfPtsEq hPullDense sM
  let pP := rationalSectionPullback g a.sourceWhole.isDeligneMumford hX (tr.obj P)
    fPts hfPts hfPtsEq hPullDense t
  have htrA := isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv EN (hM := hEN)
  have htrB := isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv FN (hM := hFN)
  have hMA : TauCeti.SheafOfModules.IsInvertible (R := RS) MA :=
    isInvertible_rationalSectionPullbackTarget g a.sourceWhole.isDeligneMumford hX (tr.obj EN) htrA
  have hMB : TauCeti.SheafOfModules.IsInvertible (R := RS) MB :=
    isInvertible_rationalSectionPullbackTarget g a.sourceWhole.isDeligneMumford hX (tr.obj FN) htrB
  have hMP : TauCeti.SheafOfModules.IsInvertible (R := RS) MP :=
    isInvertible_rationalSectionPullbackTarget g a.sourceWhole.isDeligneMumford hX (tr.obj P) htrP
  letI : TauCeti.SheafOfModules.IsInvertible (R := RS) MA := hMA
  letI : TauCeti.SheafOfModules.IsInvertible (R := RS) MB := hMB
  letI : TauCeti.SheafOfModules.IsInvertible (R := RS) MP := hMP
  have hpA :=
    normalization_rationalSectionPullback_ne_zero_of_eq Y W a hX (tr.obj EN) g hg
      fPts hfPts hfPtsEq hPullDense sL hsL
  have hpB :=
    normalization_rationalSectionPullback_ne_zero_of_eq Y W a hX (tr.obj FN) g hg
      fPts hfPts hfPtsEq hPullDense sM hsM
  have hpP :=
    normalization_rationalSectionPullback_ne_zero_of_eq Y W a hX (tr.obj P) g hg
      fPts hfPts hfPtsEq hPullDense t ht
  let EA := toS.obj MA
  let EB := toS.obj MB
  let EP := TauCeti.SheafOfModules.tensorProduct RC EA EB
  let A' := toY.obj (tr.obj EN)
  let B' := toY.obj (tr.obj FN)
  let eYA := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison X).hom (structureSheafComparison X).inv
    (structureSheafComparison X).hom_inv_id EN
  let eYB := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison X).hom (structureSheafComparison X).inv
    (structureSheafComparison X).hom_inv_id FN
  let eYP := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison X).hom (structureSheafComparison X).inv
    (structureSheafComparison X).hom_inv_id P
  let eXA := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison a.source.X).hom (structureSheafComparison a.source.X).inv
    (structureSheafComparison a.source.X).hom_inv_id (F.obj A')
  let eXB := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison a.source.X).hom (structureSheafComparison a.source.X).inv
    (structureSheafComparison a.source.X).hom_inv_id (F.obj B')
  let eA := fromS.mapIso eXA.symm
  let eB := fromS.mapIso eXB.symm
  let τC : ∀ (M N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor))),
      TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing X.toSchPseudofunctor) M N ≅
        M ⊗ N := fun M N =>
    (TauCeti.SheafOfModules.tensorProductIso (structureSheafCommRing X.toSchPseudofunctor) M N) ≪≫
      (M.tensorUnderlyingIso N).symm
  let τS : ∀ (M N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf RC)),
      TauCeti.SheafOfModules.tensorProduct RC M N ≅ M ⊗ N := fun M N =>
    (TauCeti.SheafOfModules.tensorProductIso RC M N) ≪≫ (M.tensorUnderlyingIso N).symm
  letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal
    (structureSheafCommRing X.toSchPseudofunctor) RC ρ
  let eP := fromS.mapIso
    (τS EA EB ≪≫
      ((eXA ≪≫ F.mapIso eYA) ⊗ᵢ (eXB ≪≫ F.mapIso eYB)) ≪≫
      Functor.Monoidal.μIso F EN FN ≪≫
      F.mapIso ((τC EN FN).symm ≪≫ eYP.symm))
  have hEA : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf RC) EA :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison a.source.X).hom MA (hM := hMA)
  have hEB : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf RC) EB :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison a.source.X).hom MB (hM := hMB)
  letI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf RC) EA := hEA
  letI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf RC) EB := hEB
  letI : TauCeti.SheafOfModules.IsInvertible (R := RS) (fromS.obj EA) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison a.source.X).inv EA (hM := hEA)
  letI : TauCeti.SheafOfModules.IsInvertible (R := RS) (fromS.obj EB) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison a.source.X).inv EB (hM := hEB)
  letI : TauCeti.SheafOfModules.IsInvertible (R := RS) (fromS.obj EP) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison a.source.X).inv EP
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct (R := RC) (M := EA) (N := EB))
  have hcompat := rationalSectionPullback_tensorRationalSection
    g a.sourceWhole.isDeligneMumford hX EN FN fPts hfPts hfPtsEq hPullDense sL sM
  let sA := rationalSectionMapIso eA pA
  let sB := rationalSectionMapIso eB pB
  have hsA : sA ≠ zeroRationalSection a.source.X (fromS.obj EA) :=
    rationalSectionMapIso_ne_zero eA pA hpA
  have hsB : sB ≠ zeroRationalSection a.source.X (fromS.obj EB) :=
    rationalSectionMapIso_ne_zero eB pB hpB
  have hsourceHall : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : a.source.X.toSchPseudofunctor.obj S), a.sourceWhole.W.objects.prop S x := by
    intro S x
    rw [a.source_is_whole]
    trivial
  have hsourceRed : ∀ (D : Scheme.{u})
      (p : StackInGroupoids.Hom (schemeStack D) a.source.X),
      IsRepresentableWith (HoldsViaSome @Etale) p → IsReduced D := by
    intro D p hp
    exact etaleChart_isReduced_of_integralClosedSubstack a.source a.sourceWhole hsourceHall p hp
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology a.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology a.sourceWhole.W.toStack
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points a.sourceWhole.W.toStack) :=
    a.sourceWhole.irreducible
  have hsourceSurj : Function.Surjective a.sourceWhole.W.pointsMap :=
    ClosedSubstack.pointsMap_surjective_of_objects_top a.sourceWhole.W a.source_is_whole
  have hsourceCont : Continuous a.sourceWhole.W.pointsMap :=
    (ClosedSubstack.pointsMap_embedding a.sourceWhole.W).continuous
  have hsourceIrr : @IrreducibleSpace (dmFiniteTypeProperStacks.points a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology a.source.X) :=
    hsourceSurj.irreducibleSpace hsourceCont
  let sP := tensorRationalSection a.sourceWhole.isDeligneMumford EA EB sA sB
  change pP = rationalSectionMapIso eP sP at hcompat
  have hsP : sP ≠ zeroRationalSection a.source.X (fromS.obj EP) :=
    tensorRationalSection_ne_zero a.sourceWhole.isDeligneMumford hsourceRed hsourceIrr
      EA EB hEA hEB sA hsA sB hsB
  have horders : ∀ D : IntegralClosedSubstack a.source,
      sectionOrder Y W a MP pP hpP D = sectionOrder Y W a MA pA hpA D +
        sectionOrder Y W a MB pB hpB D := by
    intro D
    have hPiso := sectionOrder_rationalSectionMapIso Y W a (fromS.obj EP) MP eP sP hsP D
    have hAiso := sectionOrder_rationalSectionMapIso Y W a MA (fromS.obj EA) eA pA hpA D
    have hBiso := sectionOrder_rationalSectionMapIso Y W a MB (fromS.obj EB) eB pB hpB D
    have htensor := sectionOrder_tensorRationalSection Y W a EA EB sA hsA sB hsB D
    have hPorder : sectionOrder Y W a MP pP hpP D =
        sectionOrder Y W a (fromS.obj EP) sP hsP D := by
      simpa only [← hcompat] using hPiso
    exact hPorder.trans (htensor.trans (congrArg₂ (· + ·) hAiso hBiso))
  rw [firstChernNormalizedDivisor_eq_sectionDivisor_of_eq Y W hX (tr.obj P) htrP t ht a d
      g hg fPts hfPts hfPtsEq hPullDense hMP hpP,
    firstChernNormalizedDivisor_eq_sectionDivisor_of_eq Y W hX (tr.obj EN) htrA sL hsL a d
      g hg fPts hfPts hfPtsEq hPullDense hMA hpA,
    firstChernNormalizedDivisor_eq_sectionDivisor_of_eq Y W hX (tr.obj FN) htrB sM hsM a d
      g hg fPts hfPts hfPtsEq hPullDense hMB hpB]
  ext D
  simp only [Finsupp.add_apply]
  rw [sectionDivisor_apply Y W a MP pP hpP d D,
    sectionDivisor_apply Y W a MA pA hpA d D,
    sectionDivisor_apply Y W a MB pB hpB d D, ← (Int.cast_add (R := ℚ))]
  exact_mod_cast horders D.val

/-- The normalized divisor of a tensor of rational sections is the sum of their divisors. -/
@[blueprint "normalized_tensor_section_divisor_additivity"]
theorem firstChernNormalizedDivisor_tensorRationalSection
    {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y) (hX : IsDeligneMumford W.W.toStack)
    (EN FN : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing W.W.toStack.toSchPseudofunctor)))
    [hEN : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.W.toStack.toSchPseudofunctor)) EN]
    [hFN : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.W.toStack.toSchPseudofunctor)) FN]
    (sL : rationalSection W.W.toStack ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).obj EN))
    (hsL : sL ≠ zeroRationalSection W.W.toStack _)
    (sM : rationalSection W.W.toStack ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison W.W.toStack).inv).obj FN))
    (hsM : sM ≠ zeroRationalSection W.W.toStack _)
    (ht : tensorRationalSection hX EN FN sL sM ≠ zeroRationalSection W.W.toStack _)
    (a : normalizationDatum Y W) (d : ℤ) :
    let X := W.W.toStack
    let R := structureSheafCommRing X.toSchPseudofunctor
    let tr := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv
    let P := TauCeti.SheafOfModules.tensorProduct R EN FN
    let htrP := isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv P
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct (R := R) (M := EN) (N := FN))
    firstChernNormalizedDivisor Y W hX (tr.obj P) htrP (tensorRationalSection hX EN FN sL sM) ht a d =
      firstChernNormalizedDivisor Y W hX (tr.obj EN)
        (isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv EN (hM := hEN)) sL hsL a d +
      firstChernNormalizedDivisor Y W hX (tr.obj FN)
        (isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv FN (hM := hFN)) sM hsM a d := by
  exact firstChernNormalizedDivisor_tensorRationalSection_aux Y W hX EN FN sL hsL sM hsM ht a d a.nu.left rfl

end HodgeAtoms.Stack

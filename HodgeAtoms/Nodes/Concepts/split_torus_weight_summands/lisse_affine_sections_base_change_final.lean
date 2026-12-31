module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_sections_base_change
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_sections_is_base_change
public import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
public import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.BigFppfFlatAffineSchemesOver
public import StacksFrontier.CategoryTheory.Sites.Modules.UniverseLiftCartesian
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.ChaoticComparisonCartesianCohomology

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative ChangeOfRings
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms.Stack

/-- Restriction of a quasi-coherent module on the lisse-étale chart site between affine
smooth charts is scalar extension. -/
theorem lisseAffineSectionsIsBaseChange (Z : StackInGroupoids.{u})
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (hM : M.IsQuasicoherent)
    {U V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth}
    (hU : IsAffineSchemeChart U) (hV : IsAffineSchemeChart V)
    (a : V ⟶ U)
    [IsMulCommutative ((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj (op U))]
    [IsMulCommutative ((chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.obj (op V))] :
    let O := (chartStructureSheaf Z.toSchPseudofunctor @Smooth)
    letI : Algebra (O.obj.obj (op U)) (O.obj.obj (op V)) := (O.obj.map a.op).hom.toAlgebra
    letI : Module (O.obj.obj (op U)) (M.val.obj (op V)) := Module.compHom _ (O.obj.map a.op).hom
    ∀ [IsScalarTower (O.obj.obj (op U)) (O.obj.obj (op V)) (M.val.obj (op V))],
      IsBaseChange (O.obj.obj (op V))
        (show M.val.obj (op U) →ₗ[O.obj.obj (op U)] M.val.obj (op V) from
          (M.val.map a.op).hom) := by
  intro Ocomm instTower
  letI : Algebra (Ocomm.obj.obj (op U)) (Ocomm.obj.obj (op V)) := (Ocomm.obj.map a.op).hom.toAlgebra
  letI : Module (Ocomm.obj.obj (op U)) (M.val.obj (op V)) := Module.compHom _ (Ocomm.obj.map a.op).hom
  let J := chartTopology Z
  let K := chartEtaleTopology Z.toSchPseudofunctor @Smooth
  let G := affineChartInclusion Z
  let X : AffineSchemeChart Z := ⟨U, hU⟩
  let Y : AffineSchemeChart Z := ⟨V, hV⟩
  let aC : Y ⟶ X := Functor.preimage (affineChartInclusion Z) (X := Y) (Y := X) a
  let R0 : Sheaf J RingCat.{u} :=
    ⟨Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat,
      affineRingSheaf_isSheaf Z⟩
  have hMqc : Stacks.SheafOfModules.IsQuasicoherentOnSite M :=
    Stacks.SheafOfModules.isQuasicoherentOnSite_of_isQuasicoherent M
  let S : Sheaf J RingCat.{u + 1} :=
    (G.sheafPushforwardContinuous RingCat.{u + 1} J K).obj Ocomm
  let P : SheafOfModules.{u + 1} S :=
    (SheafOfModules.pushforward (F := G) (S := S) (R := Ocomm) (𝟙 S)).obj M
  have hP : Stacks.SheafOfModules.IsQuasicoherentOnSite P := by
    haveI : ∀ (X0 : AffineSchemeChart Z),
        (Over.post (X := X0) G).IsDenseSubsite (J.over X0) (K.over (G.obj X0)) :=
      fun X0 => Stacks.Sites.overPost_isDenseSubsite G X0
    exact Stacks.SheafOfModules.isQuasicoherentOnSite_restriction
      (C := AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth)
      (D := AffineSchemeChart Z) (J := K) (K := J) G Ocomm M hMqc
  haveI hCommO : Stacks.TerminalBaseChange.CommSections Ocomm.obj := by
    haveI : Stacks.TerminalBaseChange.CommSections (chartBigRingSheaf Z).obj :=
      chartBigRingSheaf_commSections Z
    refine ⟨fun U0 x y => ?_⟩
    let e : Ocomm.obj.obj U0 ≃+* (chartBigRingSheaf Z).obj.obj U0 :=
      (((sheafToPresheaf K RingCat.{u + 1}).mapIso (chartBigRingSheafIso Z)).app U0).symm.ringCatIsoToRingEquiv
    apply e.injective
    rw [e.map_mul, e.map_mul]
    exact mul_comm (e x) (e y)
  haveI hCommS : Stacks.TerminalBaseChange.CommSections S.obj := by
    constructor
    intro U0 x y
    change x * y = y * x
    -- S is pushforward of Ocomm along G, so its sections are sections of Ocomm
    exact hCommO.mul_comm (G.op.obj U0) x y
  let eBigO : ∀ U0 : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth,
      (chartBigRingSheaf Z).obj.obj (op U0) ≃+* Ocomm.obj.obj (op U0) := fun U0 =>
    (((sheafToPresheaf K RingCat.{u + 1}).mapIso (chartBigRingSheafIso Z)).app (op U0)).ringCatIsoToRingEquiv
  let eLiftO : ∀ X0 : AffineSchemeChart Z,
      (chartLiftedRingSheaf Z).obj.obj (op X0) ≃+* S.obj.obj (op X0) := fun X0 =>
    (ringEquivLift Z (op X0)).symm.trans
      ((ringEquivRestr Z (op X0)).symm.trans
        ((chartRestrictedRingsBigEquiv Z X0).trans (eBigO X0.1)))
  let eS : ∀ Y0 : (AffineSchemeChart Z)ᵒᵖ,
      R0.obj.obj Y0 ≃+* S.obj.obj Y0 := fun Y0 =>
    (ringEquiv Z Y0).trans (eLiftO (unop Y0))
  have hBigO_nat : ∀ {U0 V0 : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth}
      (g : op U0 ⟶ op V0) (r : (chartBigRingSheaf Z).obj.obj (op U0)),
      eBigO V0 (((chartBigRingSheaf Z).obj.map g).hom r) =
        (Ocomm.obj.map g).hom (eBigO U0 r) := by
    intro U0 V0 g r
    let eIso := (sheafToPresheaf K RingCat.{u + 1}).mapIso (chartBigRingSheafIso Z)
    have h := eIso.hom.naturality g
    exact congrArg (fun (k : (chartBigRingSheaf Z).obj.obj (op U0) ⟶ Ocomm.obj.obj (op V0)) => k.hom r) h
  have hLift_symm_nat : ∀ {X0 Y0 : AffineSchemeChart Z} (a0 : Y0 ⟶ X0)
      (x : (chartLiftedRingSheaf Z).obj.obj (op X0)),
      (ringEquivLift Z (op Y0)).symm (((chartLiftedRingSheaf Z).obj.map a0.op).hom x) =
        ((chartRestrictedRingSheaf Z).obj.map a0.op).hom
          ((ringEquivLift Z (op X0)).symm x) := by
    intro X0 Y0 a0 x
    apply (ringEquivLift Z (op Y0)).injective
    rw [RingEquiv.apply_symm_apply]
    simpa using (ringEquivLift_naturality Z (Y := op X0) (Y' := op Y0) (f := a0.op)
      ((ringEquivLift Z (op X0)).symm x)).symm
  have hRestr_symm_nat : ∀ {X0 Y0 : AffineSchemeChart Z} (a0 : Y0 ⟶ X0)
      (x : (chartRestrictedRingSheaf Z).obj.obj (op X0)),
      (ringEquivRestr Z (op Y0)).symm (((chartRestrictedRingSheaf Z).obj.map a0.op).hom x) =
        ((chartRestrictedRings Z ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1}).map a0.op).hom
          ((ringEquivRestr Z (op X0)).symm x) := by
    intro X0 Y0 a0 x
    apply (ringEquivRestr Z (op Y0)).injective
    rw [RingEquiv.apply_symm_apply]
    simpa using (ringEquivRestr_naturality Z (Y := op X0) (Y' := op Y0) (f := a0.op)
      ((ringEquivRestr Z (op X0)).symm x)).symm
  have hLiftO_nat : ∀ {X0 Y0 : AffineSchemeChart Z} (a0 : Y0 ⟶ X0)
      (r : (chartLiftedRingSheaf Z).obj.obj (op X0)),
      eLiftO Y0 (((chartLiftedRingSheaf Z).obj.map a0.op).hom r) =
        (S.obj.map a0.op).hom (eLiftO X0 r) := by
    intro X0 Y0 a0 r
    change eBigO Y0.1 (chartRestrictedRingsBigEquiv Z Y0
      ((ringEquivRestr Z (op Y0)).symm
        ((ringEquivLift Z (op Y0)).symm (((chartLiftedRingSheaf Z).obj.map a0.op).hom r)))) =
      (S.obj.map a0.op).hom
        (eBigO X0.1 (chartRestrictedRingsBigEquiv Z X0
          ((ringEquivRestr Z (op X0)).symm ((ringEquivLift Z (op X0)).symm r))))
    rw [hLift_symm_nat (X0 := X0) (Y0 := Y0) a0 r]
    rw [hRestr_symm_nat (X0 := X0) (Y0 := Y0) a0 ((ringEquivLift Z (op X0)).symm r)]
    rw [chartRestrictedRingsBigEquiv_naturality Z a0
      ((ringEquivRestr Z (op X0)).symm ((ringEquivLift Z (op X0)).symm r))]
    have hnat := hBigO_nat (U0 := X0.1) (V0 := Y0.1) (g := ((affineChartInclusion Z).map a0).op)
      (r := chartRestrictedRingsBigEquiv Z X0
        ((ringEquivRestr Z (op X0)).symm ((ringEquivLift Z (op X0)).symm r)))
    have hSmap : (S.obj.map a0.op).hom =
        (Ocomm.obj.map ((affineChartInclusion Z).map a0).op).hom := rfl
    rw [hSmap, hnat]
    rfl
  have hS_nat : ∀ {Y1 Y2 : (AffineSchemeChart Z)ᵒᵖ} (f : Y1 ⟶ Y2) (r : R0.obj.obj Y1),
      eS Y2 (((R0.obj.map f).hom) r) = (S.obj.map f).hom (eS Y1 r) := by
    intro Y1 Y2 f r
    rcases Y1 with ⟨X0⟩
    rcases Y2 with ⟨Y0⟩
    let a0 : Y0 ⟶ X0 := f.unop
    have hf : f = a0.op := rfl
    rw [hf]
    dsimp only [eS]
    simp only [RingEquiv.trans_apply]
    rw [ringEquiv_naturality Z a0.op r]
    rw [← hLiftO_nat (X0 := X0) (Y0 := Y0) a0 (ringEquiv Z (op X0) r)]
  let T : Stacks.UniverseLift.RingTransport
      (CategoryTheory.Equivalence.refl : AffineSchemeChart Z ≌ AffineSchemeChart Z)
      S.obj R0.obj :=
    { iso := eS
      naturality := fun {Y1 Y2} f x => hS_nat f x }
  let P0 : SheafOfModules.{u + 1} R0 := T.sheafFunctor.obj P
  have hP0 : Stacks.SheafOfModules.IsQuasicoherentOnSite P0 := by
    exact Stacks.SheafOfModules.CoefficientChange.isQuasicoherentOnSite_restrictCoefficients.{u + 1, u, u + 1, u + 1, u + 1}
      (R := S) (S := R0) (e := eS) (he := hS_nat) P hP
  let L := affineChartSchemeFunctor Z
  letI : ∀ X0 : AffineSchemeChart Z, IsAffine (L.obj X0) := fun X0 => chartScheme_isAffine X0
  letI : (affineChartEtale Z).IsStableUnderBaseChange := affineChartEtale_isStableUnderBaseChange Z
  have hflat : ∀ ⦃X0 Y0 : AffineSchemeChart Z⦄ (f : X0 ⟶ Y0),
      affineChartEtale Z f → Flat (L.map f) := by
    intro X0 Y0 f hf
    exact affineChartEtale_flat Z f hf
  have hcartP0 : Stacks.ModulesOnACategory.ChaoticComparison.IsCartesianPresheaf P0.val := by
    rw [Stacks.ModulesOnACategory.ChaoticComparison.isCartesianPresheaf_iff_isIso_restrictionBaseChange.{u + 1, u + 1, u + 1, u}
      (R := Stacks.FlatAffineSite.rings L) (M := P0.val)]
    intro Xop Yop f
    let fC : unop Yop ⟶ unop Xop := f.unop
    change IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u, u + 1}
      (R := Stacks.FlatAffineSite.rings L) P0.val fC.op)
    exact Stacks.FlatAffineSite.isIso_restrictionBaseChange_of_isQuasicoherentOnSite.{u + 1, u + 1, u, u + 1, u + 1}
      (L := L) (Q := affineChartEtale Z) (J := J)
      (affineRingSheaf_isSheaf Z) hflat
      (affineChartEtale_preservesPullbacks Z)
      (affineChartEtale_hasCoverRefinements Z) (affineChartEtale_coversAreCovering Z)
      P0 hP0 fC
  have hcartP : Stacks.ModulesOnACategory.ChaoticComparison.IsCartesianPresheaf P.val := by
    have h := (T.isCartesianPresheaf_functor_obj_iff.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1, u} P.val).mp ?_
    · exact h
    · change Stacks.ModulesOnACategory.ChaoticComparison.IsCartesianPresheaf P0.val
      exact hcartP0
  have hIsoP : IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, u + 1}
      (R := Stacks.TerminalBaseChange.commPresheaf S.obj) P.val aC.op) := by
    have hiff := Stacks.ModulesOnACategory.ChaoticComparison.isCartesianPresheaf_iff_isIso_restrictionBaseChange.{u + 1, u + 1, u + 1, u + 1}
      (R := Stacks.TerminalBaseChange.commPresheaf S.obj) (M := P.val)
    exact hiff.mp hcartP aC.op
  have hIsoM : IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, u + 1}
      (R := Stacks.TerminalBaseChange.commPresheaf Ocomm.obj) M.val a.op) := by
    have hmap : G.op.map aC.op = a.op := by
      exact congrArg Quiver.Hom.op (Functor.map_preimage G (X := Y) (Y := X) a)
    rw [← hmap]
    exact hIsoP
  let eLin : TensorProduct (Ocomm.obj.obj (op U)) (Ocomm.obj.obj (op V)) (M.val.obj (op U)) ≃ₗ[Ocomm.obj.obj (op V)] M.val.obj (op V) :=
    CategoryTheory.Iso.toLinearEquiv (asIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, u + 1}
      (R := Stacks.TerminalBaseChange.commPresheaf Ocomm.obj) M.val a.op))
  refine IsBaseChange.of_equiv eLin ?_
  intro x
  let z : TensorProduct (Ocomm.obj.obj (op U)) (Ocomm.obj.obj (op V)) (M.val.obj (op U)) :=
    TensorProduct.tmul (Ocomm.obj.obj (op U)) (1 : Ocomm.obj.obj (op V)) x
  have hlin : eLin z =
      (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, u + 1}
        (R := Stacks.TerminalBaseChange.commPresheaf Ocomm.obj) M.val a.op) z := rfl
  rw [hlin]
  exact (Stacks.PresheafOfModules.restrictionBaseChange_one_tmul.{u + 1, u + 1, u + 1, u + 1}
    (R := Stacks.TerminalBaseChange.commPresheaf Ocomm.obj) M.val a.op x)

end HodgeAtoms.Stack

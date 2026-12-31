module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.conormal_transport.normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The cotangent complex of a locally surjective map of sheaves of rings with
square-zero kernel has no cohomology in degrees greater than `-1`. -/
theorem cotangentSquareZeroQuotient_isLE_neg_one
    {C : Type (u + 1)} [SmallCategory C] {τ : GrothendieckTopology C}
    [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify τ AddCommGrpCat.{u + 1}]
    [τ.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A B : Sheaf τ CommRingCat.{u + 1}} (φ : A ⟶ B)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    (surj : Sheaf.IsLocallySurjective φ) (sq : cotangentStructureKernelSquareZero φ) :
    (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1) := by
  let L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B)) :=
    DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)
  let t : Triangulated.TStructure (DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))) :=
    DerivedCategory.TStructure.t
  let Tri := (t.triangleLTGE (-1)).obj L
  have hTri := t.triangleLTGE_distinguished (-1) L
  have h1 : t.IsLE Tri.obj₁ (-2) := t.isLE_truncLT_obj L (-1) (-2) (by omega)
  have h1' : t.IsLE Tri.obj₁ (-1) := t.isLE_of_le Tri.obj₁ (-2) (-1) (by omega)
  let e1 := cotangentSquareZeroQuotientTruncation φ surj sq
  let e2 := ((DerivedCategory.singleFunctors
      (SheafOfModules.{u + 1} (ringCatSheaf B))).shiftIso 1 (-1) 0 (by simp)).hom.app
    (cotangentKernelInQuotientRing.{u + 1} φ)
  have h3 : t.IsLE Tri.obj₃ (-1) :=
    t.isLE_of_iso (e1 ≪≫ asIso e2).symm (-1)
  exact t.isLE₂ Tri hTri (-1) h1' h3

/-- Every section of the quotient-ring conormal kernel is the image of a section
of the source-ring kernel, whose underlying ideal function is the unique
embedding of the quotient kernel into the source structure sheaf. -/
theorem exists_cotangentKernelInSourceRing_lift
    {C : Type (u + 1)} [SmallCategory C] {τ : GrothendieckTopology C}
    [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify τ AddCommGrpCat.{u + 1}]
    [τ.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A B : Sheaf τ CommRingCat.{u + 1}} (φ : A ⟶ B)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    (surj : Sheaf.IsLocallySurjective φ) (sq : cotangentStructureKernelSquareZero φ)
    (V : C) (x : (cotangentKernelInQuotientRing.{u + 1} φ).val.obj (op V)) :
    let ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} τ).inv.app (ringCatSheaf B)
    letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ).IsRightAdjoint := by
      letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
        PresheafOfModules.instIsRightAdjointPushforward _
      exact SheafOfModules.instIsRightAdjointPushforward _
    let m := (cotangentSquareZeroKernel_existsUnique φ surj sq).exists.choose
    ∃ s : (cotangentKernelInSourceRing.{u + 1} φ).val.obj (op V),
      ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 C) ψ).unit.app
          (cotangentKernelInSourceRing.{u + 1} φ)).val.app (op V) s = x ∧
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)).val.app (op V) s =
        (m.val.app (op V)).hom x := by
  dsimp only
  let ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} τ).inv.app (ringCatSheaf B)
  letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ).IsRightAdjoint := by
    letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    exact SheafOfModules.instIsRightAdjointPushforward _
  let m := (cotangentSquareZeroKernel_existsUnique φ surj sq).exists.choose
  let u := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ
  have hm := (cotangentSquareZeroKernel_existsUnique φ surj sq).exists.choose_spec
  have hmv : m ≫ u = 0 := by
    ext W s
    have h1 : u.val.app W (m.val.app W s) = 0 := by
      rw [show u.val.app W (m.val.app W s) = φ.hom.app W (m.val.app W s) from rfl]
      exact (hm.2.2.1 W.unop _).mpr ⟨s, rfl⟩
    exact h1
  let s := (kernel.lift u m hmv).val.app (op V) x
  refine ⟨s, ?_, ?_⟩
  · apply hm.2.1 V
    rw [hm.1 V s]
    exact congrArg (fun f => f.val.app (op V) x) (kernel.lift_ι u m hmv)
  · exact congrArg (fun f => f.val.app (op V) x) (kernel.lift_ι u m hmv)

/-- For a square-zero quotient of ring sheaves, every section of the source kernel
has a conormal cycle whose class is sent by the conormal truncation to its image
in the quotient-ring kernel, compatibly with the identification of the degree
`-1` homology of the cotangent complex with the quotient kernel. -/
theorem exists_cycle_cotangentSquareZeroQuotientTruncation
    {C : Type (u + 1)} [SmallCategory C] {τ : GrothendieckTopology C}
    [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify τ AddCommGrpCat.{u + 1}]
    [τ.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A B : Sheaf τ CommRingCat.{u + 1}} (φ : A ⟶ B)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    (surj : Sheaf.IsLocallySurjective φ) (sq : cotangentStructureKernelSquareZero φ)
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1))
    (V : C) (s : (cotangentKernelInSourceRing.{u + 1} φ).val.obj (op V)) :
    let K := cotangentCochainComplexOfSheafMap.{u + 1} φ
    let Q := cotangentKernelInQuotientRing.{u + 1} φ
    let L := DerivedCategory.Q.obj K
    let ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} τ).inv.app (ringCatSheaf B)
    letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ).IsRightAdjoint := by
      letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
        PresheafOfModules.instIsRightAdjointPushforward _
      exact SheafOfModules.instIsRightAdjointPushforward _
    let qi : L ⟶ (DerivedCategory.singleFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf B)) (-1)).obj Q :=
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app L ≫
        (cotangentSquareZeroQuotientTruncation φ surj sq).hom ≫
        ((DerivedCategory.singleFunctors
          (SheafOfModules.{u + 1} (ringCatSheaf B))).shiftIso 1 (-1) 0 (by simp)).hom.app Q
    let θ := homologyToSingleAddEquiv L (-1) hK Q qi
    let HFi := (DerivedCategory.homologyFunctorFactors
      (SheafOfModules.{u + 1} (ringCatSheaf B)) (-1)).app K
    ∃ z : (K.cycles (-1)).val.obj (op V),
      (K.iCycles (-1)).val.app (op V) z =
        cotangentConormalCycleValue φ V
          ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)).val.app (op V) s) ∧
      (θ.val.app (op V)).hom (((K.homologyπ (-1) ≫ HFi.inv).val.app (op V)) z) =
        ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 C) ψ).unit.app
          (cotangentKernelInSourceRing.{u + 1} φ)).val.app (op V) s := by
  dsimp only
  let K := cotangentCochainComplexOfSheafMap.{u + 1} φ
  let Q := cotangentKernelInQuotientRing.{u + 1} φ
  let L := DerivedCategory.Q.obj K
  let ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} τ).inv.app (ringCatSheaf B)
  letI : (SheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ).IsRightAdjoint := by
    letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    exact SheafOfModules.instIsRightAdjointPushforward _
  let qi : L ⟶ (DerivedCategory.singleFunctor
      (SheafOfModules.{u + 1} (ringCatSheaf B)) (-1)).obj Q :=
    (DerivedCategory.TStructure.t.truncGEπ (-1)).app L ≫
      (cotangentSquareZeroQuotientTruncation φ surj sq).hom ≫
      ((DerivedCategory.singleFunctors
        (SheafOfModules.{u + 1} (ringCatSheaf B))).shiftIso 1 (-1) 0 (by simp)).hom.app Q
  let θ := homologyToSingleAddEquiv L (-1) hK Q qi
  let HFi := (DerivedCategory.homologyFunctorFactors
    (SheafOfModules.{u + 1} (ringCatSheaf B)) (-1)).app K
  have hnorm := cotangentSquareZeroQuotientTruncation_isCotangentConormalTruncation φ surj sq
  obtain ⟨z, hz, hzval⟩ :=
    isCotangentConormalTruncation.exists_homology_value (φ := φ) hnorm V s
  refine ⟨z, hz, ?_⟩
  have hθ_def : θ = (DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf B)) (-1)).map qi ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso
        (SheafOfModules.{u + 1} (ringCatSheaf B)) (-1)).hom.app Q := by
    simp only [θ, homologyToSingleAddEquiv_apply]
  have hcomp : (θ.val.app (op V)).hom (((K.homologyπ (-1) ≫ HFi.inv).val.app (op V)) z) =
      ((K.homologyπ (-1) ≫ HFi.inv ≫ θ).val.app (op V)).hom z := by
    simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [hcomp, hθ_def]
  have hval := hzval
  simp only [homologyToSingleAddEquiv_apply, qi, HFi, K, L, Q] at hval
  simp only [qi, HFi, K, L, Q]
  exact hval

end HodgeAtoms.Stack

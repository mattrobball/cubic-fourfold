module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

/-!
# The signed map from the dual two-term complex to the derived dual
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

/-- For a map `d : M ⟶ G` of sheaves of modules on a ringed site and a map of ringed topoi `vU`, a map
`θ` from the complex of the dual of `d`, in degrees zero and one, to the derived dual of the pullback
of the two-term complex of the direct image of `d`, in degrees minus one and zero, is the signed dual
map when it is the composite of the identification with the termwise dual of the complex of `d`,
which is the identity in degree zero and minus the identity in degree one, the evaluation map to
the derived dual and the dual of the counit. -/
def isSignedTwoTermDualMap
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (vU : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G) :
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let dEt := (Sheaf.moduleDirectImage vU).map dFl
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt))
    let dualArrow := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)).map dFl.op)
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let RHom : (DerivedCategory.{w} FlU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).op ⋙ RHom
    ∀ (_θ : dual ⟶ Dslice.obj (op conormal)), Prop := by
  intro EtU FlU dEt conormal dualArrow dual RHom Dslice θ
  letI := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (R.over U) (T.over V) vU).choose
  let Pet := (cochainDoubleFunctor EtU (-1)).obj (Arrow.mk dEt)
  let Pfl := (cochainDoubleFunctor FlU (-1)).obj (Arrow.mk dFl)
  let dualFun : FlUᵒᵖ ⥤ FlU := (MonoidalClosed.internalHom.flip).obj (𝟙_ FlU)
  let dualComplex := (cochainDoubleFunctor FlU 0).obj dualArrow
  let counit := Sheaf.modulePullbackDirectImageCounit (R.over U) (T.over V) vU
  let pull := Sheaf.modulePullback (R.over U) (T.over V) vU
  let hrel : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let hrel0 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  let i0 := HomologicalComplex.doubleXIso₀ dFl hrel
  let i1 := HomologicalComplex.doubleXIso₁ dFl hrel (by decide)
  exact ∃ (dualIso : (sheafCochainDual (T.over V)).obj (op Pfl) ≅ dualComplex)
    (counitChain : (pull.mapHomologicalComplex (ComplexShape.up ℤ)).obj Pet ⟶ Pfl)
    (evalToRHom : DerivedCategory.Q.obj ((sheafCochainDual (T.over V)).obj (op Pfl)) ⟶
      RHom.obj (op (DerivedCategory.Q.obj Pfl))),
    (dualIso.hom.f 0 =
        (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 0).hom ≫
          dualFun.map i1.inv.op ≫
          (HomologicalComplex.doubleXIso₀ dualArrow.hom hrel0).inv) ∧
    (dualIso.hom.f 1 =
        -((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1).hom ≫
          dualFun.map i0.inv.op ≫
          (HomologicalComplex.doubleXIso₁ dualArrow.hom hrel0 (by decide)).inv)) ∧
    pull.map (HomologicalComplex.doubleXIso₀ dEt hrel).inv ≫ counitChain.f (-1) ≫
      (HomologicalComplex.doubleXIso₀ dFl hrel).hom = counit.app M ∧
    pull.map (HomologicalComplex.doubleXIso₁ dEt hrel (by decide)).inv ≫ counitChain.f 0 ≫
      (HomologicalComplex.doubleXIso₁ dFl hrel (by decide)).hom = counit.app G ∧
    isDerivedCochainDualEvaluation (T.over V) Pfl evalToRHom ∧
    let counitDerived : (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vU).obj conormal ⟶
        DerivedCategory.Q.obj Pfl :=
      (Sheaf.ringedToposPullbackCochainComparison (R.over U) (T.over V) vU).app Pet ≫
        DerivedCategory.Q.map counitChain
    θ = DerivedCategory.Q.map dualIso.inv ≫ evalToRHom ≫ RHom.map counitDerived.op

end HodgeAtoms.Stack

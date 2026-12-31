module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.conormal.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual_descent.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma
public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans ZeroObject

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Compute a chart section from the restricted descent followed by the
intrinsic conormal map, with the global dual identification at the end. -/
theorem markedSectionDescent
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type w)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    (L : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))
    {M G : SheafOfModules.{w} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    {L' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (d : L' ⟶ L)
    (D₁ : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))) :
    letI := derived_monoidal_structure T
    let F := Sheaf.ringedToposTotalLeftPullback R T v
    let c := derivedSheafMonoidalClosedData T
    let c' := (derivedSheafMonoidalClosed T).some
    let j := monoidalClosedIhomFlipUnitIsoChange c c'
    ∀ hD : D₁ = F.op ⋙ (@MonoidalClosed.internalHom _ _ _ c).flip.obj (𝟙_ _),
    let Q := D₁.obj (op L')
    ∀ (z : SheafOfModules.dual M ⟶ (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).obj
      ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf T)) 1).obj Q)),
    let FlU := SheafOfModules.{w} (ringCatSheaf (T.over V))
    let EtU := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R)) (C₂ := EtU)
    let dEt := (Sheaf.moduleDirectImage vSlice).map dFl
    let LU := restrictEt.obj L
    ∀ chart : NormalChartTransitivityData dEt LU,
    markedSignedSectionMap U V R T v rEt rFl vSlice square restrictionEt restrictionFl
      L dFl (D₁.map d.op) z chart →
    let D₀ := MonoidalClosed.internalHom.flip.obj (𝟙_ FlU)
    let dr := Sheaf.moduleDirectImage.{w} vSlice
    let d' : M ⟶ (0 : FlU) := 0
    let dualArrow := Arrow.mk (D₀.map d'.op)
    let H := DerivedCategory.homologyFunctor FlU 1
    letI : dr.Additive := (Sheaf.modulePullbackDirectImageAdjunction _ _ vSlice).right_adjoint_additive
    let e := DerivedCategory.Q.mapIso (markedDoubleProjection (dr.map d') (dr.map_isZero (isZero_zero FlU))).choose ≪≫
    (DerivedCategory.singleFunctorIsoCompQ EtU (-1)).symm.app (dr.obj M) ≪≫
    ((DerivedCategory.singleFunctors EtU).shiftIso 1 (-1) 0 (by simp)).symm.app (dr.obj M)
    let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor EtU (-1)).obj (Arrow.mk (dr.map d')))
    let χ := (chart.etaleIso.hom ≫ chart.immersionMap ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app chart.LUP ≫ chart.conormalTruncIso.hom) ≫ e.inv
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let sliceModules : SheafOfModules.{w} (ringCatSheaf T) ⥤ FlU :=
      SheafOfModules.overFunctor.{w} (ringCatSheaf T) V
    let restrictFl := sliceModules.mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T)) (C₂ := FlU)
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} EtU)ᵒᵖ ⥤ DerivedCategory.{w} FlU :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let dual := DerivedCategory.Q.obj ((cochainDoubleFunctor FlU 0).obj dualArrow)
    ∃ (r : Dslice.obj (op (restrictEt.obj L')) ≅ restrictFl.obj (Dglobal.obj (op L')))
      (θ : dual ⟶ Dslice.obj (op conormal)),
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L' r ∧
      isSignedTwoTermDualMap U V R T vSlice d' θ ∧
      z = (derivedCycleClass ((cochainDoubleFunctor FlU 0).obj dualArrow)
            (doubleInclusion dualArrow) (doubleInclusion_d dualArrow) ≫
          H.map (θ ≫ Dslice.map (restrictEt.map d ≫ χ).op)) ≫
          H.map (r.hom ≫ restrictFl.map (j.inv.app (op (F.obj L')) ≫ (eqToIso hD).inv.app (op L'))) ≫
          (sliceModules.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q := by
  intro F c c' j hD
  subst D₁
  intro Q z FlU EtU restrictEt dEt LU chart h D₀ dr d' dualArrow H e conormal χ
    sliceModules restrictFl Dglobal Dslice dual
  obtain ⟨r,θ,hr,hθ,m,hz,hm⟩ := markedConormalSection U V R T v rEt rFl vSlice square
    restrictionEt restrictionFl L dFl _ z chart h
  obtain ⟨r',hr',he⟩ := markedDualDescent U V R T v rEt rFl vSlice square
    restrictionEt restrictionFl d r hr
  refine ⟨r',θ,hr',hθ,?_⟩
  letI := derived_monoidal_structure T
  let D₂ := (@MonoidalClosed.internalHom _ _ _ c).flip.obj (𝟙_ _)
  have heq : m = D₂.map (F.map d).op := eq_of_heq hm
  rw [heq] at hz
  change z = (derivedCycleClass ((cochainDoubleFunctor FlU 0).obj dualArrow)
      (doubleInclusion dualArrow) (doubleInclusion_d dualArrow) ≫
      H.map (θ ≫ Dslice.map χ.op ≫ r.hom)) ≫
      H.map (restrictFl.map (j.inv.app (op (F.obj L)) ≫ D₂.map (F.map d).op)) ≫
      (sliceModules.mapDerivedCategoryCompHomologyFunctorIso 1).hom.app Q at hz
  rw [hz]
  simp only [eqToIso_refl, Iso.refl_inv, NatTrans.id_app, Category.comp_id, op_comp,
    Dslice.map_comp, H.map_comp, Category.assoc]
  have hh := congrArg (fun a => H.map a) he
  simp only [H.map_comp] at hh
  erw [reassoc_of% hh]
  rfl

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.boundary_sum

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.class_cycle
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.double_comparisons
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.double_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.slice_forget
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
section

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E

set_option quotPrecheck false in
local notation "dual(" h ", " E ")" => (SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
  ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op E))


universe u' v' u₁ v₁

set_option backward.isDefEq.respectTransparency false in
/-- For a double of vector bundles with its canonical comparison isomorphisms, equality of the marked Picard classes
is equivalent to a local boundary equation for the frame evaluation. -/
theorem chartPicardClass_of_double (hX : IsDeligneMumford Xₛ)
    {A L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))}
    (P₀ : GlobalTwoTermPresentation Xₛ hX A) (φ : A ⟶ L)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
    (α : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, L))
    (hrepr : IsChosenRepresentativeMap F hF hStk site hX L Krep α)
    (α' : Pic(hX, L) ⟶ Pic(hX, A))
    (hpic : IsDerivedDualPicardMap F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) A L φ α')
    (hPicA : IsPicardStackOf dual(hX, A) Pic(hX, A)) :
    let R := Rₑ
    let T := R𝒻
    let J := etaleTopology (Xₛ).toSchPseudofunctor
    let K := J𝒻
    let v : Sheaf.RingedToposMorphism R T := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    letI _add : (Sheaf.modulePullback R T v).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
    let P : CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P₀.differential (by decide)
    let e : DerivedCategory.Q.obj P ⟶ A := P₀.iso.hom
    ∀ (U : AlgebraicSpaceEtaleObject (Xₛ).toSchPseudofunctor) (V : AsSmall.{1} F.CoGrothendieck)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over V, HasWeakSheafify ((K.over V).over W) (Type 1)]
    [∀ W : Over V, ((K.over V).over W).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (T.over V)))]
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{1} (ringCatSheaf T) V).Additive]
    [(Sheaf.modulePullback (R.over U) (T.over V) vSlice).Additive]
    [(Sheaf.modulePullback R (R.over U) rEt).Additive]
    [(Sheaf.modulePullback T (T.over V) rFl).Additive]
    {M G : SheafOfModules.{1} (ringCatSheaf (T.over V))} (dFl : M ⟶ G)
    {G' : SheafOfModules.{1} (ringCatSheaf (T.over V))} {d' : M ⟶ G'} (s : Arrow.mk dFl ⟶ Arrow.mk d') (_ : s.left = 𝟙 M)
    (sEt : Arrow.mk ((Sheaf.moduleDirectImage vSlice).map dFl) ⟶ Arrow.mk ((Sheaf.moduleDirectImage vSlice).map d'))
    (_ : sEt.left = (Sheaf.moduleDirectImage vSlice).map s.left)
    (_ : sEt.right = (Sheaf.moduleDirectImage vSlice).map s.right)
    [HasSheafify (K.over V) AddCommGrpCat.{1}]
    (eEt : rEt.geometric.L ≅ J.overPullback (Type 1) U)
    (eFl : rFl.geometric.L ≅ K.overPullback (Type 1) V)
    (_ : isNormalizedSliceRestriction R U rEt eEt restrictionEt)
    (_ : isNormalizedSliceRestriction T V rFl eFl restrictionFl),
    let overEt := SheafOfModules.overFunctor.{1} (ringCatSheaf R) U
    let restrictEt := overEt.mapDerivedCategory
      (C₁ := SheafOfModules.{1} (ringCatSheaf R))
      (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over U)))
    let PU := (overEt.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
    let Pet := (cochainDoubleFunctor (SheafOfModules.{1} (ringCatSheaf (R.over U))) (-1)).obj
      (Arrow.mk ((Sheaf.moduleDirectImage vSlice).map d'))
    let dualArrow : Arrow (SheafOfModules.{1} (ringCatSheaf (T.over V))) :=
      Arrow.mk ((MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{1} (ringCatSheaf (T.over V))))).map dFl.op)
    let forget : SheafOfModules.{1} (ringCatSheaf (T.over V)) ⥤ Sheaf (K.over V) AddCommGrpCat.{1} :=
      SheafOfModules.toSheaf (ringCatSheaf (T.over V))
    let forgetGlobal : SheafOfModules.{1} (ringCatSheaf T) ⥤ Sheaf K AddCommGrpCat.{1} :=
      SheafOfModules.toSheaf (ringCatSheaf T)
    let additiveComplex := (forgetGlobal.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let PicRestriction := (Over.forget V).op.toPseudofunctor.comp
      (picardStackOfComplex K additiveComplex)
    let ad := forget.mapArrow.obj dualArrow
    let dualR := MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{1} (ringCatSheaf R)))
    ∀ (restrictedLinear : StructureSheafLinearPicardStack (K.over V) (T.over V) PicRestriction)
      (comparison : abelianQuotientStack (K.over V) ad.left ad.right ad.hom ⟶ PicRestriction)
      (chart : NormalChartTransitivityData ((Sheaf.moduleDirectImage vSlice).map dFl)
        (restrictEt.obj L))
      (_ : normalChartPicardRoof U V R T v rEt rFl vSlice square restrictionEt restrictionFl L Krep
        dFl dualArrow restrictedLinear comparison chart)
        (f : PU ⟶ Pet)
          (_ : (overEt.mapDerivedCategoryFactors
              (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over U)))).hom.app P ≫
                DerivedCategory.Q.map f = restrictEt.map (e ≫ φ) ≫ chart.conormalMap ≫
                  (@DerivedCategory.Q (SheafOfModules.{1} (ringCatSheaf (R.over U)))
                    (@SheafOfModules.instCategory.{1,1,1,1} _ _ _ ((ringCatSheaf R).over U))
                    (SheafOfModules.instAbelian.{1,1,1,1} (ringCatSheaf (R.over U)))
                    (inferInstance : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (R.over U))))).map ((cochainDoubleFunctor
                    (SheafOfModules.{1} (ringCatSheaf (R.over U))) (-1)).map sEt))
        (g : overEt.obj (P.X (-1)) ⟶ (Sheaf.moduleDirectImage vSlice).obj M)
        (_ : f.f (-1) ≫ (HomologicalComplex.doubleXIso₀ ((Sheaf.moduleDirectImage vSlice).map d')
          (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom = g)
        {Us : Scheme.{0}} {A₀ C₀ : Over Us} [GrpObj A₀] [ModObj A₀ C₀] {δ₀ : A₀ ⟶ C₀} {tests : Over V ⥤ Over Us}
        {Kc : Type u₁} [Category.{v₁} Kc] {geometry : Kc ⥤ (quotientSlice A₀ C₀).CoGrothendieck}
        {picard : Kc ⥤ (abelianQuotientStack (K.over V) ad.left ad.right ad.hom).CoGrothendieck}
        (pointModel : NormalQuotientPointModel.{0, 1} δ₀ ad.hom tests geometry picard)
        {Zc : Type u'} [Category.{v'} Zc] {Tt : Zc ⥤ (Pic(hX, L)).CoGrothendieck} {Gt : Zc ⥤ Kc}
        (N : Tt ≅ (Gt ⋙ picard) ⋙ Pseudofunctor.CoGrothendieck.map comparison ⋙
          (sliceTotalComparison (picardStackOfComplex K additiveComplex) V ⋙
            CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget (picardStackOfComplex K additiveComplex)) V) ⋙
              Pseudofunctor.CoGrothendieck.map α) (z : Zc)
        (ρ : (Tt.obj z).base ⟶ (picard.obj (Gt.obj z)).base.left) (_ : ρ = (N.hom.app z).base)
        (σ : (geometry.obj (Gt.obj z)).base ⟶ (geometry.obj (Gt.obj z)).fiber.E)
        (_ : σ ≫ (geometry.obj (Gt.obj z)).fiber.π = 𝟙 _)
        (point : tests.obj (Over.mk (ρ ≫ (picard.obj (Gt.obj z)).base.hom) : Over V) ⟶ C₀)
        (_ : point = tests.map (Over.homMk ρ : Over.mk (ρ ≫ (picard.obj (Gt.obj z)).base.hom) ⟶ (picard.obj (Gt.obj z)).base) ≫
          pointModel.base.inv.app (Gt.obj z) ≫ σ ≫ (geometry.obj (Gt.obj z)).fiber.eps)
        (ξ : (SheafOfModules.dual M).val.obj (op (Over.mk (ρ ≫ (picard.obj (Gt.obj z)).base.hom) : Over V)))
        (_ : ξ = pointModel.conePoints.hom.app (op (Over.mk (ρ ≫ (picard.obj (Gt.obj z)).base.hom) : Over V)) (ULift.up point))
        (c : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, A)).obj.obj (op (Tt.obj z).base))
        (t₀ : ((Sheaf.modulePullback R T v).obj P₀.neg.dual).val.obj (op (Tt.obj z).base))
        (_ : IsDualSectionClass F hF hStk site hX P₀ (Tt.obj z).base c t₀)
        {I : Type*} [Fintype I] (ι : I → (𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over U))) ⟶ overEt.obj (P.X (-1))))
        (π : I → (overEt.obj (P.X (-1)) ⟶ 𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over U)))))
        (_ : ∑ i, π i ≫ ι i = 𝟙 _) {B : Over U}
        (p : (v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B.left))).obj.obj
          (op (Tt.obj z).base))
        (q : (vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type 1)).obj (yoneda.obj B))).obj.obj
          (op (Over.mk (ρ ≫ (picard.obj (Gt.obj z)).base.hom) : Over V)))
        (_ : ChartPointsMatch U V R T v rEt rFl vSlice square eEt eFl p q)
        (y : I → (SheafOfModules.dual (P.X (-1))).val.obj (op B.left))
        (_ : ∀ i k, evaluateSheafDualSection R (P.X (-1)) B.left
            ((ι k).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B))) (y i) =
          (π i).val.app (op B) ((ι k).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B)))),
        picardPointClass dual(hX, A) hPicA
            ((Pseudofunctor.CoGrothendieck.map α').obj (Tt.obj z)) = c ↔
          localFrameBoundary (ringCatSheaf T)
            ((Sheaf.modulePullback R T v).map ((pre (P.d (-1) 0)).app
              (𝟙_ (SheafOfModules.{1} (ringCatSheaf R))))) (Tt.obj z).base
            (fun i => evaluateSheafDualSection (T.over V) M (Over.mk (ρ ≫ (picard.obj (Gt.obj z)).base.hom) : Over V)
                    (evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
                        sheafCompose (K.over V) (CategoryTheory.forget AddCommGrpCat.{1})).obj M)
                      vSlice.geometric q ((g.val.app (op B)).hom
                        ((ι i).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B))))) ξ)
            (fun i => modulePullbackPointValue v (SheafOfModules.dual (P.X (-1))) p (y i))
                  (((Sheaf.modulePullback R T v).map (dualR.map (doubleXIso₀ P₀.differential
                    (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom.op)).val.app (op (Tt.obj z).base) t₀) := by

  let v : Sheaf.RingedToposMorphism Rₑ R𝒻 := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let : (Sheaf.modulePullback Rₑ R𝒻 v).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso Rₑ R𝒻 v).choose
  refine fun U V _ _ _ _ _ _ _ _ _ _ rEt rFl vSlice square restrictionEt restrictionFl
    _ _ _ _ _ _ _ _ _ M G dFl G' d' s hs sEt hl hr _ eEt eFl hEt hFl
    restrictedLinear comparison chart hroof f hf g hg Us A₀ C₀ _ _ δ₀ tests Kc _ geometry picard
    pointModel Zc _ Tt Gt N z ρ hρ σ hσ point hpoint ξ hξ c t₀ hcl I _ ι π hι B p q hpq y hy => ?_
  rw [localFrameBoundary_iff]
  have hd := chartDualComparisons_double_isIso U V Rₑ R𝒻 v rEt rFl vSlice square restrictionEt restrictionFl
    P₀.differential P₀.neg_locallyFree P₀.zero_locallyFree
  have hreal := pullbackDualRealization_double_isIso v P₀.differential P₀.neg_locallyFree P₀.zero_locallyFree
  obtain ⟨sg, hsg⟩ := exists_overFunctor_toSheaf_iso (ringCatSheaf R𝒻) V
  refine chartPicardClass_of_cycle F hF hStk site hX P₀ φ Krep α hrepr α' hpic hPicA U V
    rEt rFl vSlice square restrictionEt restrictionFl dFl s hs sEt hl hr eEt eFl hEt hFl
    P₀.iso.isIso_hom hreal hd.1 restrictedLinear comparison chart hroof f hf ?_ g hg sg hsg
    pointModel N z ρ hρ σ hσ point hpoint ξ hξ c t₀ hcl ι π hι p q hpq y hy
  let P := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P₀.differential (by decide)
  have hco : IsIso (pullbackCochainDualComparison Rₑ ((Rₑ).over U) rEt P) := by
    refine pullbackCochainDualComparison_isIso _ _ _ _ (-1) 0 ?_ ?_
    · intro i hi
      exact isZero_double_X P₀.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) i
        (by omega) (by omega)
    · intro i hi hi'
      rcases (show i = -1 ∨ i = 0 by omega) with rfl | rfl
      · exact (SheafOfModules.isFiniteLocallyFree _).prop_of_iso
          (doubleXIso₀ P₀.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).symm P₀.neg_locallyFree
      · exact (SheafOfModules.isFiniteLocallyFree _).prop_of_iso
          (doubleXIso₁ P₀.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide) (by decide)).symm P₀.zero_locallyFree
  have hlast := hd.2
  let path := (Sheaf.modulePullbackCompIso v rFl).symm ≪≫
    (Sheaf.modulePullbackTwoIso.{1} (R := Rₑ) (S := (R𝒻).over V) (f := rEt.comp vSlice)
      (f' := v.comp rFl) square).symm ≪≫ Sheaf.modulePullbackCompIso rEt vSlice
  let sq := (mapCochainSquare (F := Sheaf.modulePullback Rₑ R𝒻 v) (F' := Sheaf.modulePullback R𝒻 ((R𝒻).over V) rFl)
    (G := Sheaf.modulePullback Rₑ ((Rₑ).over U) rEt) (G' := Sheaf.modulePullback ((Rₑ).over U) ((R𝒻).over V) vSlice)
    path.hom).app ((sheafCochainDual Rₑ).obj (op P))
  have hi : ∀ i, IsIso (sq.f i) := by
    intro i
    unfold sq
    rw [mapCochainSquare_app_f]
    infer_instance
  have hsq : IsIso sq := HomologicalComplex.Hom.isIso_of_components _
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ hlast
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
  · infer_instance
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ hsq ?_
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ hco
  · refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    infer_instance

end

end HodgeAtoms.Stack

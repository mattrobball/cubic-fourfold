module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image


public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_double
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_forget
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_data.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_assembly.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison.realized_class.total.point_class

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "ob(" Z "," h "," E ")" => (dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).obj
  (DerivedCategory.Q.obj (RelativePerfectObstructionTheory.resolution E))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
attribute [local instance] etaleSite_hasPullbacks
variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)


set_option backward.isDefEq.respectTransparency false in
theorem markedChartClass {r₁ r₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (Z : MarkedConeSlice X) (I : MarkedConeInput G Z)
    {Ecal : StackInGroupoids.{0}} (image : PresentationCompatibleClosedSubconeStack (sl(Z)) Ecal)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ (dmStackDualPicard Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) ob(Z,hX,E)).CoGrothendieck)
    (q : StackInGroupoids.Hom G.V₁.total Ecal)
    (cell : q ≫ image.p ≅ G.V₁.proj ≫ Z.e.inv)
    (chart : IsConePresentationChart (F := Z.F) (hF := Z.hF) (hStk := Z.hStk)
      Z.site Z.hM topos(Z) ob(Z,hX,E) Ecal image model I.P (Y := X.X) (hY := hX.1)
      Z.e.inv (r := r₁) (module := G.M₁) G.V₁ q cell) :
  letI : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  let U : (mods(Z)) ⥤ Sheaf ((AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology) AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
  let D := U.mapDerivedCategory.obj dualF(Z,hX,E)
  let R := structureSheafCommRing (sl(Z)).X.toSchPseudofunctor
  let L := Sheaf.modulePullback R ringF(Z) topos(Z)
  let a := Arrow.mk (L.map ((MonoidalClosed.pre I.P.differential).app (SheafOfModules.unit (ringCatSheaf R))))
  ∀ hP : IsPicardStackOf D (dmStackDualPicard Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) ob(Z,hX,E)),
    ∃ (i : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj a) ≅ dualF(Z,hX,E))
      (s : G.M₁.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ (pt(Z)).op ⋙ a.right.val.presheaf),
      IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e G.M₁ a.right s ∧
      ∀ z : G.V₁.total.toSchPseudofunctor.CoGrothendieck,
        let x := (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj z
        let y := (Pseudofunctor.CoGrothendieck.map q).obj z
        let m := (derivedCycleClass _ (doubleInclusion a) (doubleInclusion_d a) ≫ (hOne(Z)).map i.hom).val.app
          (op ((pt(Z)).obj x)) (s.hom.app (op x) (ULift.up (G.V₁.universal.1 (op z))))
        ∃ ρ : (model.functor.obj y).base ≅ (pt(Z)).obj x,
          picardPointClass D hP (model.functor.obj y) =
            ((DerivedCategory.homologyFunctor _ 1).obj D).obj.map ρ.hom.op
              (((U.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app dualF(Z,hX,E)).hom.app
                (op ((pt(Z)).obj x)) m) := by
  intro U D R L a hP
  let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  obtain ⟨r, s, cmp, χ, u, hsrc, ⟨hχ⟩, hc, lin, val, _, sq, _⟩ :=
    IsConePresentationChart.markedData Z.site Z.hM topos(Z) ob(Z,hX,E) Ecal image model I.P
      Z.e.inv G.V₁ q cell chart
  let dual := DmStackDualComplex Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z)
    (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))
  let i : DerivedCategory.Q.obj ((cochainDoubleFunctor _ 0).obj a) ≅ dualF(Z,hX,E) :=
    r ≪≫ dual.mapIso I.P.iso.symm.op
  refine ⟨i, s, (IsLinearFlatMarking.iff Z.F Z.hF Z.hStk Z.site Z.e G.M₁ a.right s).mpr lin, ?_⟩
  intro z x y m
  let ρ : (model.functor.obj y).base ≅ (pt(Z)).obj x :=
    (Pseudofunctor.CoGrothendieck.forget _).mapIso (sq.app z) ≪≫ eqToIso (Functor.congr_obj hsrc z)
  refine ⟨ρ, ?_⟩
  have hcls := IsTwoTermDerivedPicardComparison.pointClass_total_of_realization U a i
    (𝟙 _) (𝟙 _) i.hom (by rw [DerivedCategory.Q.map_id, Category.id_comp, Category.comp_id])
    (doubleInclusion a) (doubleInclusion_d a) (𝟙 _)
    (by rw [Category.id_comp, HomologicalComplex.id_f, Category.comp_id])
    hc rfl hP cmp.hom HEq.rfl χ hχ _ u sq z _ rfl
  have hv := presheaf_map_eq_of_heq (U.obj a.right).obj (Functor.congr_obj hsrc z)
    (sq.hom.app z).base ρ.hom rfl (val z)
  rw [U.mapDerivedCategory.map_id, CategoryTheory.Functor.map_id, U.map_id, markedForgetClass U _ _ (doubleInclusion_d a) i.hom] at hcls
  let g := U.map (derivedCycleClass _ (doubleInclusion a) (doubleInclusion_d a) ≫
    (hOne(Z)).map i.hom) ≫ (U.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app dualF(Z,hX,E)
  exact hcls.trans ((congrArg (fun t => g.hom.app (op (model.functor.obj y).base) t) hv).trans
    (ConcreteCategory.congr_hom (g.hom.naturality ρ.hom.op)
    (s.hom.app (op x) (ULift.up (G.V₁.universal.1 (op z))))))

end HodgeAtoms.Stack

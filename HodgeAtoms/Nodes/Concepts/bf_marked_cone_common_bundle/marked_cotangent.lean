module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_sections

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cone_data
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_point_image
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_picard_image
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_generators
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.local_generators
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.closed_class_local
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ambient_site_transfer
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_atlas_sieve
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.generated_class_local
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.quotient_site_value
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points_charts
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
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

local notation "sec(" Z "," W "," L "," t "," Y "," i "," x "," m ")" =>
  (((CategoryTheory.Functor.mapDerivedCategoryCompHomologyFunctorIso L 1).inv.app Y ≫
    (hOne(W)).map (Iso.hom i)).val.app (op ((pt(W)).obj x))
    (((t) ((hOne(Z)).obj Y)).hom.app (op x) m))

local notation "du(" Z ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z)))
local notation "dx(" Z "," h ")" => ((dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).op ⋙ du(Z))
local notation "cot(" A "," h "," g ")" => (RelativeDmCotangentPresentation.cotangentObject (h).1 (g).1 A)
local notation "pic(" Z "," K ")" => (dmStackDualPicard (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) K)
variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)


attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option backward.isDefEq.respectTransparency false in
structure IsMarkedCotangentImage (A : RelativeDmCotangentPresentation p.left) (Z : MarkedConeSlice X)
    (R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      ((hOne(Z)).obj ((dx(Z,hX)).obj (op cot(A,hX,hB)))).val.obj (op ((pt(Z)).obj x)) → Prop) : Prop where
  realizes :
    letI : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
    let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
    let f := Z.e.hom ≫ p.left
    ∃ (a : SmoothAtlas B.X.toSchPseudofunctor)
      (A' : RelativeDmCotangentPresentation (X := (sl(Z)).X) (S := B.X) f),
    let K := A'.cotangentObject Z.hM.1 hB.1
    let D := (du(Z)).obj (op K)
    let d := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
      (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) f).symm A A').val
    ∃ (charts : CotangentNormalSheafCharts (X := (sl(Z)).X) (S := B.X) f (sl(Z)).toBase)
      (incl : RelativeConeLocalInclusions charts)
      (C : StackInGroupoids.{0}) (π : StackInGroupoids.Hom C (sl(Z)).X)
      (ι : StackInGroupoids.Hom C charts.normal)
      (act : Cones.PointedContractingA1Action (sl(Z)).X C π (sl(Z)).toBase)
      (Krep : CochainComplex (mods(Z)) ℤ)
      (rep : picardStackOfComplex J ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep) ⟶ pic(Z,K))
      (normal : charts.normal.toSchPseudofunctor.CoGrothendieck ≌ (pic(Z,K)).CoGrothendieck),
      IsClosedImmersion ι ∧ realizesIntrinsicConeDescent.{0,0} charts incl π ι act ∧
      IsChosenRepresentativeMap Z.F Z.hF Z.hStk Z.site Z.hM.1 K Krep rep ∧
      (∀ c : RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) f,
        RealizesConeChartPicardComparison hB.1 Z.F Z.hF Z.hStk Z.site f Z.hM.1 a A' charts c Krep rep normal.functor) ∧
      Nonempty (normal.functor ⋙ Pseudofunctor.CoGrothendieck.forget (pic(Z,K)) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map charts.projection ⋙ sliceExtensionTotalComparison Z.F) ∧
      ∃ hN : IsPicardStackOf (U.mapDerivedCategory.obj D) (pic(Z,K)),
        ∀ x m, R x m ↔ ∃ y : C.toSchPseudofunctor.CoGrothendieck,
          let z := normal.functor.obj ((Pseudofunctor.CoGrothendieck.map ι).obj y)
          ∃ (ρ : z.base ≅ (pt(Z)).obj x) (u : ((hOne(Z)).obj D).val.obj (op ((pt(Z)).obj x))),
            picardPointClass _ hN z =
              ((DerivedCategory.homologyFunctor _ 1).obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op
                (((U.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app D).hom.app (op ((pt(Z)).obj x)) u) ∧
            ((hOne(Z)).map ((du(Z)).map d.op)).val.app (op ((pt(Z)).obj x)) u = m

set_option backward.isDefEq.respectTransparency false in
theorem markedConeFactor (A : RelativeDmCotangentPresentation p.left)
    (Z : MarkedConeSlice X) (P) (hP : IsMarkedImage hX hB p E Z P) :
    ∃ R, IsMarkedCotangentImage hX hB p A Z R ∧ ∀ x m, P x m ↔
      ∃ u, R x u ∧ ((hOne(Z)).map ((dx(Z,hX)).map (E.morphism ≫ (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation A).hom).op)).val.app (op ((pt(Z)).obj x)) u = m := by
  obtain ⟨a, T, h⟩ := hP.realizes
  let : ∀ V : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op V⟩) := fun V => Z.hF (op V)
  let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
  let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
  let K := T.cotangentObject Z.hM.1 hB.1
  let D := (du(Z)).obj (op K)
  let Y := dualF(Z,hX,E)
  let f := Z.e.hom ≫ p.left
  let d := fun A' : RelativeDmCotangentPresentation p.left =>
    (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
      (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) f).symm A' T).val
  let v := dmStackDerivedPullback Z.e.hom hX.1 Z.hM.1
  let φ := v.map E.morphism ≫ d E.presentation
  let g := E.morphism ≫ (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation A).hom
  have hg : v.map g ≫ d A = φ := by
    dsimp only [v, g, φ, d]
    rw [CategoryTheory.Functor.map_comp, Category.assoc, dmStackDerivedPullback_map_identitySquareIso_comp]
  obtain ⟨charts, incl, Krep, rep, C, π, inc, act, normal, Ecal, image, model, α, δ, e,
    hr, hc, hch, _, hα, hδ, _, he, hinc, hn, hT, ht⟩ :=
    markedConeData Z.F Z.hF Z.hStk Z.site hB.1 f Z.hM.1 a T φ _ h
  have hN : IsPicardStackOf (U.mapDerivedCategory.obj D) (pic(Z,K)) :=
    isPicardStackOf_of_eq _ (dmStackDualPicard_eq Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) K)
  let H := DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1
  let η := (U.mapDerivedCategoryCompHomologyFunctorIso 1).inv
  let b := (du(Z)).map (d A).op
  let l := (dx(Z,hX)).map g.op
  have hq : (du(Z)).map φ.op = b ≫ l := by
    exact (congrArg (fun t => (du(Z)).map (Quiver.Hom.op t)) hg.symm).trans
      ((du(Z)).map_comp (d A).op (v.map g).op)
  let R := fun (x : X.X.toSchPseudofunctor.CoGrothendieck)
      (m : ((hOne(Z)).obj ((dx(Z,hX)).obj (op cot(A,hX,hB)))).val.obj (op ((pt(Z)).obj x))) =>
    ∃ y : C.toSchPseudofunctor.CoGrothendieck,
      let z := normal.functor.obj ((Pseudofunctor.CoGrothendieck.map inc).obj y)
      ∃ (ρ : z.base ≅ (pt(Z)).obj x) (u : ((hOne(Z)).obj D).val.obj (op ((pt(Z)).obj x))),
        picardPointClass _ hN z =
          (H.obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op
            ((η.app D).hom.app (op ((pt(Z)).obj x)) u) ∧
        ((hOne(Z)).map b).val.app (op ((pt(Z)).obj x)) u = m
  refine ⟨R, ⟨a, T, charts, incl, C, π, inc, act, Krep, rep, normal, hinc, hc, hr, hch,
    hn, hN, fun _ _ => Iff.rfl⟩, ?_⟩
  intro x m
  let w := (pt(Z)).obj x
  let O := U.mapDerivedCategory.obj Y
  let B' := normal.functor ⋙ Pseudofunctor.CoGrothendieck.map α
  refine (ht x m).trans ?_
  refine (markedPointImage ⟨Ecal, image.p.vcomp (sl(Z)).toBase⟩ image.subcone inc δ e he
    model.functor B' hδ
    (fun z => ∃ ρ : z.base ≅ w, picardPointClass O hT z =
      (H.obj O).obj.map ρ.hom.op ((η.app Y).hom.app (op w) m))
    (markedPicardValue O hT w ((η.app Y).hom.app (op w) m))).trans ?_
  let aux (y : C.toSchPseudofunctor.CoGrothendieck) :=
    markedPicardImage Z.F Z.hF Z.hStk Z.site Z.hM.1 φ α hα hN hT w m
      (normal.functor.obj ((Pseudofunctor.CoGrothendieck.map inc).obj y))
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨ρ,u,hu,hm⟩ := (aux y).mp hy
    rw [hq, CategoryTheory.Functor.map_comp] at hm
    exact ⟨_, ⟨y, ρ, u, hu, rfl⟩, hm⟩
  · rintro ⟨_, ⟨y,ρ,u,hu,rfl⟩, hm⟩
    refine ⟨y, (aux y).mpr ⟨ρ,u,hu,?_⟩⟩
    rw [hq, CategoryTheory.Functor.map_comp]
    exact hm


/-- A section is locally a restriction of sections in the indicated image. -/
def markedLocally (Z : MarkedConeSlice X) (Y : DerivedCategory (mods(Z)))
    (R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x)) → Prop)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x))) : Prop :=
  ∃ U : Sieve x.base, U ∈ Scheme.fppfTopology x.base ∧
    ∀ (y : X.X.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ x), U f.base →
      ∃ (z : X.X.toSchPseudofunctor.CoGrothendieck) (g : y ⟶ z)
        (n : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj z))),
        R z n ∧ ((hOne(Z)).obj Y).val.presheaf.map ((pt(Z)).map g).op n =
          ((hOne(Z)).obj Y).val.presheaf.map ((pt(Z)).map f).op m

/-- An actual Picard object represents the section on the specified test. -/
def IsMarkedAmbientClass (Z : MarkedConeSlice X) (Y : DerivedCategory (mods(Z)))
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x))) : Prop :=
  letI : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
  let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
  let D := U.mapDerivedCategory.obj Y
  let Pic := picardStackOfDerivedComplex J D
  ∃ (z : Pic.CoGrothendieck) (ρ : z.base ≅ (pt(Z)).obj x),
    picardPointClass D (isPicardStackOf_of_eq D rfl) z =
      ((DerivedCategory.homologyFunctor _ 1).obj D).obj.map ρ.hom.op
        (((U.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app Y).hom.app (op ((pt(Z)).obj x)) m)

/-- The functor of total categories given by the inverse of the equivalence of a marked slice is an
equivalence. -/
theorem markedPoints_isEquivalence (Z : MarkedConeSlice X) :
    (Pseudofunctor.CoGrothendieck.map Z.e.inv).IsEquivalence :=
  coGrothendieckMap_isEquivalence Z.e.inv (fun a => by
    have := Z.e.isEquivalence_inv_app a
    exact this)

set_option backward.isDefEq.respectTransparency false in
theorem markedAmbientReindex (Z W : MarkedConeSlice X)
    (L : mods(Z) ⥤ mods(W)) [L.IsEquivalence] [L.Additive]
    (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf)
    (nat : ∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m))
    {Y : DerivedCategory (mods(Z))} {T : DerivedCategory (mods(W))}
    (i : L.mapDerivedCategory.obj Y ≅ T)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x))) :
    IsMarkedAmbientClass Z Y x m ↔ IsMarkedAmbientClass W T x (sec(Z,W,L,t,Y,i,x,m)) := by
  let : ∀ V : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op V⟩) := fun V => Z.hF (op V)
  let : ∀ V : Over (Spec (CommRingCat.of k)), IsGroupoid (W.F.obj ⟨op V⟩) := fun V => W.hF (op V)
  have hz := markedPoints_isEquivalence Z
  have hw := markedPoints_isEquivalence W
  have := pointsToBigFlat_isEquivalence (F := Z.F) (X := X.X) Z.e.inv hz
  have := pointsToBigFlat_isEquivalence (F := W.F) (X := X.X) W.e.inv hw
  have := pointsToBigFlat_isDenseSubsite Z.F Z.hF Z.site (X := X.X) Z.e.inv hz
  have := pointsToBigFlat_isDenseSubsite W.F W.hF W.site (X := X.X) W.e.inv hw
  exact exists_picardPointClass_iff_of_exact_equivalence
    (J := (Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) (pt(Z)) (pt(W)) (SheafOfModules.toSheaf (ringCatSheaf ringF(Z)))
    (SheafOfModules.toSheaf (ringCatSheaf ringF(W))) L t
    (fun {M N} f => by
      ext y m
      exact (nat M N f y.unop m).symm) i x m

/-- For an isomorphism of module sheaves, a section satisfies a condition on its preimage if and only
if some section with this image satisfies the condition. -/
theorem markedSection_exists_iff {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {M N : SheafOfModules.{1} R} (i : M ≅ N) (x : Cᵒᵖ) (m : M.val.obj x)
    (Q : N.val.obj x → Prop) : (∃ u, Q u ∧ i.inv.val.app x u = m) ↔ Q (i.hom.val.app x m) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h : i.hom.val.app x (i.inv.val.app x u) = u :=
      congrArg (fun r : N ⟶ N => r.val.app x u) i.inv_hom_id
    rwa [h]
  · intro h
    exact ⟨_, h, congrArg (fun r : M ⟶ M => r.val.app x m) i.hom_inv_id⟩

set_option backward.isDefEq.respectTransparency false in
theorem markedLocalCriterion (A : RelativeDmCotangentPresentation p.left)
    (Z : MarkedConeSlice X) (R) (hR : IsMarkedCotangentImage hX hB p A Z R)
    (x : X.X.toSchPseudofunctor.CoGrothendieck)
    (m : ((hOne(Z)).obj ((dx(Z,hX)).obj (op cot(A,hX,hB)))).val.obj (op ((pt(Z)).obj x))) :
    R x m ↔ IsMarkedAmbientClass Z ((dx(Z,hX)).obj (op cot(A,hX,hB))) x m ∧
      markedLocally Z ((dx(Z,hX)).obj (op cot(A,hX,hB))) R x m := by
  obtain ⟨a, A', charts, incl, C, π, ι, act, Krep, rep, normal, hι, -, -, -, hn, hN, hR⟩ :=
    hR.realizes
  let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
  let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
  let D := (du(Z)).obj (op (A'.cotangentObject Z.hM.1 hB.1))
  let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
  let f := Z.e.hom ≫ p.left
  let d := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
    (𝟙 B.X.toSchPseudofunctor)
    (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
      (b := B.X.toSchPseudofunctor) f).symm A A').val
  have hd : IsIso d :=
    isIso_relativeDmCotangentDescent_of_equiv hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff Z.e.hom).mpr fun T =>
        Z.e.isEquivalence_hom_app ⟨op T⟩)
      (𝟙 B.X.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id B.X)
      (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) f).symm A A'
  have hq : IsIso ((du(Z)).map d.op) := inferInstance
  let i : Y ≅ D := (@asIso _ _ _ _ ((du(Z)).map d.op) hq).symm
  let H := DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1
  let η := (U.mapDerivedCategoryCompHomologyFunctorIso 1).symm
  let e : ((hOne(Z)).obj Y).val.presheaf ≅ (H.obj (U.mapDerivedCategory.obj D)).obj :=
    (sheafToPresheaf J AddCommGrpCat.{1}).mapIso (U.mapIso ((hOne(Z)).mapIso i) ≪≫ η.app D)
  have hR' : R = fun x m => ∃ (y : C.toSchPseudofunctor.CoGrothendieck)
      (ρ : (normal.functor.obj ((Pseudofunctor.CoGrothendieck.map ι).obj y)).base ≅ (pt(Z)).obj x),
      picardPointClass _ hN (normal.functor.obj ((Pseudofunctor.CoGrothendieck.map ι).obj y)) =
        (H.obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op
          (e.hom.app (op ((pt(Z)).obj x)) m) := by
    funext x m
    refine propext ((hR x m).trans (exists_congr fun y => exists_congr fun ρ => ?_))
    exact markedSection_exists_iff ((hOne(Z)).mapIso i) (op ((pt(Z)).obj x)) m
      (fun u => picardPointClass _ hN (normal.functor.obj
        ((Pseudofunctor.CoGrothendieck.map ι).obj y)) =
        (H.obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op
          ((η.hom.app D).hom.app (op ((pt(Z)).obj x)) u))
  have hamb : IsMarkedAmbientClass Z Y x m ↔
      ∃ (z : (pic(Z, A'.cotangentObject Z.hM.1 hB.1)).CoGrothendieck) (ρ : z.base ≅ (pt(Z)).obj x),
        picardPointClass _ hN z = (H.obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op
          (e.hom.app (op ((pt(Z)).obj x)) m) := by
    refine (exists_picardPointClass_iff_of_derivedIso (U.mapDerivedCategory.mapIso i)
      (isPicardStackOf_of_eq _ rfl) hN _).trans ?_
    have hnat : (H.map (U.mapDerivedCategory.map i.hom)).hom.app (op ((pt(Z)).obj x))
        ((η.hom.app Y).hom.app (op ((pt(Z)).obj x)) m) = e.hom.app (op ((pt(Z)).obj x)) m :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun r => r.hom) (η.hom.naturality i.hom)) (op ((pt(Z)).obj x))) m).symm
    exact exists_congr fun z => exists_congr fun ρ => iff_of_eq (congrArg (fun r =>
      picardPointClass _ hN z = (H.obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op r) hnat)
  have key := exists_closedPointClass_iff_local Z.site rfl (U.mapDerivedCategory.obj D) hN
    (X := X.X) Z.e.inv (markedPoints_isEquivalence Z) ι hι charts.projection normal hn e x m
  subst hR'
  exact key.trans (and_congr hamb.symm Iff.rfl)

set_option backward.isDefEq.respectTransparency false in
theorem markedConeChartGenerators (A : RelativeDmCotangentPresentation p.left)
    (Z : MarkedConeSlice X) (R) (hR : IsMarkedCotangentImage hX hB p A Z R) :
    ∃ G, IsMarkedChartImage hX hB p A Z G ∧ (∀ x m, G x m → R x m) ∧
      ∀ x m, R x m → markedLocally Z ((dx(Z,hX)).obj (op cot(A,hX,hB))) G x m := by
  obtain ⟨a, A', charts, incl, C, π, ι, act, Krep, rep, normal, -, hc, hr, hch, hn, hN, hR⟩ :=
    hR.realizes
  let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  let J := (AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology
  let U : mods(Z) ⥤ Sheaf J AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
  let D := (du(Z)).obj (op (A'.cotangentObject Z.hM.1 hB.1))
  let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
  let H := DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1
  let N := charts.normal.toSchPseudofunctor
  refine ⟨_, ⟨a, A', charts, incl, Krep, rep, normal, hr, hch, hn, hN, fun _ _ => Iff.rfl⟩,
    ?_, ?_⟩
  · rintro x m ⟨c, T, t, hs, ρ, u, hu, hm⟩
    obtain ⟨y₀, ⟨i₀⟩⟩ := (saturatedImage_prop_iff ι _ _).mp ((hc.chart_mem_iff c T _).mp hs)
    let y : C.toSchPseudofunctor.CoGrothendieck := ⟨T, y₀⟩
    let j := (Pseudofunctor.CoGrothendieck.ι N T).mapIso i₀
    let jb := (Pseudofunctor.CoGrothendieck.forget _).mapIso (normal.functor.mapIso j)
    refine (hR x m).mpr ⟨y, jb ≪≫ ρ, u, ?_, hm⟩
    exact (picardPointClass_of_hom _ hN (normal.functor.map j.hom)).trans
      ((congrArg ((H.obj (U.mapDerivedCategory.obj D)).obj.map
        (normal.functor.map j.hom).base.op) hu).trans
          (abPresheaf_map_map (H.obj (U.mapDerivedCategory.obj D)).obj _ _ _))
  · let f := Z.e.hom ≫ p.left
    let d := (RelativeDmCotangentDescent hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
      (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) f).symm A A').val
    have hd : IsIso d :=
      isIso_relativeDmCotangentDescent_of_equiv hX.1 Z.hM.1 hB.1 hB.1 p.left f Z.e.hom
        ((StackInGroupoids.Hom.isFiberwiseEquiv_iff Z.e.hom).mpr fun T =>
          Z.e.isEquivalence_hom_app ⟨op T⟩)
        (𝟙 B.X.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id B.X)
        (Bicategory.rightUnitor (a := (sl(Z)).X.toSchPseudofunctor)
          (b := B.X.toSchPseudofunctor) f).symm A A'
    have hq : IsIso ((du(Z)).map d.op) := inferInstance
    let i : Y ≅ D := (@asIso _ _ _ _ ((du(Z)).map d.op) hq).symm
    let η := (U.mapDerivedCategoryCompHomologyFunctorIso 1).symm
    let e : ((hOne(Z)).obj Y).val.presheaf ≅ (H.obj (U.mapDerivedCategory.obj D)).obj :=
      (sheafToPresheaf J AddCommGrpCat.{1}).mapIso (U.mapIso ((hOne(Z)).mapIso i) ≪≫ η.app D)
    have hsec := fun (b : N.CoGrothendieck) (x : X.X.toSchPseudofunctor.CoGrothendieck)
        (m : ((hOne(Z)).obj Y).val.obj (op ((pt(Z)).obj x)))
        (ρ : (normal.functor.obj b).base ≅ (pt(Z)).obj x) =>
      markedSection_exists_iff ((hOne(Z)).mapIso i) (op ((pt(Z)).obj x)) m
        (fun u => picardPointClass _ hN (normal.functor.obj b) =
          (H.obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op
            ((η.hom.app D).hom.app (op ((pt(Z)).obj x)) u))
    intro x m h
    obtain ⟨y, ρ, u, hu, hm⟩ := (hR x m).mp h
    let Q : N.CoGrothendieck → Prop := fun b =>
      ∃ (c : RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) f) (T : Scheme.{0}),
        letI := c.isClosedImmersion
        ∃ t : T ⟶ (((relativeSpecSymmetricAlgebraAddGrp c.U).obj
            (op (⟨(Scheme.Hom.conormal c.i).obj, charts.conormalQC c⟩ : QuasicoherentSheaf c.U))).X).left,
          let r := ((charts.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
            (((charts.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
          (saturatedImage (incl.j c).φ).prop ⟨op T⟩ r ∧
            b = ⟨T, ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} charts.projection
              c.toSource).app ⟨op T⟩).toFunctor.obj r⟩
    obtain ⟨V, hV, hgen⟩ := hc.exists_atlas_sieve y.base ((ι.app ⟨op y.base⟩).toFunctor.obj y.fiber)
      ((saturatedImage_prop_iff ι _ _).mpr (Functor.obj_mem_essImage _ y.fiber))
    obtain ⟨W, hW, hloc⟩ := picardPointClass_local_of_generated (U.mapDerivedCategory.obj D) hN
      (X := X.X) Z.e.inv (markedPoints_isEquivalence Z) charts.projection normal hn e Q x m
      ((Pseudofunctor.CoGrothendieck.map ι).obj y) ρ ((hsec _ x m ρ).mp ⟨u, hu, hm⟩)
      ⟨V, hV, fun T g hg => by
        obtain ⟨c, T', t, hs, q, v, hv⟩ := hgen T g hg
        exact ⟨_, q, v, hv, c, T', t, hs, rfl⟩⟩
    refine ⟨W, hW, fun y' g hg => ?_⟩
    obtain ⟨z, l, s', ⟨b, σ, ⟨c, T, t, hs, hb⟩, hσ⟩, hv⟩ := hloc y' g hg
    subst hb
    obtain ⟨u', hu', hm'⟩ := (hsec _ z s' σ).mpr hσ
    exact ⟨z, l, s', ⟨c, T, t, hs, σ, u', hu', hm'⟩, hv⟩

set_option backward.isDefEq.respectTransparency false in
theorem markedLocalTransport (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (R S)
    (hR : IsMarkedCotangentImage hX hB p A Z R) (hS : IsMarkedCotangentImage hX hB p A W S) :
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      ∃ i : dx(Z,hX) ⋙ L.mapDerivedCategory ≅ dx(W,hX),
        ∀ x m, markedLocally Z ((dx(Z,hX)).obj (op cot(A,hX,hB))) R x m ↔
          markedLocally W ((dx(W,hX)).obj (op cot(A,hX,hB))) S x (sec(Z,W,L,t,((dx(Z,hX)).obj (op cot(A,hX,hB))),(i.app (op cot(A,hX,hB))),x,m)) := by
  obtain ⟨G,hG,gR,rG⟩ := markedConeChartGenerators hX hB p A Z R hR
  obtain ⟨H,hH,hS',sH⟩ := markedConeChartGenerators hX hB p A W S hS
  obtain ⟨L,he,ha,t,nat,lin,i,hi⟩ := markedChartImageComparison hX hB p A Z W G H hG hH
  refine ⟨L,he,ha,t,nat,lin,i,?_⟩
  let Y := (dx(Z,hX)).obj (op cot(A,hX,hB))
  let T := (dx(W,hX)).obj (op cot(A,hX,hB))
  let j : L.obj ((hOne(Z)).obj Y) ≅ (hOne(W)).obj T :=
    (L.mapDerivedCategoryCompHomologyFunctorIso 1).symm.app Y ≪≫
      (hOne(W)).mapIso (i.app (op cot(A,hX,hB)))
  let V := SheafOfModules.forget.{1} (ringCatSheaf ringF(W)) ⋙
    PresheafOfModules.toPresheaf (ringCatSheaf ringF(W)).obj
  let a : (pt(Z)).op ⋙ ((hOne(Z)).obj Y).val.presheaf ≅
      (pt(W)).op ⋙ ((hOne(W)).obj T).val.presheaf :=
    t _ ≪≫ CategoryTheory.Functor.isoWhiskerLeft (pt(W)).op (V.mapIso j)
  have eq : ∀ x m, G x m ↔ H x (a.hom.app (op x) m) := hi
  refine markedLocalOnGenerators Scheme.fppfTopology X.X.toSchPseudofunctor a R G S H
    rG sH (fun x m h => hS' x _ ((eq x m).mp h)) ?_
  intro x m h
  apply gR
  apply (eq _ _).mpr
  have e := ConcreteCategory.congr_hom (a.inv_hom_id_app (op x)) m
  exact (congrArg (H x) e.symm).mp h

set_option backward.isDefEq.respectTransparency false in
theorem markedCotangentTransport (A : RelativeDmCotangentPresentation p.left)
    (Z W : MarkedConeSlice X) (R S)
    (hR : IsMarkedCotangentImage hX hB p A Z R) (hS : IsMarkedCotangentImage hX hB p A W S) :
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      ∃ i : dx(Z,hX) ⋙ L.mapDerivedCategory ≅ dx(W,hX),
        ∀ x m, R x m ↔ S x (sec(Z,W,L,t,((dx(Z,hX)).obj (op cot(A,hX,hB))),(i.app (op cot(A,hX,hB))),x,m)) := by
  obtain ⟨L, he, ha, t, nat, lin, i, loc⟩ := markedLocalTransport hX hB p A Z W R S hR hS
  refine ⟨L, he, ha, t, nat, lin, i, fun x m => ?_⟩
  exact (markedLocalCriterion hX hB p A Z R hR x m).trans
    ((and_congr (markedAmbientReindex Z W L t nat (i.app (op cot(A,hX,hB))) x m) (loc x m)).trans
      (markedLocalCriterion hX hB p A W S hS x _).symm)

end HodgeAtoms.Stack

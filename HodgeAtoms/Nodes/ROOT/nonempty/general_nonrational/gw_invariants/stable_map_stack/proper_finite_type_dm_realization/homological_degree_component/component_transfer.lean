module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent
public import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing
public import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_clopen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.clopen_substack_properties
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.complex_homology_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.homdeg_base_loci_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property.api

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- The Deligne-Mumford, separated, universally closed and proper conditions pass from the numerical-degree stack to the class-`β` stack. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_transfer"]
theorem homologicalDegreeComponent_transfer (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n β
    let stable := stableMapObjectProperty Y.structureMap n
    let both : F.ObjectProperty := markedStableMapDegreeObjectProperty Y.structureMap n β
    letI : both.IsClosedUnderMapObj :=
      ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange Y n).1 β).choose_spec.2.2
    let K := both.fullsubcategory
    ∀ (hG : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩))
      (hs : K.IsStack (Scheme.fppfTopology.over Base)),
      let X := StackOver.ofSlice K hG hs
      ∀ (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left],
        let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
        let d := HodgeAtoms.NumericalDivisorClass.complexHomologyPairing Y
          (HodgeAtoms.NumericalDivisorClass.mk Y.structureMap H) β
        let numerical := stableMapPolarizationDegreeProperty Y.over H n d
        letI := (stableMapEffectiveDescent Y N j n d).2.1.choose
        let Num := numerical.fullsubcategory
        letI := stableMapObjectProperty_isClosed Y.structureMap n
          ∃ hNum : ∀ U : CSchᵒᵖ, IsGroupoid (Num.obj ⟨U⟩),
            let Z := StackOver.ofSlice Num hNum (stableMapEffectiveDescent Y N j n d).2.1.choose_spec
            (dmFiniteTypeProperStacks.IsDeligneMumfordStack Z.X →
              dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X) ∧
            (dmFiniteTypeProperStacks.IsSeparatedStack Z → dmFiniteTypeProperStacks.IsSeparatedStack X) ∧
            (dmFiniteTypeProperStacks.IsUniversallyClosedStack Z →
              dmFiniteTypeProperStacks.IsUniversallyClosedStack X) ∧
            (dmFiniteTypeProperStacks.IsProperStack Z → dmFiniteTypeProperStacks.IsProperStack X) := by
  intro F degree stable both K hG hs X N j _ H d numerical Num
  haveI : stable.IsClosedUnderMapObj := stableMapObjectProperty_isClosed Y.structureMap n
  haveI : both.IsClosedUnderMapObj :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{u_1} Y n).1 β).choose_spec.2.2
  let P : ℤ → Prop := fun d' =>
    let numerical := stableMapPolarizationDegreeProperty Y.over H n d'
    letI := (stableMapEffectiveDescent Y N j n d').2.1.choose
    let Num := numerical.fullsubcategory
    letI := stableMapObjectProperty_isClosed Y.structureMap n
    ∃ hNum : ∀ U : CSchᵒᵖ, IsGroupoid (Num.obj ⟨U⟩),
      let Z := StackOver.ofSlice Num hNum (stableMapEffectiveDescent Y N j n d').2.1.choose_spec
      (dmFiniteTypeProperStacks.IsDeligneMumfordStack Z.X →
        dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X) ∧
      (dmFiniteTypeProperStacks.IsSeparatedStack Z → dmFiniteTypeProperStacks.IsSeparatedStack X) ∧
      (dmFiniteTypeProperStacks.IsUniversallyClosedStack Z →
        dmFiniteTypeProperStacks.IsUniversallyClosedStack X) ∧
      (dmFiniteTypeProperStacks.IsProperStack Z → dmFiniteTypeProperStacks.IsProperStack X)
  letI := ComplexPoint.secondCountableTopology Y.over
  let dSing : ℤ := ((TopCat.of (ComplexPoint Y.over)).singularKronecker ℤ 2
    ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
      (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
    (HodgeAtoms.IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 β)
  have hd : HodgeAtoms.NumericalDivisorClass.complexHomologyPairing Y
      (HodgeAtoms.NumericalDivisorClass.mk Y.structureMap H) β = dSing :=
    HodgeAtoms.NumericalDivisorClass.complexHomologyPairing_mk_eq_singularKronecker Y H β
  refine Eq.subst (motive := P) hd.symm ?_
  obtain ⟨inc, hcompat, hinc⟩ := homologicalDegreeComponent_inclusion.{u_1} Y n β N j
  obtain ⟨hA, hFT, -⟩ := homologicalDegreeComponent_algebraic.{u_1} Y n β hG hs
  letI := (stableMapEffectiveDescent Y N j n dSing).2.1.choose
  let numericalSing : (stableMapSlicePseudofunctor Y.over.hom n).ObjectProperty :=
    stableMapPolarizationDegreeProperty Y.over H n dSing
  haveI : numericalSing.IsClosedUnderMapObj :=
    (stableMapEffectiveDescent Y N j n dSing).2.1.choose
  have hNum : ∀ U : CSchᵒᵖ, IsGroupoid
      ((stableMapPolarizationDegreeProperty Y.over H n dSing).fullsubcategory.obj ⟨U⟩) := by
    intro U
    have hFull := CategoryTheory.ObjectProperty.fullyFaithfulι
      ((stableMapPolarizationDegreeProperty Y.over H n dSing).prop ⟨U⟩)
    refine @isGroupoid_of_reflects_iso _ _ _ _
      ((stableMapPolarizationDegreeProperty Y.over H n dSing).prop ⟨U⟩).ι
      hFull.reflectsIsomorphisms ?_
    have hFull2 := CategoryTheory.ObjectProperty.fullyFaithfulι
      ((stableMapObjectProperty Y.structureMap n).prop ⟨U⟩)
    refine @isGroupoid_of_reflects_iso _ _ _ _
      ((stableMapObjectProperty Y.structureMap n).prop ⟨U⟩).ι hFull2.reflectsIsomorphisms ?_
    change IsGroupoid (MarkedMapObject Y.structureMap U.unop.hom n)
    infer_instance
  have hclopen : ∀ (S : CSch)
      (x : (stableMapPolarizationDegreeProperty Y.over H n dSing).fullsubcategory.obj ⟨op S⟩),
      ∃ U : S.left.Opens, IsClosed (U : Set S.left) ∧
        ∀ (T : CSch) (a : T ⟶ S),
          (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅
            ((stableMapPolarizationDegreeProperty Y.over H n dSing).fullsubcategory.map
              a.op.toLoc).toFunctor.obj x)) ↔ Set.range a.left ⊆ U := by
    intro S x
    obtain ⟨hclosedImm, hfact⟩ := homologicalDegreeComponent_clopen.{u_1} Y n β N j S x
    have hcomp : ∀ (T : CSch) (y : K.obj ⟨op T⟩),
        Nonempty (((inc.app ⟨op T⟩).toFunctor.obj y).obj.obj ≅ y.obj) := by
      intro T y
      obtain ⟨e⟩ := hcompat
      have h1 : e.hom.as.app ⟨op T⟩ ≫ e.inv.as.app ⟨op T⟩ = 𝟙 _ :=
        congrArg (fun ν => ν.as.app ⟨op T⟩) e.hom_inv_id
      have h2 : e.inv.as.app ⟨op T⟩ ≫ e.hom.as.app ⟨op T⟩ = 𝟙 _ :=
        congrArg (fun ν => ν.as.app ⟨op T⟩) e.inv_hom_id
      have eCat : (show K ⟶ F from inc.vcomp (numericalSing.ι.vcomp stable.ι)).app ⟨op T⟩ ≅
          both.ι.app ⟨op T⟩ :=
        ⟨e.hom.as.app ⟨op T⟩, e.inv.as.app ⟨op T⟩, h1, h2⟩
      exact ⟨⟨(Cat.Hom.toNatIso eCat).hom.app y, (Cat.Hom.toNatIso eCat).inv.app y,
        congrArg (fun ν => ν.app y) (Cat.Hom.toNatIso eCat).hom_inv_id,
        congrArg (fun ν => ν.app y) (Cat.Hom.toNatIso eCat).inv_hom_id⟩⟩
    refine ⟨markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β, ?_, ?_⟩
    · haveI := hclosedImm
      have hmem : IsClosed (Set.range
          ⇑(markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι) :=
        Topology.IsClosedEmbedding.isClosed_range (IsClosedImmersion.isClosedEmbedding _)
      rwa [Scheme.Opens.range_ι] at hmem
    · intro T a
      obtain ⟨-, hdegfact⟩ := hfact T a
      let yF := (F.map a.op.toLoc).toFunctor.obj x.obj.obj
      constructor
      · rintro ⟨y, ⟨e⟩⟩
        have eF : ((inc.app ⟨op T⟩).toFunctor.obj y).obj.obj ≅ yF := by
          have h1 := (numericalSing.ι.app ⟨op T⟩).toFunctor.mapIso e
          have h2 := (stable.ι.app ⟨op T⟩).toFunctor.mapIso h1
          exact h2
        obtain ⟨ecomp⟩ := hcomp T y
        have hdegY : degree.prop ⟨op T⟩ y.obj :=
          (markedStableMapDegreeObjectProperty_prop_iff.mp y.property).1
        have hEq : markedMapDescendedDegreeOpen Y.structureMap n T yF β =
            markedMapDescendedDegreeOpen Y.structureMap n T y.obj β :=
          homdeg_base_loci_iso Y.structureMap n T yF y.obj ⟨eF.symm.trans ecomp⟩ β
        have hdegF : degree.prop ⟨op T⟩ yF := by
          show markedMapDescendedDegreeOpen Y.structureMap n T yF β = ⊤
          rw [hEq]
          exact hdegY
        obtain ⟨b, hb, -⟩ := hdegfact.mp hdegF
        have hb' : b.left ≫
            (markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι = a.left := by
          have h := congrArg (fun f : T ⟶ S => f.left) hb
          simpa using h
        rw [← hb', ← Scheme.Opens.range_ι]
        rintro _ ⟨t, rfl⟩
        exact ⟨b.left t, rfl⟩
      · intro hRange
        have hRange' : Set.range ⇑a.left ⊆ Set.range
            ⇑(markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι := by
          rw [Scheme.Opens.range_ι]
          exact hRange
        let bleft : T.left ⟶
            (markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β : Scheme) :=
          AlgebraicGeometry.IsOpenImmersion.lift _ a.left hRange'
        have hbleft : bleft ≫
            (markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι = a.left :=
          AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
        let b : T ⟶ Over.mk
            ((markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι ≫ S.hom) :=
          Over.homMk bleft (by
            show bleft ≫ ((markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι ≫
              S.hom) = T.hom
            rw [← Category.assoc, hbleft]; exact a.w)
        have hb : b ≫ Over.homMk
            (markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι rfl = a := by
          ext
          simpa [b] using hbleft
        have hex : ∃! b' : T ⟶ Over.mk
            ((markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι ≫ S.hom),
            b' ≫ Over.homMk
              (markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι rfl = a :=
          ⟨b, hb, fun b' hb' => by
            ext
            have hleft : b'.left ≫
                (markedMapDescendedDegreeOpen Y.structureMap n S x.obj.obj β).ι = a.left := by
              have h := congrArg (fun f : T ⟶ S => f.left) hb'
              simpa using h
            have huniq := AlgebraicGeometry.IsOpenImmersion.lift_uniq _ a.left hRange'
              b'.left hleft
            simpa [b] using huniq⟩
        have hdegF : degree.prop ⟨op T⟩ yF := hdegfact.mpr hex
        have hstable : stable.prop ⟨op T⟩ yF := stable.map_obj x.obj.property a.op.toLoc
        let y : K.obj ⟨op T⟩ :=
          ⟨yF, markedStableMapDegreeObjectProperty_prop_iff.mpr ⟨hdegF, hstable⟩⟩
        obtain ⟨ecomp⟩ := hcomp T y
        refine ⟨y, ⟨?_⟩⟩
        haveI := CategoryTheory.ObjectProperty.fullyFaithfulι (stable.prop ⟨op T⟩)
        haveI := CategoryTheory.ObjectProperty.fullyFaithfulι (numericalSing.prop ⟨op T⟩)
        have eStable : (stable.prop ⟨op T⟩).ι.obj
            ((numericalSing.prop ⟨op T⟩).ι.obj ((inc.app ⟨op T⟩).toFunctor.obj y)) ≅
            (stable.prop ⟨op T⟩).ι.obj ((numericalSing.prop ⟨op T⟩).ι.obj
              (((stableMapPolarizationDegreeProperty Y.over H n dSing).fullsubcategory.map
                a.op.toLoc).toFunctor.obj x)) := ecomp
        have eSlice := (stable.prop ⟨op T⟩).ι.preimageIso eStable
        have eNum : (numericalSing.prop ⟨op T⟩).ι.obj ((inc.app ⟨op T⟩).toFunctor.obj y) ≅
            (numericalSing.prop ⟨op T⟩).ι.obj
              (((stableMapPolarizationDegreeProperty Y.over H n dSing).fullsubcategory.map
                a.op.toLoc).toFunctor.obj x) := eSlice
        exact (numericalSing.prop ⟨op T⟩).ι.preimageIso eNum
  refine ⟨hNum, ?_⟩
  exact clopenSubstack_properties K _ hG hs hNum
    (stableMapEffectiveDescent Y N j n dSing).2.1.choose_spec inc hinc hclopen hA hFT

end HodgeAtoms.HilbertGraph

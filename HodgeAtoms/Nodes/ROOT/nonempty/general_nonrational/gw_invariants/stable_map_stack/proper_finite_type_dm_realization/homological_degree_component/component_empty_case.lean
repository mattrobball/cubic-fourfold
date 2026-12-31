module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_numerical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.def.chow.scheme_action_equivariant_chow_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance.inverse
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.stack_over_of_slice_representable_point
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import StacksFrontier.AlgebraicGeometry.Limits.EventuallySeparatedOverBase
import Mathlib.CategoryTheory.Sites.SubcanonicalOver

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

attribute [local instance] CategoryTheory.uliftCategory

/-- In the numerically empty range the stack of stable maps of class `β` is the empty scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case"]
theorem homologicalDegreeComponent_emptyCase (Y : SmoothProjectiveComplexVariety) (n : ℕ)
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
      ∀ (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [AlgebraicGeometry.IsClosedImmersion j.left],
        let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
        letI := ComplexPoint.secondCountableTopology Y.over
        let Ttop := TopCat.of (ComplexPoint Y.over)
        let d := ((Ttop.singularKronecker ℤ 2
          ((cochainModelComparison ℤ Ttop 2).hom
            (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
          (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
        let numerical := stableMapPolarizationDegreeProperty Y.over H n d
        letI := (stableMapEffectiveDescent Y N j n d).2.1.choose
        let Num := numerical.fullsubcategory
        letI := stableMapObjectProperty_isClosed Y.structureMap n
        ((d < 0 ∨ d = 0 ∧ n ≤ 2) →
          (∀ S : CSch, Nonempty S.left → IsEmpty (K.obj ⟨op S⟩)) ∧
          (∃ a : K.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk (initial.to Base)))),
            ∀ S : CSch, (a.app ⟨op S⟩).toFunctor.IsEquivalence) ∧
          (∀ (S : CSch) (x y : K.obj ⟨op S⟩), Nonempty (Unique (x ⟶ y))) ∧
          dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsProperStack X) := by
  intro F degree stable both K hG hs X N j _instCI H Ttop d numerical Num hd
  have hEmpty : ∀ S : CSch, Nonempty S.left → IsEmpty (K.obj ⟨op S⟩) := by
    intro S hS
    refine ⟨fun x => ?_⟩
    have hstable : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap x.obj.of.obj :=
      stableMapObjectProperty_prop_iff.mp
        (markedStableMapDegreeObjectProperty_prop_iff.mp x.property).2
    have hnum := homologicalDegreeComponent_numerical.{0} Y n β N j S x
    obtain ⟨hd0, he1⟩ := (boundedPolarizationEmbedding n d Y N j S ⟨x.obj, hstable⟩
      (fun Kk _ _ s => hnum Kk s)).1 hS
    have hd0' : 0 ≤ d := hd0
    have he1' : 1 ≤ 3 * d + (n : ℤ) - 2 := he1
    rcases hd with hlt | ⟨h0, hn2⟩
    · exact absurd hd0' (not_le.mpr hlt)
    · simp only [h0] at he1'
      omega
  have hCover : ∀ S : CSch, IsEmpty S.left →
      Sieve.ofArrows (fun i : Empty => Empty.elim i) (fun i : Empty => Empty.elim i) ∈
        (Scheme.fppfTopology.over Base) S := by
    intro S hSe
    haveI := hSe
    show Sieve.generate (Presieve.ofArrows _ _) ∈ _
    rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot, GrothendieckTopology.mem_over_iff]
    have hbot : (⊥ : Sieve S.left) ∈ Scheme.fppfTopology S.left :=
      Scheme.bot_mem_grothendieckTopology
        (P := @AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation) S.left
    simpa using hbot
  have hDesc : ∀ S : CSch, IsEmpty S.left →
      (K.toDescentData (S := S) (X := fun i : Empty => Empty.elim i)
        (fun i : Empty => Empty.elim i)).IsEquivalence := by
    intro S hSe
    haveI := hs
    exact Pseudofunctor.isEquivalence_toDescentData K _ (hCover S hSe)
  have hExists : ∀ S : CSch, IsEmpty S.left → Nonempty (K.obj ⟨op S⟩) := by
    intro S hSe
    have heq := hDesc S hSe
    haveI := heq
    let D : @Pseudofunctor.DescentData CSch _ K Empty S (fun i : Empty => Empty.elim i)
        (fun i : Empty => Empty.elim i) := by
      refine ⟨fun i => Empty.elim i, ?_, ?_, ?_, ?_⟩
      · intro Y q i₁ i₂ f₁ f₂ _ _
        exact Empty.elim i₁
      · intro Y' Y g q q' hq i₁ i₂ f₁ f₂ _ _ gf₁ gf₂ _ _
        exact Empty.elim i₁
      · intro Y q i g _
        exact Empty.elim i
      · intro Y q i₁ i₂ i₃ f₁ f₂ f₃ _ _ _
        exact Empty.elim i₁
    obtain ⟨x, -⟩ := (inferInstance : (K.toDescentData (S := S)
      (X := fun i : Empty => Empty.elim i)
        (fun i : Empty => Empty.elim i)).EssSurj).mem_essImage D
    exact ⟨x⟩
  have hUnique : ∀ (S : CSch) (x y : K.obj ⟨op S⟩), Nonempty (Unique (x ⟶ y)) := by
    intro S x y
    by_cases hne : Nonempty S.left
    · exact ((hEmpty S hne).false x).elim
    · have hSe : IsEmpty S.left := not_nonempty_iff.mp hne
      have heq := hDesc S hSe
      set T := K.toDescentData (S := S) (X := fun i : Empty => Empty.elim i)
        (fun i : Empty => Empty.elim i) with hT
      have hsub : Subsingleton (x ⟶ y) := by
        have hsubT : Subsingleton (T.obj x ⟶ T.obj y) :=
          ⟨fun φ ψ => Pseudofunctor.DescentData.hom_ext (fun i : Empty => Empty.elim i)⟩
        exact ⟨fun φ ψ => heq.faithful.map_injective (hsubT.elim (T.map φ) (T.map ψ))⟩
      have α₀ : T.obj x ≅ T.obj y :=
        Pseudofunctor.DescentData.isoMk (fun i : Empty => Empty.elim i)
          (fun Y' q i₁ i₂ f₁ f₂ _ _ => Empty.elim i₁)
      obtain ⟨f, hf⟩ := heq.full.map_surjective α₀.hom
      have hmi : IsIso (T.map f) := by
        rw [hf]
        exact Iso.isIso_hom α₀
      have hiso : IsIso f := isIso_of_fully_faithful T f
      exact ⟨{ default := (asIso f).hom, uniq := fun φ => hsub.elim φ _ }⟩
  have hSeOf : ∀ (S : CSch) (x : K.obj ⟨op S⟩), IsEmpty S.left := by
    intro S x
    by_contra hne
    exact (hEmpty S (not_isEmpty_iff.mp hne)).false x
  have hToE : ∀ (S : CSch) (x : K.obj ⟨op S⟩), S ⟶ Over.mk (initial.to Base) := by
    intro S x
    haveI := hSeOf S x
    have hinit : IsInitial S.left := AlgebraicGeometry.isInitialOfIsEmpty
    exact Over.homMk (hinit.to _) (hinit.hom_ext _ _)
  have hHomUnique : ∀ (S : CSch) (x : K.obj ⟨op S⟩)
      (f g : S ⟶ Over.mk (initial.to Base)), f = g := by
    intro S x f g
    haveI := hSeOf S x
    have hinit : IsInitial S.left := AlgebraicGeometry.isInitialOfIsEmpty
    exact Over.OverMorphism.ext (hinit.hom_ext _ _)
  let H : LocallyDiscrete CSchᵒᵖ ⥤ᵖ Cat.{0, 1} :=
    CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj (Over.mk (initial.to Base)))
  let ha : K.StrongTrans H :=
    { app := fun a => Functor.toCatHom { obj := fun x => ⟨⟨hToE a.as.unop x⟩⟩, map := fun {x y} _ => Pseudofunctor.ofPresheaf.homMk (hHomUnique _ x _ _), map_id := fun _ => Subsingleton.elim _ _, map_comp := fun _ _ => Subsingleton.elim _ _ }, naturality := fun f => Cat.Hom.isoMk (NatIso.ofComponents (fun M => Pseudofunctor.ofPresheaf.isoMk (by exact hHomUnique _ ((K.map f).toFunctor.obj M) _ _)) (fun _ => Subsingleton.elim _ _)), naturality_naturality := fun _ => by ext; exact Subsingleton.elim _ _, naturality_id := fun _ => by ext; exact Subsingleton.elim _ _, naturality_comp := fun _ _ => by ext; exact Subsingleton.elim _ _ }
  have hEquiv : ∀ S : CSch, (ha.app ⟨op S⟩).toFunctor.IsEquivalence := by
    intro S
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun {x y} f₁ f₂ _ => ((hUnique S x y).some.uniq f₁).trans
        ((hUnique S x y).some.uniq f₂).symm⟩
    · exact ⟨fun {x y} _ => ⟨(hUnique S x y).some.default, Subsingleton.elim _ _⟩⟩
    · refine ⟨fun t => ?_⟩
      have hSe : IsEmpty S.left := by
        by_contra hne
        obtain ⟨x⟩ := not_isEmpty_iff.mp hne
        exact AlgebraicGeometry.initial_isEmpty.false (t.down.as.left x)
      obtain ⟨x⟩ := hExists S hSe
      exact ⟨x, ⟨Pseudofunctor.ofPresheaf.isoMk (hHomUnique S x _ _)⟩⟩
  have hHG : ∀ U : CSchᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := fun U => inferInstance
  have hHS : H.IsStack (Scheme.fppfTopology.over Base) :=
    (Pseudofunctor.isStack_ofPresheaf_iff _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have hsep : IsSeparated (initial.to Base) :=
    Stacks.AlgebraicGeometry.isSeparated_of_isSeparated_source _
  haveI : IsSeparated (Over.mk (initial.to Base)).hom := hsep
  have hlft : LocallyOfFiniteType (initial.to Base) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)]
    exact RingHom.FiniteType.of_surjective _ fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  haveI : LocallyOfFiniteType (Over.mk (initial.to Base)).hom := hlft
  haveI : QuasiCompact (Over.mk (initial.to Base)).hom := by
    refine ⟨fun U _ _ => ?_⟩
    have hpre : (Over.mk (initial.to Base)).hom ⁻¹' U = ∅ :=
      Set.eq_empty_of_forall_notMem (fun x _ => AlgebraicGeometry.initial_isEmpty.false x)
    rw [hpre]
    exact isCompact_empty
  have hRep : IsSeparatedDMFiniteType (StackOver.ofSlice H hHG hHS) :=
    representedSliceDMFiniteType (Over.mk (initial.to Base)) ⟨H, hHG, hHS⟩ rfl
  have he : (StackOver.ofSliceMap hG hHG hs hHS ha).left.IsFiberwiseEquiv :=
    StackOver.ofSliceMap_isFiberwiseEquiv hG hHG hs hHS ha hEquiv
  have hSepX : dmFiniteTypeProperStacks.IsSeparatedStack X :=
    (equivalence_invariance (StackOver.ofSliceMap hG hHG hs hHS ha) he).2.2.1.mpr hRep.2.1
  have hFTX : dmFiniteTypeProperStacks.IsFiniteTypeStack X :=
    (equivalence_invariance (StackOver.ofSliceMap hG hHG hs hHS ha) he).1.mpr hRep.2.2
  have hDMX : dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X := by
    obtain ⟨e', he'⟩ := equivalence_invariance_inverse
      (StackOver.ofSliceMap hG hHG hs hHS ha) he
    obtain ⟨U, p, hpe, hps⟩ := hRep.1.exists_etale_atlas
    have heInst : ∀ a : LocallyDiscrete Scheme.{0}ᵒᵖ,
        ((e'.left).app a).toFunctor.IsEquivalence :=
      fun ⟨⟨W⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e'.left).mp he' W
    let eqv := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ e'.left heInst
    refine ⟨hFTX.1, U, p ≫ e'.left, ?_, ?_⟩
    · refine isRepresentableWith_comp_of_section (HoldsViaSome @Etale) p e'.left eqv.inv ?_
        eqv.counit ?_ hpe
      · intro b
        exact ⟨(heInst ⟨b⟩).full, (heInst ⟨b⟩).faithful⟩
      · intro W
        exact X.X.isGroupoid W
    · refine isRepresentableWith_comp_of_section (HoldsViaSome @Surjective) p e'.left eqv.inv ?_
        eqv.counit ?_ hps
      · intro b
        exact ⟨(heInst ⟨b⟩).full, (heInst ⟨b⟩).faithful⟩
      · intro W
        exact X.X.isGroupoid W
  obtain ⟨f, hf⟩ := stackOver_ofSlice_representablePoint (initial.to Base) H hHG hHS ⟨⟨𝟙 _⟩⟩
  have hfEquiv : f.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨fun {a b} φ₁ φ₂ _ => ?_⟩
      obtain ⟨⟨fa⟩⟩ := a
      obtain ⟨⟨fb⟩⟩ := b
      cases φ₁
      cases φ₂
      rfl
    · refine ⟨fun {a b} φ => ?_⟩
      obtain ⟨⟨fa⟩⟩ := a
      obtain ⟨⟨fb⟩⟩ := b
      have hSe : IsEmpty T := by
        by_contra hne
        obtain ⟨x⟩ := not_isEmpty_iff.mp hne
        exact AlgebraicGeometry.initial_isEmpty.false ((show T ⟶ (⊥_ Scheme.{0}) from fa) x)
      haveI := hSe
      have hinitT : IsInitial T := AlgebraicGeometry.isInitialOfIsEmpty
      have hfa : fa = fb := hinitT.hom_ext _ _
      subst hfa
      let y : Over.mk (fa ≫ initial.to Base) ⟶ Over.mk (initial.to Base) :=
        Over.homMk fa rfl
      have hEnd : ∀ {C D : Type 1} [Category.{0, 1} C] [Category.{0, 1} D] (I : C ⥤ D) [I.Full]
          (x : C) (hx : Subsingleton (x ⟶ x)) {z : D}, (z ≅ I.obj x) →
            Subsingleton (z ⟶ z) := by
        intro C D _ _ I _ x hx z e
        refine ⟨fun φ ψ => ?_⟩
        obtain ⟨u, hu⟩ := (inferInstance : I.Full).map_surjective (e.inv ≫ φ ≫ e.hom)
        obtain ⟨v, hv⟩ := (inferInstance : I.Full).map_surjective (e.inv ≫ ψ ≫ e.hom)
        have huv : u = v := hx.elim u v
        have hφ : φ = e.hom ≫ (e.inv ≫ φ ≫ e.hom) ≫ e.inv := by simp [Category.assoc]
        have hψ : ψ = e.hom ≫ (e.inv ≫ ψ ≫ e.hom) ≫ e.inv := by simp [Category.assoc]
        rw [hφ, hψ, ← hu, ← hv, huv]
      have hxsub : Subsingleton (((H.map y.op.toLoc).toFunctor.obj ⟨⟨𝟙 _⟩⟩) ⟶
          ((H.map y.op.toLoc).toFunctor.obj ⟨⟨𝟙 _⟩⟩)) := by
        refine ⟨fun a b => ?_⟩
        cases a
        cases b
        rfl
      have hzsub := hEnd (inclFibre (F := H) T (fa ≫ initial.to Base))
        ((H.map y.op.toLoc).toFunctor.obj ⟨⟨𝟙 _⟩⟩) hxsub (eqToIso (hf T _ y))
      refine ⟨𝟙 _, hzsub.elim _ _⟩
    · refine ⟨fun z => ?_⟩
      set g := SliceExtension.g z with hg
      set p : H.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq z).symm ▸ z.1.fiber with hp
      refine ⟨⟨⟨p.down.as.left⟩⟩, ⟨?_⟩⟩
      rw [hf T g p.down.as]
      have hp2 : (H.map p.down.as.op.toLoc).toFunctor.obj ⟨⟨𝟙 _⟩⟩ = p := by
        apply ULift.ext
        apply Discrete.ext
        show (yoneda.obj (Over.mk (initial.to Base))).map p.down.as.op (𝟙 _) = p.down.as
        simp
      rw [hp2]
      exact eqToIso (SliceExtension.mk_eta z)
  have hEq : schemeOverStack (Over.mk (initial.to Base)) =
      ⟨schemeStack (⊥_ Scheme.{0}), schemeStackMap (initial.to Base)⟩ := by
    congr 1
  haveI : IsProper (initial.to Base) := by
    refine (AlgebraicGeometry.isProper_iff _).mpr ⟨inferInstance, ⟨?_⟩, inferInstance⟩
    intro X' Y' i₁ i₂ f' _ U _
    have hpre : f'.base '' U = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨x, _, _⟩
      exact AlgebraicGeometry.initial_isEmpty.false (i₁.base x)
    rw [hpre]
    exact isClosed_empty
  haveI : IsProper (Over.mk (initial.to Base)).hom := inferInstanceAs (IsProper (initial.to Base))
  have hPropSch : dmFiniteTypeProperStacks.IsProperStack
      (⟨schemeStack (⊥_ Scheme.{0}), schemeStackMap (initial.to Base)⟩ : StackOver Base) :=
    schemeStackOver_isProper (Over.mk (initial.to Base))
  have hUC : dmFiniteTypeProperStacks.IsUniversallyClosedStack
      (StackOver.ofSlice H hHG hHS) := by
    apply (equivalence_invariance f hfEquiv).2.2.2.1.mp
    rw [hEq]
    exact hPropSch.2.2
  have hPropOfSlice : dmFiniteTypeProperStacks.IsProperStack (StackOver.ofSlice H hHG hHS) :=
    ⟨hRep.2.2, hRep.2.1, hUC⟩
  have hPropX : dmFiniteTypeProperStacks.IsProperStack X :=
    (equivalence_invariance (StackOver.ofSliceMap hG hHG hs hHS ha) he).2.2.2.2.1.mpr hPropOfSlice
  refine ⟨hEmpty, ⟨ha, hEquiv⟩, hUnique, hDMX, hSepX, hPropX⟩

end HodgeAtoms.HilbertGraph

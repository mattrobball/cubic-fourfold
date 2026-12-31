module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import StacksFrontier.CategoryTheory.FiberedCategory.CoGrothendieckMapEquivalence
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- If the functor `CoGrothendieck.map f` on total categories induced by a strong transformation
`f : F ⟶ G` is full and faithful, then every fibre component `(f.app ⟨op T⟩).toFunctor` is
fully faithful. -/
private theorem app_fullyFaithful_of_coGrothendieck_map
    {C : Type u} [Category.{v} C]
    {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (f : F.StrongTrans G)
    (hfull : (Pseudofunctor.CoGrothendieck.map f).Full)
    (hfaith : (Pseudofunctor.CoGrothendieck.map f).Faithful)
    (T : C) :
    Nonempty ((f.app ⟨op T⟩).toFunctor.FullyFaithful) := by
  let Mf := Pseudofunctor.CoGrothendieck.map f
  let fT := (f.app ⟨op T⟩).toFunctor
  have hfT_faith : fT.Faithful := by
    refine ⟨fun {x y} φ₁ φ₂ hφ => ?_⟩
    let A : F.CoGrothendieck := ⟨T, x⟩
    let B : F.CoGrothendieck := ⟨T, y⟩
    let idIso := (Cat.Hom.toNatIso (F.mapId ⟨op T⟩)).app y
    let m₁ : A ⟶ B := ⟨𝟙 T, φ₁ ≫ idIso.inv⟩
    let m₂ : A ⟶ B := ⟨𝟙 T, φ₂ ≫ idIso.inv⟩
    have hm : Mf.map m₁ = Mf.map m₂ := by
      have hfib : (Mf.map m₁).fiber = (Mf.map m₂).fiber := by
        show fT.map (φ₁ ≫ idIso.inv) ≫ (f.naturality (𝟙 T).op.toLoc).hom.toNatTrans.app y =
          fT.map (φ₂ ≫ idIso.inv) ≫ (f.naturality (𝟙 T).op.toLoc).hom.toNatTrans.app y
        rw [Functor.map_comp, Functor.map_comp, hφ]
      ext
      · rfl
      · exact hfib.trans (Category.comp_id _).symm
    have hEq : m₁ = m₂ := hfaith.map_injective hm
    have hfib : φ₁ ≫ idIso.inv = φ₂ ≫ idIso.inv := by
      injection hEq with _ hf
    exact (cancel_mono idIso.inv).mp hfib
  have hfT_full : fT.Full := by
    refine ⟨fun {x y} ψ => ?_⟩
    let A : F.CoGrothendieck := ⟨T, x⟩
    let B : F.CoGrothendieck := ⟨T, y⟩
    let idIso := (Cat.Hom.toNatIso (F.mapId ⟨op T⟩)).app y
    let natIso := (Cat.Hom.toNatIso (f.naturality (𝟙 T).op.toLoc)).app y
    let n : Mf.obj A ⟶ Mf.obj B := ⟨𝟙 T, ψ ≫ fT.map idIso.inv ≫ natIso.hom⟩
    obtain ⟨m, hm⟩ := hfull.map_surjective n
    have hbase : m.base = 𝟙 T := congrArg (fun k : Mf.obj A ⟶ Mf.obj B => k.base) hm
    let m' : A ⟶ B := ⟨𝟙 T, m.fiber ≫ eqToHom (by rw [hbase])⟩
    have hm_eq : m' = m := by
      cases m with | mk b fib =>
        dsimp only at hbase
        subst hbase
        simp [m']
    have hm' : Mf.map m' = n := hm_eq.symm ▸ hm
    have hfib : fT.map m'.fiber ≫ natIso.hom = ψ ≫ fT.map idIso.inv ≫ natIso.hom := by
      injection hm' with _ hf
    have hfib' : fT.map m'.fiber = ψ ≫ fT.map idIso.inv :=
      (cancel_mono natIso.hom).mp (hfib.trans (Category.assoc ψ _ _).symm)
    refine ⟨m'.fiber ≫ idIso.hom, ?_⟩
    exact (fT.map_comp m'.fiber idIso.hom).trans <|
      (congrArg (· ≫ fT.map idIso.hom) hfib').trans <|
      (Category.assoc ψ _ _).trans <|
      (congrArg (ψ ≫ ·) ((fT.map_comp idIso.inv idIso.hom).symm.trans <|
        (congrArg fT.map idIso.inv_hom_id).trans (fT.map_id y))).trans
      (Category.comp_id ψ)
  exact ⟨@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ fT hfT_full hfT_faith⟩

/-- A fibrewise fully faithful strong transformation of slice stacks extends via
`StackOver.ofSliceMap` to a fibrewise fully faithful morphism of stacks over all schemes. -/
private theorem ofSliceMap_app_fullyFaithful
    {B : Scheme.{u}}
    {K Z : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hK : ∀ U : (Over B)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩)) (hKs : K.IsStack (Scheme.fppfTopology.over B))
    (hZ : ∀ U : (Over B)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)) (hZs : Z.IsStack (Scheme.fppfTopology.over B))
    (inc : K.StrongTrans Z)
    (hinc : ∀ S : Over B, Nonempty ((inc.app ⟨op S⟩).toFunctor.FullyFaithful))
    (T : Scheme.{u}) :
    Nonempty (((StackOver.ofSliceMap hK hZ hKs hZs inc).left.app ⟨op T⟩).toFunctor.FullyFaithful) := by
  open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
  let f : (sliceExtension K).StrongTrans (sliceExtension Z) :=
    (StackOver.ofSliceMap hK hZ hKs hZs inc).left
  have hK_eq : (sliceExtensionTotalComparison K).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence K
  have hZ_eq : (sliceExtensionTotalComparison Z).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence Z
  have hinc_faith : ∀ a, (inc.app a).toFunctor.Faithful := fun a =>
    (Classical.choice (hinc a.as.unop)).faithful
  have hinc_full : ∀ a, (inc.app a).toFunctor.Full := fun a =>
    (Classical.choice (hinc a.as.unop)).full
  have hMinc_faith : (Pseudofunctor.CoGrothendieck.map inc).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.faithful_map inc hinc_faith
  have hMinc_full : (Pseudofunctor.CoGrothendieck.map inc).Full :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.full_map inc hinc_full hinc_faith
  obtain ⟨e, _he⟩ := StackOver.ofSliceMap_comparison hK hZ hKs hZs inc
  let Mf : (sliceExtension K).CoGrothendieck ⥤ (sliceExtension Z).CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map f
  have hcomp_faith : (Mf ⋙ sliceExtensionTotalComparison Z).Faithful :=
    @Functor.Faithful.of_iso _ _ _ _ _ _
      (@Functor.Faithful.comp _ _ _ _ _ _ _ _ hK_eq.faithful hMinc_faith) e.symm
  have hcomp_full : (Mf ⋙ sliceExtensionTotalComparison Z).Full :=
    @Functor.Full.of_iso _ _ _ _ _ _
      (@Functor.Full.comp _ _ _ _ _ _ _ _ hK_eq.full hMinc_full) e.symm
  have hMf_faith : Mf.Faithful :=
    @Functor.Faithful.of_comp _ _ _ _ _ _ Mf (sliceExtensionTotalComparison Z) hcomp_faith
  have hMf_full : Mf.Full :=
    @Functor.Full.of_comp_faithful _ _ _ _ _ _ Mf (sliceExtensionTotalComparison Z)
      hcomp_full hZ_eq.faithful
  exact app_fullyFaithful_of_coGrothendieck_map f hMf_full hMf_faith T

/-- Postcomposing a pair of morphisms `a, b : h_T ⟶ X` with a fibrewise fully faithful morphism
`f : X ⟶ Y` preserves any algebraic-space representation `SpaceRep a b`, keeping the same
representing space and projections to `h_T`. -/
private noncomputable def spaceRepPostcomp
    {X Y : SchPseudofunctor.{u}}
    (f : X.StrongTrans Y)
    (hf : ∀ b : Scheme.{u}ᵒᵖ, Nonempty ((f.app ⟨b⟩).toFunctor.FullyFaithful))
    {T : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans X}
    (R : SpaceRep a b) :
    SpaceRep (a.vcomp f) (b.vcomp f) :=
  spaceRep_transport (Iso.refl _) (Iso.refl _) (fun c => Classical.choice (hf c)) R

/-- The Deligne–Mumford property transfers across a fully faithful stack morphism over a general
base whose essential image is cut out by open subschemes on every test scheme. -/
private theorem clopenSubstack_dm_transfer
    {B : Scheme}
    (K Z : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hK : ∀ U : (Over B)ᵒᵖ, IsGroupoid (K.obj ⟨U⟩)) (hKs : K.IsStack (Scheme.fppfTopology.over B))
    (hZ : ∀ U : (Over B)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)) (hZs : Z.IsStack (Scheme.fppfTopology.over B))
    (inc : K.StrongTrans Z)
    (hinc : ∀ S : Over B, Nonempty ((inc.app ⟨op S⟩).toFunctor.FullyFaithful))
    (hopen : ∀ (S : Over B) (x : Z.obj ⟨op S⟩), ∃ U : S.left.Opens,
      ∀ (T : Over B) (a : T ⟶ S),
        (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅
          (Z.map a.op.toLoc).toFunctor.obj x)) ↔ Set.range a.left ⊆ U)
    (hA : IsAlgebraicStack (StackOver.ofSlice K hK hKs).X) :
    dmFiniteTypeProperStacks.IsDeligneMumfordStack (StackOver.ofSlice Z hZ hZs).X →
      dmFiniteTypeProperStacks.IsDeligneMumfordStack (StackOver.ofSlice K hK hKs).X := by
  intro hDM
  let _ := hopen
  let f := (StackOver.ofSliceMap hK hZ hKs hZs inc).left
  have hf : ∀ b : Scheme.{0}ᵒᵖ, Nonempty ((f.app ⟨b⟩).toFunctor.FullyFaithful) :=
    fun b => ofSliceMap_app_fullyFaithful hK hKs hZ hZs inc hinc b.unop
  apply etale_atlas_of_unramified_diagonal _ hA
  intro T a b R
  let R' := spaceRepPostcomp f hf R
  have hs : R'.toSource = R.toSource := by ext c x; rfl
  have hb : R'.toBase = R.toBase := by ext c x; rfl
  have hres := unramified_diagonal_of_dm _ hDM T (a.vcomp f) (b.vcomp f) R'
  have htrans : ∀ {s₁ b₁ s₂ b₂ : R.space ⟶ yoneda.obj T}, s₁ = s₂ → b₁ = b₂ →
      (∃ π : EtalePresentation (equalizer s₁ b₁),
        FormallyUnramified (yoneda.preimage (π.a ≫ equalizer.ι s₁ b₁ ≫ b₁)) ∧
          LocallyOfFiniteType (yoneda.preimage (π.a ≫ equalizer.ι s₁ b₁ ≫ b₁))) →
      (∃ π : EtalePresentation (equalizer s₂ b₂),
        FormallyUnramified (yoneda.preimage (π.a ≫ equalizer.ι s₂ b₂ ≫ b₂)) ∧
          LocallyOfFiniteType (yoneda.preimage (π.a ≫ equalizer.ι s₂ b₂ ≫ b₂))) := by
    rintro _ _ _ _ rfl rfl h; exact h
  exact htrans hs hb hres

/-- Separatedness transfers across a fully faithful stack morphism whose essential image is cut
out by open subschemes on every test scheme. -/
private theorem clopenSubstack_separated_transfer
    (K Z : LocallyDiscrete CSchᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hK : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩)) (hKs : K.IsStack (Scheme.fppfTopology.over Base))
    (hZ : ∀ U : CSchᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)) (hZs : Z.IsStack (Scheme.fppfTopology.over Base))
    (inc : K.StrongTrans Z)
    (hinc : ∀ S : CSch, Nonempty ((inc.app ⟨op S⟩).toFunctor.FullyFaithful))
    (hopen : ∀ (S : CSch) (x : Z.obj ⟨op S⟩), ∃ U : S.left.Opens,
      ∀ (T : CSch) (a : T ⟶ S),
        (inc.app ⟨op T⟩).toFunctor.essImage ((Z.map a.op.toLoc).toFunctor.obj x) ↔
          Set.range a.left ⊆ U)
    (hA : IsAlgebraicStack (StackOver.ofSlice K hK hKs).X) :
    dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofSlice Z hZ hZs) →
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofSlice K hK hKs) := by
  intro hsep
  let _ := hopen
  let fm := StackOver.ofSliceMap hK hZ hKs hZs inc
  have hf : ∀ b : Scheme.{0}ᵒᵖ, Nonempty ((fm.left.app ⟨b⟩).toFunctor.FullyFaithful) :=
    fun b => ofSliceMap_app_fullyFaithful hK hKs hZ hZs inc hinc b.unop
  refine ⟨hA, fun T a b hstr R => ?_⟩
  have hstr' : (StackOver.ofSlice Z hZ hZs).str
        (((a.vcomp fm.left).app (.mk (op T))).toFunctor.obj
          (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      (StackOver.ofSlice Z hZ hZs).str
        (((b.vcomp fm.left).app (.mk (op T))).toFunctor.obj
          (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
    change (StackOver.ofSlice Z hZ hZs).str ((fm.left.app (.mk (op T))).toFunctor.obj _) =
      (StackOver.ofSlice Z hZ hZs).str ((fm.left.app (.mk (op T))).toFunctor.obj _)
    rw [fm.str_app, fm.str_app]
    exact hstr
  let R' := spaceRepPostcomp fm.left hf R
  have hs : R'.toSource = R.toSource := by ext c x; rfl
  have hb : R'.toBase = R.toBase := by ext c x; rfl
  have hres := hsep.2 T (a.vcomp fm.left) (b.vcomp fm.left) hstr' R'
  have htrans : ∀ {s₁ b₁ s₂ b₂ : R.space ⟶ yoneda.obj T}, s₁ = s₂ → b₁ = b₂ →
      IsProperHom (equalizer.ι s₁ b₁ ≫ b₁) → IsProperHom (equalizer.ι s₂ b₂ ≫ b₂) := by
    rintro _ _ _ _ rfl rfl h; exact h
  exact htrans hs hb hres

/-- A fibrewise fully faithful morphism of stacks whose essential image on every scheme-valued
object is cut out by an open and closed subset induces a closed map on point spaces. -/
private theorem isClosedMap_stackPointsMap_of_clopen
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (hff : ∀ U : Scheme.{u}, Nonempty ((φ.app ⟨op U⟩).toFunctor.FullyFaithful))
    (hclopen : ∀ (S : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ U : S.Opens, IsClosed (U : Set S) ∧
        ∀ (W : Scheme.{u}) (a : W ⟶ S),
          (φ.app ⟨op W⟩).toFunctor.essImage
            ((Y.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj y) ↔
            Set.range a ⊆ U) :
    @IsClosedMap (StackPoints X) (StackPoints Y)
      (StackPoints.instTopologicalSpace X) (StackPoints.instTopologicalSpace Y)
      (stackPointsMap φ) := by
  intro C hC
  have hcompl : @IsOpen (StackPoints Y) (StackPoints.instTopologicalSpace Y)
      (stackPointsMap φ '' C)ᶜ := by
    rw [StackPoints.isOpen_iff_ofScheme]
    intro S p
    rw [Set.preimage_compl, isOpen_compl_iff]
    let y₀ : Y.toSchPseudofunctor.obj ⟨op S⟩ :=
      (p.app ⟨op S⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)
    obtain ⟨U, hU_closed, hU_iff⟩ := hclopen S y₀
    have hU_range : Set.range U.ι ⊆ (U : Set S) := by
      rintro _ ⟨u, rfl⟩
      have hval : U.ι u = u.1 := U.ι_apply u
      exact hval.symm ▸ u.2
    obtain ⟨xU, ⟨eU⟩⟩ := (hU_iff (U : Scheme.{u}) U.ι).mpr hU_range
    let q : StackInGroupoids.Hom (schemeStack (U : Scheme.{u})) X :=
      (StackInGroupoids.yonedaEquiv (U : Scheme.{u}) X).inverse.obj xU
    have hq_ev : (q.app ⟨op (U : Scheme.{u})⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete ((U : Scheme.{u}) ⟶ (U : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩) ≅ xU :=
      (StackInGroupoids.yonedaEquiv (U : Scheme.{u}) X).counitIso.app xU
    have hq_point : ∀ u : (U : Scheme.{u}),
        stackPointsMap φ (StackPoints.ofScheme q u) = StackPoints.ofScheme p (U.ι u) := by
      intro u
      rw [stackPointsMap_ofScheme_comp]
      let K : Type u := (U : Scheme.{u}).residueField u
      let L : Scheme.{u} := Spec (CommRingCat.of K)
      have hL : IsSpecOfField L := ⟨CommRingCat.of K, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let t : L ⟶ S := (U : Scheme.{u}).fromSpecResidueField u ≫ U.ι
      have ht : t (IsLocalRing.closedPoint K) = U.ι u :=
        congrArg U.ι ((U : Scheme.{u}).fromSpecResidueField_apply u (IsLocalRing.closedPoint K))
      have hfact : ∃ i : L ⟶ Spec (S.residueField (U.ι u)),
          i ≫ S.fromSpecResidueField (U.ι u) = t := by
        generalize hs : U.ι u = s at ht ⊢
        subst ht
        exact ⟨Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t)),
          Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S t⟩
      obtain ⟨i, hi⟩ := hfact
      let iso1 : ((q.vcomp φ).app ⟨op (U : Scheme.{u})⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((U : Scheme.{u}) ⟶ (U : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩) ≅
          (Y.toSchPseudofunctor.map U.ι.op.toLoc).toFunctor.obj y₀ :=
        (φ.app ⟨op (U : Scheme.{u})⟩).toFunctor.mapIso hq_ev ≪≫ eU
      let iso2 : (Y.toSchPseudofunctor.map ((U : Scheme.{u}).fromSpecResidueField u).op.toLoc).toFunctor.obj
            (((q.vcomp φ).app ⟨op (U : Scheme.{u})⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((U : Scheme.{u}) ⟶ (U : Scheme.{u}))) from ⟨⟨𝟙 _⟩⟩)) ≅
          (Y.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y₀ :=
        (Y.toSchPseudofunctor.map ((U : Scheme.{u}).fromSpecResidueField u).op.toLoc).toFunctor.mapIso iso1 ≪≫
          ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp U.ι.op.toLoc
            ((U : Scheme.{u}).fromSpecResidueField u).op.toLoc)).symm.app y₀)
      let iso3 : (Y.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj y₀ ≅
          (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((Y.toSchPseudofunctor.map (S.fromSpecResidueField (U.ι u)).op.toLoc).toFunctor.obj y₀) :=
        eqToIso (by rw [← hi]; rfl) ≪≫
          ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp
            (S.fromSpecResidueField (U.ι u)).op.toLoc i.op.toLoc)).app y₀)
      exact StackPoints.mk_eq_of_pullback_iso hL
        ⟨S.residueField (U.ι u), Field.toIsField _, ⟨Iso.refl _⟩⟩ hL (𝟙 L) i
        (((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op L⟩)).app _) ≪≫ iso2 ≪≫ iso3)
    have hφ_inj : Function.Injective (stackPointsMap φ) :=
      stackPointsMap_injective_of_fullyFaithful φ (fun W => Classical.choice (hff W))
    have hmem_U : ∀ s : S, StackPoints.ofScheme p s ∈ stackPointsMap φ '' C → s ∈ (U : Set S) := by
      rintro s ⟨z, _hzC, hz_eq⟩
      obtain ⟨⟨aS, haS, ax⟩, rfl⟩ := StackPoints.exists_rep z
      change stackPointsMap φ (Quot.mk _ ⟨aS, haS, ax⟩ : StackPoints X) =
        StackPoints.ofScheme p s at hz_eq
      rw [stackPointsMap_mk] at hz_eq
      have hEqv : _root_.Equivalence (StackPoints.Rel (X := Y)) :=
        ⟨fun w => StackPoints.rel_iff.mpr ⟨w.S, w.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩,
          fun {_ _} h => by
            obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
            exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩,
          fun {_ _ _} h₁ h₂ => StackPoints.rel_iff.mpr
            (StackPoints.rel_trans (StackPoints.rel_iff.mp h₁) (StackPoints.rel_iff.mp h₂))⟩
      have hrel : StackPoints.Rel
          ⟨aS, haS, (φ.app ⟨op aS⟩).toFunctor.obj ax⟩
          ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (Y.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj y₀⟩ :=
        hEqv.eqvGen_iff.mp
          (Relation.EqvGen.mono (fun c d hab => StackPoints.rel_iff.mpr hab) _ _
            (Quot.eqvGen_exact hz_eq))
      obtain ⟨L, hL, j, i, ⟨τ⟩⟩ := StackPoints.rel_iff.mp hrel
      let a' : L ⟶ S := i ≫ S.fromSpecResidueField s
      have hlift : (φ.app ⟨op L⟩).toFunctor.essImage
          ((Y.toSchPseudofunctor.map a'.op.toLoc).toFunctor.obj y₀) := by
        refine ⟨(X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj ax, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app ax ≪≫ τ ≪≫
          ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp
            (S.fromSpecResidueField s).op.toLoc i.op.toLoc)).symm.app y₀)
      have hrange : Set.range a' ⊆ (U : Set S) := (hU_iff L a').mp hlift
      obtain ⟨F, hF, ⟨eF⟩⟩ := hL
      obtain ⟨m, hm⟩ := @Ideal.exists_maximal F _ hF.nontrivial
      let l : L := eF.inv ⟨m, hm.isPrime⟩
      have hsl : a' l = s := S.fromSpecResidueField_apply s (i l)
      exact hsl ▸ hrange ⟨l, rfl⟩
    have hset : (StackPoints.ofScheme p) ⁻¹' (stackPointsMap φ '' C) =
        Subtype.val '' ((StackPoints.ofScheme q) ⁻¹' C) := by
      ext s
      constructor
      · intro hs
        have hsU : s ∈ (U : Set S) := hmem_U s hs
        let u : (U : Scheme.{u}) := ⟨s, hsU⟩
        refine ⟨u, ?_, rfl⟩
        have hval : U.ι u = s := U.ι_apply u
        have hEq : stackPointsMap φ (StackPoints.ofScheme q u) =
            StackPoints.ofScheme p s := by
          rw [hq_point u, hval]
        obtain ⟨z, hzC, hz_eq⟩ := hs
        have hz' : StackPoints.ofScheme q u = z := hφ_inj (hEq.trans hz_eq.symm)
        show StackPoints.ofScheme q u ∈ C
        rw [hz']
        exact hzC
      · rintro ⟨u, huC, rfl⟩
        change StackPoints.ofScheme p u.1 ∈ stackPointsMap φ '' C
        rw [← U.ι_apply u, ← hq_point u]
        exact ⟨StackPoints.ofScheme q u, huC, rfl⟩
    rw [hset]
    have hD_closed : IsClosed ((StackPoints.ofScheme q) ⁻¹' C) := by
      rw [← isOpen_compl_iff]
      exact StackPoints.isOpen_iff_ofScheme.mp hC.isOpen_compl (U : Scheme.{u}) q
    exact hU_closed.isClosedMap_subtypeVal _ hD_closed
  exact isOpen_compl_iff.mp hcompl

/-- Universal closedness transfers across a fully faithful stack morphism whose essential image is
cut out by open and closed subschemes on every test scheme. -/
private theorem clopenSubstack_universallyClosed_transfer
    (K Z : LocallyDiscrete CSchᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hK : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩)) (hKs : K.IsStack (Scheme.fppfTopology.over Base))
    (hZ : ∀ U : CSchᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)) (hZs : Z.IsStack (Scheme.fppfTopology.over Base))
    (inc : K.StrongTrans Z)
    (hinc : ∀ S : CSch, Nonempty ((inc.app ⟨op S⟩).toFunctor.FullyFaithful))
    (hclopen : ∀ (S : CSch) (x : Z.obj ⟨op S⟩), ∃ U : S.left.Opens, IsClosed (U : Set S.left) ∧
      ∀ (T : CSch) (a : T ⟶ S),
        (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅
          (Z.map a.op.toLoc).toFunctor.obj x)) ↔ Set.range a.left ⊆ U) :
    dmFiniteTypeProperStacks.IsUniversallyClosedStack (StackOver.ofSlice Z hZ hZs) →
      dmFiniteTypeProperStacks.IsUniversallyClosedStack (StackOver.ofSlice K hK hKs) := by
  open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
  intro huc T
  let XK := StackOver.ofSlice K hK hKs
  let XZ := StackOver.ofSlice Z hZ hZs
  let fm : StackOver.Hom XK XZ := StackOver.ofSliceMap hK hZ hKs hZs inc
  have hfm_ff : ∀ U : Scheme.{0}, Nonempty ((fm.left.app ⟨op U⟩).toFunctor.FullyFaithful) :=
    ofSliceMap_app_fullyFaithful hK hKs hZ hZs inc hinc
  obtain ⟨eComp, heComp⟩ := StackOver.ofSliceMap_comparison hK hZ hKs hZs inc
  let tMap : StackInGroupoids.Hom (schemeStack T.left) (schemeStack Base) :=
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map T.hom)
  let BK := twoFibreProductStack XK.toBase tMap
  let BZ := twoFibreProductStack XZ.toBase tMap
  let fstK : BK.toSchPseudofunctor ⟶ XK.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} XK.toBase tMap
  let sndK : BK.toSchPseudofunctor ⟶ (schemeStack T.left).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} XK.toBase tMap
  let θ : @Iso (BK.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor) _
      ((fstK.vcomp fm.left).vcomp XZ.toBase) (sndK.vcomp tMap) :=
    @eqToIso (BK.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor) _
      ((fstK.vcomp fm.left).vcomp XZ.toBase) (sndK.vcomp tMap)
      (strongTrans_eq_of_pt fun S c => by
        have h1 : XZ.str ((fm.left.app ⟨op S⟩).toFunctor.obj c.fst) = XK.str c.fst :=
          fm.str_app S c.fst
        have h2 : XK.str c.fst = pt (yoneda.obj T.left) c.snd ≫ T.hom :=
          hom_eq (yoneda.obj Base) c.iso.hom
        exact h1.trans h2)
  let φ : StackInGroupoids.Hom BK BZ :=
    twoFibreProductLift.{0, 1} XZ.toBase tMap (fstK.vcomp fm.left) sndK θ
  have hφ_ff : ∀ U : Scheme.{0}, Nonempty ((φ.app ⟨op U⟩).toFunctor.FullyFaithful) := by
    intro U
    have ff := Classical.choice (hfm_ff U)
    have hfaith : ((φ.app ⟨op U⟩).toFunctor).Faithful := by
      refine ⟨fun {c₁ c₂} m₁ m₂ hm => ?_⟩
      apply CategoricalPullback.Hom.ext
      · exact ff.map_injective (congrArg (fun k => k.fst) hm)
      · exact congrArg (fun k => k.snd) hm
    have hfull : ((φ.app ⟨op U⟩).toFunctor).Full := by
      refine ⟨fun {c₁ c₂} n => ?_⟩
      refine ⟨{ fst := ff.preimage n.fst, snd := n.snd, w := Discrete.hom_eq }, ?_⟩
      apply CategoricalPullback.Hom.ext
      · exact ff.map_preimage n.fst
      · rfl
    exact ⟨@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ ((φ.app ⟨op U⟩).toFunctor) hfull hfaith⟩
  have hφ_clopen : ∀ (S : Scheme.{0}) (c₀ : BZ.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ U : S.Opens, IsClosed (U : Set S) ∧
        ∀ (W : Scheme.{0}) (a : W ⟶ S),
          (∃ d : BK.toSchPseudofunctor.obj ⟨op W⟩,
            Nonempty ((φ.app ⟨op W⟩).toFunctor.obj d ≅
              (BZ.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀)) ↔
            Set.range a ⊆ U := by
    intro S c₀
    let z₀ : (totalProj Z).Fiber S := c₀.fst
    let g₀ : S ⟶ Base := SliceExtension.g z₀
    let x₀ : Z.obj ⟨op (Over.mk g₀)⟩ := (SliceExtension.base_eq z₀).symm ▸ z₀.1.fiber
    obtain ⟨U, hU_closed, hU_iff⟩ := hclopen (Over.mk g₀) x₀
    refine ⟨U, hU_closed, fun W a => ?_⟩
    let aOver : Over.mk (a ≫ g₀) ⟶ Over.mk g₀ := Over.homMk a rfl
    have heq_left : ∀ {u v : Over Base} (h : u = v),
        (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
      rintro u _ rfl; rfl
    constructor
    · rintro ⟨d, ⟨α⟩⟩
      have hα_fst : (fm.left.app ⟨op W⟩).toFunctor.obj d.fst ≅
          (XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst :=
        { hom := α.hom.fst, inv := α.inv.fst,
          hom_inv_id := congrArg (fun k => k.fst) α.hom_inv_id,
          inv_hom_id := congrArg (fun k => k.fst) α.inv_hom_id }
      have hdg : SliceExtension.g (d.fst : (totalProj K).Fiber W) = a ≫ g₀ := by
        have h1 : SliceExtension.g ((fm.left.app ⟨op W⟩).toFunctor.obj d.fst : (totalProj Z).Fiber W) =
            SliceExtension.g (d.fst : (totalProj K).Fiber W) := fm.str_app W d.fst
        have h2 : SliceExtension.g ((fm.left.app ⟨op W⟩).toFunctor.obj d.fst : (totalProj Z).Fiber W) =
            SliceExtension.g ((XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst :
              (totalProj Z).Fiber W) := SliceExtension.g_eq_of_hom hα_fst.hom
        have h3 : SliceExtension.g ((XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst :
            (totalProj Z).Fiber W) = a ≫ g₀ := SliceExtension.pullObj_g a z₀
        exact h1.symm.trans (h2.trans h3)
      let y₀ : K.obj ⟨op (Over.mk (a ≫ g₀))⟩ :=
        hdg ▸ (SliceExtension.base_eq (d.fst : (totalProj K).Fiber W)).symm ▸ d.fst.1.fiber
      have hmk : SliceExtension.mk (a ≫ g₀) y₀ = d.fst :=
        SliceExtension.mk_eta' (d.fst : (totalProj K).Fiber W) hdg
      have hinc_mem : ∃ y : K.obj ⟨op (Over.mk (a ≫ g₀))⟩,
          Nonempty ((inc.app ⟨op (Over.mk (a ≫ g₀))⟩).toFunctor.obj y ≅
            (Z.map aOver.op.toLoc).toFunctor.obj x₀) := by
        refine ⟨y₀, ⟨?_⟩⟩
        let A : (sliceExtension K).CoGrothendieck := ⟨W, SliceExtension.mk (a ≫ g₀) y₀⟩
        let eA := eComp.app A
        have heA := heComp A
        have hα_mk : (fm.left.app ⟨op W⟩).toFunctor.obj (SliceExtension.mk (a ≫ g₀) y₀) ≅
            (XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst :=
          (fm.left.app ⟨op W⟩).toFunctor.mapIso (eqToIso hmk) ≪≫ hα_fst
        let ν : (Pseudofunctor.CoGrothendieck.map inc).obj
              ((sliceExtensionTotalComparison K).obj A) ⟶
            ((XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst).1 :=
          eA.inv ≫ hα_mk.hom.1
        have hν_base : ν.base = 𝟙 (Over.mk (a ≫ g₀)) := by
          ext
          have hdom : ((fm.left.app ⟨op W⟩).toFunctor.obj (SliceExtension.mk (a ≫ g₀) y₀)).1.base =
              Over.mk (a ≫ g₀) :=
            @IsHomLift.domain_eq _ _ _ _ (Pseudofunctor.CoGrothendieck.forget Z)
              _ _ _ _ _ eA.hom heA
          have hfac := @IsHomLift.fac _ _ _ _ (Pseudofunctor.CoGrothendieck.forget Z)
            _ _ _ _ _ eA.hom heA
          have heA_left : eqToHom (congrArg Comma.left hdom.symm) ≫ eA.hom.base.left = 𝟙 W := by
            have := congrArg Over.Hom.left hfac
            simp only [Over.comp_left, Over.id_left, heq_left] at this
            exact this.symm
          have hα_fac := @IsHomLift.fac _ _ _ _ (totalProj Z) _ _ _ _ _ hα_mk.hom.1 hα_mk.hom.2
          have hα_left1 : eqToHom (congrArg Comma.left hdom.symm) ≫ hα_mk.hom.1.base.left = 𝟙 W := by
            change 𝟙 W = eqToHom (congrArg Comma.left hdom.symm) ≫
              hα_mk.hom.1.base.left ≫ eqToHom rfl at hα_fac
            rw [eqToHom_refl, Category.comp_id] at hα_fac
            exact hα_fac.symm
          have hsame : hα_mk.hom.1.base.left = eA.hom.base.left :=
            (cancel_epi (eqToHom (congrArg Comma.left hdom.symm))).mp (hα_left1.trans heA_left.symm)
          have hcomp : eA.inv.base ≫ eA.hom.base = 𝟙 (Over.mk (a ≫ g₀)) :=
            congrArg Pseudofunctor.CoGrothendieck.Hom.base eA.inv_hom_id
          have hleft : eA.inv.base.left ≫ eA.hom.base.left = 𝟙 W := congrArg Over.Hom.left hcomp
          change eA.inv.base.left ≫ hα_mk.hom.1.base.left = 𝟙 W
          rw [hsame]
          exact hleft
        let homZ : (inc.app ⟨op (Over.mk (a ≫ g₀))⟩).toFunctor.obj y₀ ⟶
            (Z.map aOver.op.toLoc).toFunctor.obj x₀ :=
          ν.fiber ≫ eqToHom (by rw [hν_base]; rfl) ≫
            ((Z.mapId ⟨op (Over.mk (a ≫ g₀))⟩).hom.toNatTrans.app _)
        have hIsoZ : IsIso homZ :=
          @IsGroupoid.all_isIso (Z.obj ⟨op (Over.mk (a ≫ g₀))⟩) _ (hZ _) _ _ homZ
        exact @asIso _ _ _ _ homZ hIsoZ
      exact (hU_iff (Over.mk (a ≫ g₀)) aOver).mp hinc_mem
    · intro hrange
      obtain ⟨y₀, ⟨β⟩⟩ := (hU_iff (Over.mk (a ≫ g₀)) aOver).mpr hrange
      let y : (totalProj K).Fiber W := SliceExtension.mk (a ≫ g₀) y₀
      let A : (sliceExtension K).CoGrothendieck := ⟨W, y⟩
      let eA := eComp.app A
      have heA := heComp A
      let mβ : (Pseudofunctor.CoGrothendieck.map inc).obj
            ((sliceExtensionTotalComparison K).obj A) ⟶
          ((XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst).1 :=
        ⟨𝟙 (Over.mk (a ≫ g₀)), β.hom ≫ ((Z.mapId ⟨op (Over.mk (a ≫ g₀))⟩).inv.toNatTrans.app _)⟩
      let μ : ((fm.left.app ⟨op W⟩).toFunctor.obj y).1 ⟶
          ((XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst).1 :=
        eA.hom ≫ mβ
      have hμ_lift : (totalProj Z).IsHomLift (𝟙 W) μ := by
        have hdom : ((fm.left.app ⟨op W⟩).toFunctor.obj y).1.base = Over.mk (a ≫ g₀) :=
          @IsHomLift.domain_eq _ _ _ _ (Pseudofunctor.CoGrothendieck.forget Z)
            _ _ _ _ _ eA.hom heA
        have hfac := @IsHomLift.fac _ _ _ _ (Pseudofunctor.CoGrothendieck.forget Z)
          _ _ _ _ _ eA.hom heA
        have heA_left : eqToHom (congrArg Comma.left hdom.symm) ≫ eA.hom.base.left = 𝟙 W := by
          have := congrArg Over.Hom.left hfac
          simp only [Over.comp_left, Over.id_left, heq_left] at this
          exact this.symm
        refine IsHomLift.of_fac (p := totalProj Z) (𝟙 W) μ
          ((fm.left.app ⟨op W⟩).toFunctor.obj y).2
          ((XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst).2 ?_
        change 𝟙 W = eqToHom (congrArg Comma.left hdom.symm) ≫ (eA.hom.base.left ≫ 𝟙 W) ≫ 𝟙 W
        simp only [Category.comp_id]
        exact heA_left.symm
      let homFib : (fm.left.app ⟨op W⟩).toFunctor.obj y ⟶
          (XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst :=
        ⟨μ, hμ_lift⟩
      have hIsoFib : IsIso homFib :=
        @IsGroupoid.all_isIso _ _ (XZ.X.isGroupoid W) _ _ homFib
      let isoFib : (fm.left.app ⟨op W⟩).toFunctor.obj y ≅
          (XZ.X.toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.fst :=
        @asIso _ _ _ _ homFib hIsoFib
      let sndW : (schemeStack T.left).toSchPseudofunctor.obj ⟨op W⟩ :=
        ((schemeStack T.left).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj c₀.snd
      have hstr_eq : XK.str y = pt (yoneda.obj T.left) sndW ≫ T.hom := by
        have h1 : XK.str y = a ≫ g₀ := SliceExtension.mk_g (a ≫ g₀) y₀
        have h2 : g₀ = pt (yoneda.obj T.left) c₀.snd ≫ T.hom :=
          hom_eq (yoneda.obj Base) c₀.iso.hom
        rw [h1, h2]
        exact (Category.assoc a (pt (yoneda.obj T.left) c₀.snd) T.hom).symm
      let d : BK.toSchPseudofunctor.obj ⟨op W⟩ :=
        { fst := y
          snd := sndW
          iso := eqToIso (by
            apply ULift.ext
            apply Discrete.ext
            exact hstr_eq) }
      refine ⟨d, ⟨?_⟩⟩
      exact
        { hom := { fst := isoFib.hom, snd := 𝟙 sndW, w := Discrete.hom_eq }
          inv := { fst := isoFib.inv, snd := 𝟙 sndW, w := Discrete.hom_eq }
          hom_inv_id := CategoricalPullback.Hom.ext isoFib.hom_inv_id (Category.id_comp _)
          inv_hom_id := CategoricalPullback.Hom.ext isoFib.inv_hom_id (Category.id_comp _) }
  have hφ_closed : @IsClosedMap (StackPoints BK) (StackPoints BZ)
      (StackPoints.instTopologicalSpace BK) (StackPoints.instTopologicalSpace BZ)
      (stackPointsMap φ) :=
    isClosedMap_stackPointsMap_of_clopen φ hφ_ff hφ_clopen
  have hproj_comp :
      dmFiniteTypeProperStacks.baseChangePointsProjection XZ T ∘ stackPointsMap φ =
        dmFiniteTypeProperStacks.baseChangePointsProjection XK T := by
    funext q
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨aS, haS, ax⟩ := a
      change dmFiniteTypeProperStacks.baseChangePointsProjection XZ T
          (stackPointsMap φ (Quot.mk _ ⟨aS, haS, ax⟩ : StackPoints BK)) = _
      rw [stackPointsMap_mk]
      rfl
  have hucT : @IsClosedMap (StackPoints BZ) (Points (yoneda.obj T.left))
      (StackPoints.instTopologicalSpace BZ) inferInstance
      (dmFiniteTypeProperStacks.baseChangePointsProjection XZ T) := huc T
  change @IsClosedMap (StackPoints BK) (Points (yoneda.obj T.left))
    (StackPoints.instTopologicalSpace BK) inferInstance
    (dmFiniteTypeProperStacks.baseChangePointsProjection XK T)
  intro s hs
  have himg :
      dmFiniteTypeProperStacks.baseChangePointsProjection XK T '' s =
        dmFiniteTypeProperStacks.baseChangePointsProjection XZ T '' (stackPointsMap φ '' s) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨stackPointsMap φ x, ⟨x, hx, rfl⟩, congrFun hproj_comp x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, (congrFun hproj_comp x).symm⟩
  exact himg.symm ▸ hucT _ (hφ_closed _ hs)

/-- Properness transfers across a fully faithful stack morphism whose essential image is cut out
by open and closed subschemes on every test scheme. -/
private theorem clopenSubstack_proper_transfer
    (K Z : LocallyDiscrete CSchᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hK : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩)) (hKs : K.IsStack (Scheme.fppfTopology.over Base))
    (hZ : ∀ U : CSchᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)) (hZs : Z.IsStack (Scheme.fppfTopology.over Base))
    (inc : K.StrongTrans Z)
    (hinc : ∀ S : CSch, Nonempty ((inc.app ⟨op S⟩).toFunctor.FullyFaithful))
    (hclopen : ∀ (S : CSch) (x : Z.obj ⟨op S⟩), ∃ U : S.left.Opens, IsClosed (U : Set S.left) ∧
      ∀ (T : CSch) (a : T ⟶ S),
        (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅
          (Z.map a.op.toLoc).toFunctor.obj x)) ↔ Set.range a.left ⊆ U)
    (hA : IsAlgebraicStack (StackOver.ofSlice K hK hKs).X)
    (hF : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofSlice K hK hKs)) :
    dmFiniteTypeProperStacks.IsProperStack (StackOver.ofSlice Z hZ hZs) →
      dmFiniteTypeProperStacks.IsProperStack (StackOver.ofSlice K hK hKs) := by
  intro ⟨_, hsep, huc⟩
  have hopen : ∀ (S : CSch) (x : Z.obj ⟨op S⟩), ∃ U : S.left.Opens,
      ∀ (T : CSch) (a : T ⟶ S),
        (inc.app ⟨op T⟩).toFunctor.essImage ((Z.map a.op.toLoc).toFunctor.obj x) ↔
          Set.range a.left ⊆ U := by
    intro S x
    obtain ⟨U, _, hcast⟩ := hclopen S x
    exact ⟨U, hcast⟩
  exact ⟨hF,
    clopenSubstack_separated_transfer K Z hK hKs hZ hZs inc hinc hopen hA hsep,
    clopenSubstack_universallyClosed_transfer K Z hK hKs hZ hZs inc hinc hclopen huc⟩

/-- A fully faithful morphism of stacks whose essential image is cut out by open and closed
subschemes of every test scheme transfers the Deligne-Mumford, separated, universally closed and
proper conditions from the target to an algebraic, finite-type source. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.clopen_substack_properties"]
theorem clopenSubstack_properties
    (K Z : LocallyDiscrete CSchᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hK : ∀ U : CSchᵒᵖ, IsGroupoid (K.obj ⟨U⟩)) (hKs : K.IsStack (Scheme.fppfTopology.over Base))
    (hZ : ∀ U : CSchᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)) (hZs : Z.IsStack (Scheme.fppfTopology.over Base))
    (inc : K.StrongTrans Z)
    (hinc : ∀ S : CSch, Nonempty ((inc.app ⟨op S⟩).toFunctor.FullyFaithful))
    (hclopen : ∀ (S : CSch) (x : Z.obj ⟨op S⟩), ∃ U : S.left.Opens, IsClosed (U : Set S.left) ∧
      ∀ (T : CSch) (a : T ⟶ S),
        (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅
          (Z.map a.op.toLoc).toFunctor.obj x)) ↔ Set.range a.left ⊆ U)
    (hA : IsAlgebraicStack (StackOver.ofSlice K hK hKs).X)
    (hF : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofSlice K hK hKs)) :
    let X := StackOver.ofSlice K hK hKs
    let W := StackOver.ofSlice Z hZ hZs
    (dmFiniteTypeProperStacks.IsDeligneMumfordStack W.X →
      dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X) ∧
    (dmFiniteTypeProperStacks.IsSeparatedStack W → dmFiniteTypeProperStacks.IsSeparatedStack X) ∧
    (dmFiniteTypeProperStacks.IsUniversallyClosedStack W →
      dmFiniteTypeProperStacks.IsUniversallyClosedStack X) ∧
    (dmFiniteTypeProperStacks.IsProperStack W → dmFiniteTypeProperStacks.IsProperStack X) := by
  have hopen : ∀ (S : CSch) (x : Z.obj ⟨op S⟩), ∃ U : S.left.Opens,
      ∀ (T : CSch) (a : T ⟶ S),
        (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅
          (Z.map a.op.toLoc).toFunctor.obj x)) ↔ Set.range a.left ⊆ U := by
    intro S x
    obtain ⟨U, _hclosed, hcast⟩ := hclopen S x
    exact ⟨U, hcast⟩
  constructor
  · exact clopenSubstack_dm_transfer K Z hK hKs hZ hZs inc hinc hopen hA
  constructor
  · exact clopenSubstack_separated_transfer K Z hK hKs hZ hZs inc hinc hopen hA
  constructor
  · exact clopenSubstack_universallyClosed_transfer K Z hK hKs hZ hZs inc hinc hclopen
  · exact clopenSubstack_proper_transfer K Z hK hKs hZ hZs inc hinc hclopen hA hF

end HodgeAtoms.HilbertGraph

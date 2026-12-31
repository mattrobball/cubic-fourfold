module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import Mathlib.Algebra.Field.Defs
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Bounded
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.Data.ENat.WithBotNatCast
import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedFunctorSplit
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Stacks' local Krull dimension and TauCeti's agree: both are the infimum of the
dimensions of open neighbourhoods. -/
private lemma dimAt_stacks_eq_tauceti {X : Type*} [TopologicalSpace X] (x : X) :
    Stacks.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt X x := by
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun ⟨U, hUo, hxU⟩ => ?_
    exact iInf_le_of_le ⟨U, hxU, hUo⟩ le_rfl
  · refine le_iInf fun ⟨U, hxU, hUo⟩ => ?_
    exact iInf_le_of_le ⟨U, hUo, hxU⟩ le_rfl

/-- The local Krull dimension at a point of a scheme locally of finite type over a field is a
natural number (finite). -/
private lemma exists_nat_topologicalKrullDimAt_eq {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f] (x : X) :
    ∃ n : ℕ, TauCeti.topologicalKrullDimAt X x = ((n : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨n, hn⟩ := Stacks.AlgebraicGeometry.exists_topologicalKrullDimAt_le X K f x
  rw [dimAt_stacks_eq_tauceti] at hn
  have hbot : TauCeti.topologicalKrullDimAt X x ≠ ⊥ := by
    rw [← dimAt_stacks_eq_tauceti]
    exact Stacks.topologicalKrullDimAt_ne_bot x
  set v : WithBot ℕ∞ := TauCeti.topologicalKrullDimAt X x with hv
  rcases v with _ | m
  · exact absurd rfl hbot
  rcases m with _ | k
  · exact absurd (top_le_iff.mp hn) (Stacks.natCast_ne_top_withBot n)
  · exact ⟨k, rfl⟩

/-- A closed immersion into a smooth scheme over a field which preserves the local Krull
dimension at every point has open range. -/
private lemma isOpen_range_isClosedImmersion_of_topologicalKrullDimAt_eq
    {K : Type u} [Field K] {U Z : Scheme.{u}}
    (f : U ⟶ Spec (CommRingCat.of K)) [Smooth f]
    (i : Z ⟶ U) [AlgebraicGeometry.IsClosedImmersion i]
    (hdim : ∀ z : Z, TauCeti.topologicalKrullDimAt Z z =
      TauCeti.topologicalKrullDimAt U (i z)) :
    IsOpen (Set.range i) := by
  haveI : LocallyOfFiniteType f := inferInstance
  haveI : LocallyOfFiniteType (i ≫ f) := inferInstance
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z0, rfl⟩
  obtain ⟨R, g, hgimm, y, φ, hφeq, hgy, hφfin⟩ :=
    Scheme.Hom.exists_isOpenImmersion_finiteType f (i z0)
  haveI : IsOpenImmersion g := hgimm
  letI := φ.hom.toAlgebra
  haveI : Algebra.FiniteType K R := hφfin
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  haveI : TopologicalSpace.NoetherianSpace (Spec R) := inferInstance
  set f0 : Spec R ⟶ Spec (CommRingCat.of K) := g ≫ f with hf0
  haveI : Smooth f0 := inferInstance
  set W : Set (Spec R) := irreducibleComponent y with hWdef
  have hWmem : W ∈ irreducibleComponents (Spec R) :=
    irreducibleComponent_mem_irreducibleComponents y
  have hyW : y ∈ W := mem_irreducibleComponent
  have hWopen : IsOpen W :=
    Hironaka.Resolution.isOpen_of_mem_irreducibleComponents_of_smooth f0 hWmem
  have hWirr : IsIrreducible W := hWmem.1
  haveI : IrreducibleSpace W := isIrreducible_iff_irreducibleSpace.mp hWirr
  have hdimW : TauCeti.topologicalKrullDimAt (Spec R) y =
      topologicalKrullDim W := by
    rw [@TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_iSup_topologicalKrullDim_irreducibleComponents K _ (Spec R) ⟨f0⟩ (inferInstanceAs (LocallyOfFiniteType f0)) y]
    apply le_antisymm
    · apply iSup₂_le
      intro C hC
      apply iSup_le
      intro hyC
      have hCW : C = W :=
        Hironaka.Resolution.eq_of_mem_irreducibleComponents_of_smooth f0 hC hWmem hyC hyW
      rw [hCW]
    · exact le_iSup_of_le W (le_iSup_of_le hWmem (le_iSup_of_le hyW le_rfl))
  have hWsub : ∀ w ∈ W, g.base w ∈ Set.range i := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨w0, hw0W, hw0⟩ := hcon
    set S : Set Z := i.base ⁻¹' (g.base '' W) with hSdef
    have hSopen : IsOpen S :=
      (g.isOpenEmbedding.isOpenMap W hWopen).preimage i.continuous
    let z0S : S := ⟨z0, ⟨y, hyW, hgy⟩⟩
    let φS : S → W := fun s =>
      ⟨Classical.choose s.property, (Classical.choose_spec s.property).1⟩
    have hφspec : ∀ s : S, g.base (φS s).val = i.base s.val :=
      fun s => (Classical.choose_spec s.property).2
    have hfun : (g.base ∘ Subtype.val) ∘ φS = i.base ∘ Subtype.val :=
      funext hφspec
    have hφcont_comp : Continuous ((g.base ∘ Subtype.val) ∘ φS) := by
      rw [hfun]
      exact i.continuous.comp continuous_subtype_val
    have hemb : Topology.IsEmbedding (g.base ∘ (Subtype.val : W → Spec R)) :=
      (g.isOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal hWopen)).isEmbedding
    have hφcont : Continuous φS :=
      (Topology.IsEmbedding.continuous_iff hemb).mpr hφcont_comp
    have hφind : Topology.IsInducing φS := by
      apply Topology.IsInducing.of_comp hφcont
        (g.continuous.comp continuous_subtype_val)
      rw [hfun]
      exact (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding i).isInducing.comp
        Topology.IsInducing.subtypeVal
    have hφnotdense : ¬ DenseRange φS := by
      intro hdense
      have hmem := hdense ⟨w0, hw0W⟩
      have hclosed_i : IsClosed (Set.range i) :=
        ((AlgebraicGeometry.isClosedImmersion_iff i).mp inferInstance).2.isClosed_range
      have hclosed : IsClosed (Set.range φS) := by
        have h1 : Set.range φS =
            Subtype.val ⁻¹' (g.base ⁻¹' Set.range i) := by
          ext ⟨w, hwW⟩
          constructor
          · rintro ⟨s, hs⟩
            have h2 : g.base w = i.base s.val := by
              have h3 := hφspec s
              rw [congrArg Subtype.val hs] at h3
              exact h3
            exact ⟨s.val, h2.symm⟩
          · intro hw
            obtain ⟨z, hz⟩ := hw
            refine ⟨⟨z, ⟨w, hwW, hz.symm⟩⟩, ?_⟩
            apply Subtype.ext
            exact g.isOpenEmbedding.injective (by rw [hφspec]; exact hz)
        rw [h1]
        exact (hclosed_i.preimage g.continuous).preimage continuous_subtype_val
      rw [hclosed.closure_eq] at hmem
      obtain ⟨s, hs⟩ := hmem
      apply hw0
      exact ⟨s.val, by rw [← hφspec s, congrArg Subtype.val hs]⟩
    have hdimz : TauCeti.topologicalKrullDimAt Z z0 =
        topologicalKrullDim W := by
      calc TauCeti.topologicalKrullDimAt Z z0
          = TauCeti.topologicalKrullDimAt U (i z0) := hdim z0
        _ = TauCeti.topologicalKrullDimAt U (g.base y) := by
            congr 1
            exact hgy.symm
        _ = TauCeti.topologicalKrullDimAt (Spec R) y :=
            (g.isOpenEmbedding.topologicalKrullDimAt_eq y).symm
        _ = topologicalKrullDim W := hdimW
    obtain ⟨k, hk⟩ := exists_nat_topologicalKrullDimAt_eq (i ≫ f) z0
    have hSdim : TauCeti.topologicalKrullDimAt S z0S =
        TauCeti.topologicalKrullDimAt Z z0 :=
      Topology.IsOpenEmbedding.topologicalKrullDimAt_eq
        (IsOpen.isOpenEmbedding_subtypeVal hSopen) z0S
    have hle1 : ((k : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim S := by
      rw [← hk, ← hSdim]
      exact TauCeti.topologicalKrullDimAt_le z0S
    have hle2 := Topology.IsInducing.topologicalKrullDim_add_one_le hφind hφnotdense
    rw [← hdimz, hk] at hle2
    have hcontra : ((k : ℕ∞) : WithBot ℕ∞) + 1 ≤ ((k : ℕ∞) : WithBot ℕ∞) :=
      le_trans (add_le_add_left hle1 1) hle2
    have hadd : ((k : ℕ∞) : WithBot ℕ∞) + 1 = (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
      simp
    rw [hadd] at hcontra
    have hknat : k + 1 ≤ k := by
      exact_mod_cast WithBot.coe_le_coe.mp hcontra
    omega
  have hopen_t : IsOpen (g.base '' W) := g.isOpenEmbedding.isOpenMap W hWopen
  refine mem_nhds_iff.mpr ⟨g.base '' W, ?_, hopen_t, ⟨y, hyW, hgy⟩⟩
  rintro _ ⟨w, hwW, rfl⟩
  exact hWsub w hwW

/-- The preimage of the range of the points map of a closed substack along a scheme test map
`p` is the range of the closed subscheme obtained by base change. -/
private lemma preimage_range_pointsMap_eq_range {Y : StackInGroupoids.{u}}
    (C : ClosedSubstack Y) [C.objects.IsClosedUnderMapObj] [C.objects.IsClosedUnderIsomorphisms]
    {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) Y)
    (R : SpaceRep C.objects.ι p) {Z : Scheme.{u}} (i : Z ⟶ U)
    (e : yoneda.obj Z ≅ R.space) (he : e.hom ≫ R.toBase = yoneda.map i) :
    StackPoints.ofScheme p ⁻¹' Set.range C.pointsMap = Set.range i := by
  let P : Y.toSchPseudofunctor.ObjectProperty := C.objects
  have hiso := C.isClosedUnderIsomorphisms
  ext u
  constructor
  · rintro ⟨w, hw⟩
    let S : Scheme.{u} := Spec (U.residueField u)
    let f : S ⟶ U := U.fromSpecResidueField u
    have hv_raw : C.objects.prop ⟨op S⟩ ((Y.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((p.app ⟨op U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) := by
      obtain ⟨a, rfl⟩ := Quot.exists_rep w
      exact C.mem_of_points_eq
        ⟨S, ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩
        ⟨a.S, a.isSpecOfField, a.x.obj⟩ hw.symm a.x.property
    let nat_f := (Cat.Hom.toNatIso (p.naturality f.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    have hv : C.objects.prop ⟨op S⟩ ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩)) := by
      have := hiso.isClosedUnderIsomorphisms ⟨op S⟩
      have hcomp : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) =
          (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩) :=
        ULift.ext (Discrete.ext (by change f ≫ 𝟙 U = f; simp))
      rw [← hcomp]
      exact (P.prop ⟨op S⟩).prop_of_iso nat_f.symm hv_raw
    let c : Limits.CategoricalPullback (P.ι.app ⟨op S⟩).toFunctor (p.app ⟨op S⟩).toFunctor :=
      { fst := ⟨(p.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩), hv⟩
        snd := show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩
        iso := Iso.refl _ }
    have := R.isEquivalence (op S)
    let x_obj := (R.equiv (op S)).objPreimage c
    let α : (R.equiv (op S)).obj x_obj ≅ c := (R.equiv (op S)).objObjPreimageIso c
    let x_pt : R.space.obj (op S) := pt R.space x_obj
    have hx : R.toBase.app (op S) x_pt = f := hom_eq (yoneda.obj U) α.hom.snd
    let z_map : S ⟶ Z := e.inv.app (op S) x_pt
    have hz : z_map ≫ i = f := by
      calc z_map ≫ i
        _ = (yoneda.map i).app (op S) z_map := rfl
        _ = (e.hom ≫ R.toBase).app (op S) (e.inv.app (op S) x_pt) := by rw [← he]
        _ = R.toBase.app (op S) ((e.inv ≫ e.hom).app (op S) x_pt) := rfl
        _ = R.toBase.app (op S) x_pt := by simp
        _ = f := hx
    have hu : u ∈ Set.range f := by
      rw [U.range_fromSpecResidueField u]
      exact Set.mem_singleton u
    obtain ⟨s, hs⟩ := hu
    refine ⟨z_map s, ?_⟩
    have hzi : (z_map ≫ i) s = u := by rw [hz]; exact hs
    simpa [Scheme.Hom.comp_apply] using hzi
  · rintro ⟨z, rfl⟩
    let L : Scheme.{u} := Spec (Z.residueField z)
    have hL : IsSpecOfField L := ⟨Z.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let f_z : L ⟶ Z := Z.fromSpecResidueField z
    let x_L : R.space.obj (op L) := e.hom.app (op L) f_z
    let c_L := (R.equiv (op L)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op L))) from ⟨⟨x_L⟩⟩)
    have hpt : pt (yoneda.obj U) c_L.snd = f_z ≫ i := by
      change R.toBase.app (op L) (e.hom.app (op L) f_z) = f_z ≫ i
      change (e.hom ≫ R.toBase).app (op L) f_z = f_z ≫ i
      rw [he]
      rfl
    have hc_eq : c_L.snd =
        (show ULift.{u + 1} (Discrete (L ⟶ U)) from ⟨⟨f_z ≫ i⟩⟩) := by
      change (show ULift.{u + 1} (Discrete ((yoneda.obj U).obj (op L))) from c_L.snd) = _
      exact ULift.ext (Discrete.ext hpt)
    refine ⟨Quot.mk _ ⟨L, hL, c_L.fst⟩, ?_⟩
    let S_u : Scheme.{u} := Spec (U.residueField (i z))
    let j : L ⟶ S_u := Spec.map (i.residueFieldMap z)
    have hj : j ≫ U.fromSpecResidueField (i z) = f_z ≫ i :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField i z
    symm
    refine Quot.sound ⟨L, hL, j, 𝟙 L, ⟨?_⟩⟩
    let iso1 := (Cat.Hom.toNatIso
      (Y.toSchPseudofunctor.mapComp' (U.fromSpecResidueField (i z)).op.toLoc j.op.toLoc
        (f_z ≫ i).op.toLoc
        (by
          change (j ≫ U.fromSpecResidueField (i z)).op.toLoc = (f_z ≫ i).op.toLoc
          rw [hj]))).app
      ((p.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
    let iso2 := (Cat.Hom.toNatIso (p.naturality (f_z ≫ i).op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    have hcompL : ((schemeStack U).toSchPseudofunctor.map (f_z ≫ i).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) = c_L.snd := by
      rw [hc_eq]
      exact ULift.ext (Discrete.ext (by change (f_z ≫ i) ≫ 𝟙 U = f_z ≫ i; simp))
    let iso3 : (p.app ⟨op L⟩).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map (f_z ≫ i).op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) ≅
        (p.app ⟨op L⟩).toFunctor.obj c_L.snd :=
      eqToIso (congrArg (p.app ⟨op L⟩).toFunctor.obj hcompL)
    let iso4 := c_L.iso.symm
    let iso5 := (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId ⟨op L⟩)).symm.app c_L.fst.obj
    exact iso1.symm ≪≫ iso2 ≪≫ iso3 ≪≫ iso4 ≪≫ iso5

private lemma isSpecOfField_residueField (X : Scheme.{u}) (x : X) :
    IsSpecOfField (Spec (X.residueField x)) :=
  ⟨X.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩

private lemma exists_hasSpaceDimensionAt {K' : Type u} [Field K'] [IsAlgClosed K']
    {F G : SchPseudofunctor.{u}} {f : F ⟶ G}
    {t : (schemeStack (Spec (CommRingCat.of K'))).toSchPseudofunctor ⟶ G}
    (RV : SpaceRep f t) (hRV : HoldsViaSome @Smooth RV.toBase)
    (ξV : RV.space.obj (op (Spec (CommRingCat.of K')))) :
    ∃ n : ℕ, HasSpaceDimensionAt RV.space (Points.mk ⟨Spec (CommRingCat.of K'),
      IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), ξV⟩) n := by
  obtain ⟨π, hπsmooth⟩ := hRV
  haveI : Smooth (yoneda.preimage (π.a ≫ RV.toBase)) := hπsmooth
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint K' π ξV
  obtain ⟨b, hb⟩ := exists_nat_topologicalKrullDimAt_eq
    (yoneda.preimage (π.a ≫ RV.toBase)) (w.base (IsLocalRing.closedPoint K'))
  refine ⟨b, ?_⟩
  refine ⟨π, w.base (IsLocalRing.closedPoint K'), ?_, hb⟩
  have hpt : schemePoint (Spec (CommRingCat.of K')) (IsLocalRing.closedPoint K') =
      Points.mk ⟨Spec (CommRingCat.of K'),
        IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), 𝟙 _⟩ := by
    refine Eq.trans (schemePoint_eq _ _) (Points.sound ⟨_, ?_, 𝟙 _, ?_, ?_⟩)
    · exact isSpecOfField_residueField _ _
    · exact Scheme.fromSpecResidueField _ _
    · simp
  have hw2 : (yoneda.map w).app (op (Spec (CommRingCat.of K')))
      (𝟙 (Spec (CommRingCat.of K'))) = w := by simp
  calc Points.map π.a (schemePoint π.U (w.base (IsLocalRing.closedPoint K')))
      = Points.map π.a (Points.map (yoneda.map w)
          (schemePoint (Spec (CommRingCat.of K')) (IsLocalRing.closedPoint K'))) :=
        congrArg (Points.map π.a)
          (schemePoint_map w (IsLocalRing.closedPoint K')).symm
    _ = Points.map π.a (Points.map (yoneda.map w)
        (Points.mk ⟨Spec (CommRingCat.of K'),
          IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), 𝟙 _⟩)) :=
      congrArg (Points.map π.a) (congrArg (Points.map (yoneda.map w)) hpt)
    _ = Points.mk ⟨Spec (CommRingCat.of K'),
          IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), ξV⟩ := by
      rw [Points.map_mk, Points.map_mk, hw2]
      congr

/-- The comparison for abstract stacks: no closed substack occurs. -/
private lemma natDim_eq_of_chart {S : Scheme.{u}} [IsLocallyNoetherian S]
    {𝒞 𝒱 : StackOver S} (h𝒞 : IsAlgebraicStack 𝒞.X) (h𝒱 : IsAlgebraicStack 𝒱.X)
    (B : SmoothAtlas 𝒞.X.toSchPseudofunctor) (A : SmoothAtlas 𝒱.X.toSchPseudofunctor)
    [LocallyOfFiniteType (𝒞.atlasStr B)] [LocallyOfFiniteType (𝒱.atlasStr A)]
    (j : 𝒞.X.toSchPseudofunctor ⟶ 𝒱.X.toSchPseudofunctor) (i : B.U ⟶ A.U)
    (e : B.map ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map i) ≫ A.map)
    {K' : Type u} [Field K'] [IsAlgClosed K'] (t : Spec (CommRingCat.of K') ⟶ B.U)
    (hEquiv : ∀ b : Scheme.{u}ᵒᵖ, (pullbackCommFunctor i B.map A.map j e
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map t) ≫ B.map) b).IsEquivalence)
    {d : ℤ}
    (hC : HasDimensionAt 𝒞 ⟨K', HodgeAtoms.Stack.ofPresheafHom (yoneda.map t) ≫ B.map⟩ d)
    (hV : HasDimensionAt 𝒱
      ⟨K', (HodgeAtoms.Stack.ofPresheafHom (yoneda.map t) ≫ B.map) ≫ j⟩ d)
    {p q : ℕ}
    (hp : TauCeti.topologicalKrullDimAt B.U (t.base (IsLocalRing.closedPoint K')) =
      ((p : ℕ∞) : WithBot ℕ∞))
    (hq : TauCeti.topologicalKrullDimAt A.U ((t ≫ i).base (IsLocalRing.closedPoint K')) =
      ((q : ℕ∞) : WithBot ℕ∞)) : p = q := by
  let s : (schemeStack (Spec (CommRingCat.of K'))).toSchPseudofunctor ⟶
      𝒞.X.toSchPseudofunctor := HodgeAtoms.Stack.ofPresheafHom (yoneda.map t) ≫ B.map
  obtain ⟨R, hR⟩ := A.isSmooth.2.2 (Spec (CommRingCat.of K')) (s ≫ j)
  let φ : (B.map.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B.U)
          (op (Spec (CommRingCat.of K')))).symm t) ≅
      (s.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of K')))
          (op (Spec (CommRingCat.of K')))).symm (𝟙 _)) :=
    eqToIso (congrArg ((B.map.app ⟨op (Spec (CommRingCat.of K'))⟩).toFunctor.obj)
      (ULift.ext (Discrete.ext (Category.id_comp t).symm)))
  obtain ⟨φ', R', ξ, ξ', hξ, hξ', hdim⟩ :=
    pullbackCommFunctor_exists_spaceRep i B.map A.map j e s hEquiv R
      (op (Spec (CommRingCat.of K'))) t _ φ
  obtain ⟨n, hn⟩ := exists_hasSpaceDimensionAt R hR ξ
  have h1 : HasDimensionAt 𝒞 ⟨K', s⟩ ((p : ℤ) - n) := by
    rw [hasDimensionAt_def]
    exact ⟨B, inferInstance, t, φ, R', ξ', hξ', p, n, hp, hdim _ n hn, rfl⟩
  have h2 : HasDimensionAt 𝒱 ⟨K', s ≫ j⟩ ((q : ℤ) - n) := by
    rw [hasDimensionAt_def]
    exact ⟨A, inferInstance, t ≫ i, φ', R, ξ, hξ, q, n, hq, hn, rfl⟩
  have h3 := hasDimensionAt_unique h𝒞 h1 hC
  have h4 := hasDimensionAt_unique h𝒱 h2 hV
  omega

private lemma exists_closedSubstack_chart {S : Scheme.{u}} (V : StackOver S)
    (A : SmoothAtlas V.X.toSchPseudofunctor) (C : ClosedSubstack V.X)
    [C.objects.IsClosedUnderMapObj] :
    ∃ (B : SmoothAtlas (C.toStackOver V).X.toSchPseudofunctor) (i : B.U ⟶ A.U)
      (_ : AlgebraicGeometry.IsClosedImmersion i)
      (R : SpaceRep C.objects.ι A.map) (eZ : yoneda.obj B.U ≅ R.space)
      (_ : eZ.hom ≫ R.toBase = yoneda.map i)
      (e : B.map ≫ C.objects.ι ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map i) ≫ A.map),
      ∀ (T : Scheme.{u})
        (s : (schemeStack T).toSchPseudofunctor ⟶ (C.toStackOver V).X.toSchPseudofunctor)
        (b : Scheme.{u}ᵒᵖ),
        (pullbackCommFunctor i B.map A.map C.objects.ι e s b).IsEquivalence := by
  let P : V.X.toSchPseudofunctor.ObjectProperty := C.objects
  obtain ⟨R, hR⟩ := C.isClosedImmersion.exists_spaceRep A.U A.map
  have hrepBase : yoneda.relativelyRepresentable R.toBase := hR.rep
  let g_id : yoneda.obj A.U ⟶ yoneda.obj A.U := 𝟙 _
  let Z : Scheme.{u} := hrepBase.pullback g_id
  let i : Z ⟶ A.U := hrepBase.snd g_id
  have hpb : IsPullback (hrepBase.fst g_id) (yoneda.map i) R.toBase g_id :=
    hrepBase.isPullback g_id
  have hi : AlgebraicGeometry.IsClosedImmersion i :=
    hR.property g_id (hrepBase.fst g_id) i hpb
  haveI : AlgebraicGeometry.IsClosedImmersion i := hi
  haveI : IsIso (hrepBase.fst g_id) := hpb.isIso_fst_of_isIso
  let eZ : yoneda.obj Z ≅ R.space := asIso (hrepBase.fst g_id)
  have heZ : eZ.hom ≫ R.toBase = yoneda.map i := by
    simpa [eZ, g_id] using hpb.w
  -- The map from the chart to C.
  let thinDiscrete : ∀ (Q : SchemePresheaf.{u}) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj b) (k l : x ⟶ y),
      k = l := by
    intro Q b x y k l
    let x' : ULift.{u + 1} (Discrete (Q.obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete (Q.obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  have thinR : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} P.ι A.map).obj b) (k l : x ⟶ y),
      k = l := by
    intro b x y k l
    let _ := R.isEquivalence b.as
    exact (R.equiv b.as).asEquivalence.inverse.map_injective (thinDiscrete R.space b _ _ _ _)
  let eCStrong : (schemeStack Z).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    HodgeAtoms.Stack.ofPresheafHom eZ.hom
  let vR : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} P.ι A.map := {
    app b := (R.equiv b.as).toCatHom
    naturality u := Cat.Hom.isoMk (R.naturality u.as)
    naturality_naturality _ := by ext x; exact thinR _ _ _ _ _
    naturality_id _ := by ext x; exact thinR _ _ _ _ _
    naturality_comp _ _ := by ext x; exact thinR _ _ _ _ _ }
  let rC : (schemeStack Z).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} P.ι A.map := eCStrong ≫ vR
  let B0 : (schemeStack Z).toSchPseudofunctor.StrongTrans
      (C.toStackOver V).X.toSchPseudofunctor :=
    rC ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} P.ι A.map
  let cStrong : (schemeStack Z).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)
  have hSndObj : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (schemeStack Z).toSchPseudofunctor.obj b),
      ((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι A.map).app b).toFunctor.obj x =
        (cStrong.app b).toFunctor.obj x := by
    intro b x
    have hx : pt (yoneda.obj A.U)
        (((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι A.map).app b).toFunctor.obj x) =
        pt (yoneda.obj A.U) ((cStrong.app b).toFunctor.obj x) := by
      have h1 := congrArg (fun (φ : yoneda.obj Z ⟶ yoneda.obj A.U) =>
        φ.app b.as x.down.as) heZ
      exact h1
    cases y1 : ((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι A.map).app b).toFunctor.obj x with
    | up d1 =>
      cases d1 with
      | mk f1 =>
        cases y2 : (cStrong.app b).toFunctor.obj x with
        | up d2 =>
          cases d2 with
          | mk f2 =>
            rw [y1, y2] at hx
            change f1 = f2 at hx
            subst hx
            rfl
  let eSnd : rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι A.map ≅ cStrong :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (hSndObj b x))
        (by intros; exact thinDiscrete (yoneda.obj A.U) b _ _ _ _)))
      (by intros; ext x; exact thinDiscrete (yoneda.obj A.U) _ _ _ _ _)
  let e : B0 ≫ P.ι ≅ cStrong ≫ A.map :=
    (α_ rC (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} P.ι A.map) P.ι) ≪≫
      Bicategory.whiskerLeftIso rC (twoFibreProductComm.{u, u + 1} P.ι A.map) ≪≫
      (α_ rC (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι A.map) A.map).symm ≪≫
      Bicategory.whiskerRightIso eSnd A.map
  haveI : Mono i := inferInstance
  have hff : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((P.ι.app b).toFunctor).Full ∧ ((P.ι.app b).toFunctor).Faithful := fun b =>
    ⟨(ObjectProperty.fullyFaithfulι (P.prop b)).full,
     (ObjectProperty.fullyFaithfulι (P.prop b)).faithful⟩
  have hJequi : ∀ (S : Scheme.{u})
      (s : (schemeStack S).toSchPseudofunctor ⟶ (C.toStackOver V).X.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ),
      (pullbackCommFunctor i B0 A.map P.ι e s b).IsEquivalence := by
    intro S s b
    haveI : ((P.ι.app ⟨b⟩).toFunctor).Full := (hff ⟨b⟩).1
    haveI : ((P.ι.app ⟨b⟩).toFunctor).Faithful := (hff ⟨b⟩).2
    refine { essSurj := ⟨?_⟩, full := ⟨?_⟩, faithful := ⟨?_⟩ }
    · exact fun h => (pullbackCommFunctor_faithful i B0 A.map P.ι e s b).map_injective h
    · exact (pullbackCommFunctor_full i B0 A.map P.ι e s b
        ⟨(hff ⟨b⟩).1, (hff ⟨b⟩).2⟩).map_surjective
    · intro yobj
      let ctriple : Limits.CategoricalPullback (P.ι.app ⟨b⟩).toFunctor
          (A.map.app ⟨b⟩).toFunctor :=
        { fst := (s.app ⟨b⟩).toFunctor.obj yobj.snd
          snd := yobj.fst
          iso := yobj.iso.symm }
      have : (R.equiv b).IsEquivalence := R.isEquivalence b
      let w := (R.equiv b).objPreimage ctriple
      let zmap : b.unop ⟶ Z := eZ.inv.app b (pt R.space w)
      let zp : (schemeStack Z).toSchPseudofunctor.obj ⟨b⟩ :=
        (show ULift.{u + 1} (Discrete (b.unop ⟶ Z)) from ⟨⟨zmap⟩⟩)
      have hzmap : eZ.hom.app b zmap = pt R.space w := by
        have h := congrArg (fun φ => φ.app b (pt R.space w)) eZ.inv_hom_id
        exact h
      have hw : (show ULift.{u + 1} (Discrete (R.space.obj b)) from
          ⟨⟨eZ.hom.app b zmap⟩⟩) = w := ULift.ext (Discrete.ext hzmap)
      let α : (rC.app ⟨b⟩).toFunctor.obj zp ≅ ctriple :=
        eqToIso (congrArg (R.equiv b).obj hw) ≪≫ (R.equiv b).objObjPreimageIso ctriple
      let αfst : (B0.app ⟨b⟩).toFunctor.obj zp ≅ (s.app ⟨b⟩).toFunctor.obj yobj.snd :=
        ⟨α.hom.fst, α.inv.fst, congrArg (fun θ => θ.fst) α.hom_inv_id,
          congrArg (fun θ => θ.fst) α.inv_hom_id⟩
      let αsnd : ((rC ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.ι A.map).app
          ⟨b⟩).toFunctor.obj zp ≅ yobj.fst :=
        ⟨α.hom.snd, α.inv.snd, congrArg (fun θ => θ.snd) α.hom_inv_id,
          congrArg (fun θ => θ.snd) α.inv_hom_id⟩
      let xobj : Limits.CategoricalPullback (B0.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor :=
        { fst := zp, snd := yobj.snd, iso := αfst }
      let θ : (cStrong.app ⟨b⟩).toFunctor.obj zp ≅ yobj.fst :=
        eqToIso (hSndObj ⟨b⟩ zp).symm ≪≫ αsnd
      refine ⟨xobj, pullbackCommFunctor_objIso i B0 A.map P.ι e s b xobj yobj.fst θ yobj.iso ?_⟩
      have heSnd : ((eSnd.hom.as.app ⟨b⟩).toNatTrans.app zp) =
          eqToHom (hSndObj ⟨b⟩ zp) := rfl
      have hEI : (e.hom.as.app ⟨b⟩).toNatTrans.app zp =
          ((rC.app ⟨b⟩).toFunctor.obj zp).iso.hom ≫
            (A.map.app ⟨b⟩).toFunctor.map (eqToHom (hSndObj ⟨b⟩ zp)) := by
        change (((α_ rC (TauCeti.Stack.twoFiberProduct.fst P.ι A.map) P.ι ≪≫
                  rC ◁ᵢ twoFibreProductComm P.ι A.map ≪≫
                  (α_ rC (TauCeti.Stack.twoFiberProduct.snd P.ι A.map) A.map).symm ≪≫
                  eSnd ▷ᵢ A.map).hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨zmap⟩⟩) =
          ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from
            ⟨⟨eZ.hom.app b zmap⟩⟩)).iso.hom ≫
          (A.map.app ⟨b⟩).toFunctor.map (eqToHom (hSndObj ⟨b⟩ ⟨⟨zmap⟩⟩))
        erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
          Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
          Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app,
          heSnd,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        simp only [rC, eCStrong, vR, Pseudofunctor.StrongTrans.comp_app, Functor.comp_obj,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          eqToHom_map, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        erw [Cat.associator_inv_app]
        simp only [eqToHom_map, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
        congr 1
        try rfl
        try congr 1
        try rfl
      have h1 : (A.map.app ⟨b⟩).toFunctor.map (eqToHom (hSndObj ⟨b⟩ zp)) ≫
          (A.map.app ⟨b⟩).toFunctor.map θ.hom = (A.map.app ⟨b⟩).toFunctor.map α.hom.snd :=
        ((A.map.app ⟨b⟩).toFunctor.map_comp _ _).symm.trans
          (congrArg (A.map.app ⟨b⟩).toFunctor.map
            (thinDiscrete (yoneda.obj A.U) ⟨b⟩ _ _ _ _))
      have h2 : (P.ι.app ⟨b⟩).toFunctor.map α.hom.fst ≫ yobj.iso.inv =
          ((rC.app ⟨b⟩).toFunctor.obj zp).iso.hom ≫
            (A.map.app ⟨b⟩).toFunctor.map α.hom.snd := α.hom.w
      have h3 : ((rC.app ⟨b⟩).toFunctor.obj zp).iso.hom ≫
          (A.map.app ⟨b⟩).toFunctor.map α.hom.snd ≫ yobj.iso.hom =
          (P.ι.app ⟨b⟩).toFunctor.map α.hom.fst := by
        erw [← Category.assoc, ← h2, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine Eq.trans ?_ h3
      erw [hEI, Category.assoc, ← Category.assoc
        ((A.map.app ⟨b⟩).toFunctor.map (eqToHom (hSndObj ⟨b⟩ zp))), h1]
      rfl
  exact ⟨{ U := Z, map := B0
           isSmooth := isRepresentableWith_of_pullbackCommFunctor_equiv i B0 A.map P.ι e
             hJequi A.isSmooth
           isSurjective := isRepresentableWith_of_pullbackCommFunctor_equiv i B0 A.map P.ι e
             hJequi A.isSurjective }, i, hi, R, eZ, heZ, e, hJequi⟩

private lemma atlasStr_eq_of_chart {S : Scheme.{u}} (V : StackOver S)
    (A : SmoothAtlas V.X.toSchPseudofunctor) (C : ClosedSubstack V.X)
    [C.objects.IsClosedUnderMapObj]
    (B : SmoothAtlas (C.toStackOver V).X.toSchPseudofunctor) (i : B.U ⟶ A.U)
    (e : B.map ≫ C.objects.ι ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map i) ≫ A.map) :
    (C.toStackOver V).atlasStr B = i ≫ V.atlasStr A := by
  show ((C.toStackOver V).str ((B.map.app (.mk (op B.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (B.U ⟶ B.U)) from ⟨⟨𝟙 B.U⟩⟩))) =
    i ≫ (V.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)))
  let B0P : (schemeStack B.U).toSchPseudofunctor ⟶ V.X.toSchPseudofunctor := B.map ≫ C.objects.ι
  let cA : (schemeStack B.U).toSchPseudofunctor ⟶ V.X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map i) ≫ A.map
  have step1 : ((C.toStackOver V).str ((B.map.app (.mk (op B.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (B.U ⟶ B.U)) from ⟨⟨𝟙 B.U⟩⟩))) =
      (V.str ((A.map.app (.mk (op B.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (B.U ⟶ A.U)) from ⟨⟨i⟩⟩))) := by
    calc ((C.toStackOver V).str ((B.map.app (.mk (op B.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (B.U ⟶ B.U)) from ⟨⟨𝟙 B.U⟩⟩)))
        = (V.str ((A.map.app (.mk (op B.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (B.U ⟶ A.U)) from ⟨⟨𝟙 B.U ≫ i⟩⟩))) :=
          Discrete.eq_of_hom ((Pseudofunctor.StrongTrans.app V.toBase (.mk (op B.U))).toFunctor.mapIso
            ((Cat.Hom.toNatIso (⟨e.hom.as.app ⟨op B.U⟩, e.inv.as.app ⟨op B.U⟩,
              congrArg (fun k => k.as.app ⟨op B.U⟩) e.hom_inv_id,
              congrArg (fun k => k.as.app ⟨op B.U⟩) e.inv_hom_id⟩ :
              ((B0P.app ⟨op B.U⟩) ≅ (cA.app ⟨op B.U⟩)))).app
              (show ULift.{u + 1} (Discrete (B.U ⟶ B.U)) from ⟨⟨𝟙 B.U⟩⟩))).hom
      _ = (V.str ((A.map.app (.mk (op B.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (B.U ⟶ A.U)) from ⟨⟨i⟩⟩))) :=
          congrArg (fun w => (V.str ((A.map.app (.mk (op B.U))).toFunctor.obj w)))
            (ULift.ext (Discrete.ext (Category.id_comp i)))
  have step2 : (V.str ((A.map.app (.mk (op B.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (B.U ⟶ A.U)) from ⟨⟨i⟩⟩))) =
      i ≫ (V.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := by
    have iso1 : (A.map.app (.mk (op B.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (B.U ⟶ A.U)) from ⟨⟨i⟩⟩) ≅
        ((V.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :=
      eqToIso (congrArg ((A.map.app (.mk (op B.U))).toFunctor.obj)
        (ULift.ext (Discrete.ext (Category.id_comp i).symm))) ≪≫
        (Cat.Hom.toNatIso (A.map.naturality i.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    have iso2 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.naturality V.toBase i.op.toLoc)).app
      ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
    exact Discrete.eq_of_hom (((Pseudofunctor.StrongTrans.app V.toBase (.mk (op B.U))).toFunctor.mapIso iso1) ≪≫ iso2).hom
  exact step1.trans step2

/-- A closed substack of a smooth algebraic stack of pure dimension `d` over a field whose local
dimension at every geometric point is `d` has open image in the point space. -/
@[blueprint "smooth_closed_substack_isOpen_of_same_dimension"]
theorem smooth_closedSubstack_isOpen_range_pointsMap_of_sameDimension
    {K : Type u} [Field K] {V : StackOver (Spec (CommRingCat.of K))} {d : ℤ}
    (smooth : SmoothAlgebraicStackOfDimension V d)
    (C : ClosedSubstack V.X)
    (hdim : ∀ x : GeometricPoint (C.toStackOver V).X,
      HasDimensionAt (C.toStackOver V) x d) :
    @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.X)
      (Set.range C.pointsMap) := by
  obtain ⟨hVAlg, ⟨A, hA⟩, hVdim⟩ := smooth
  have : Smooth (V.atlasStr A) := hA
  let P : V.X.toSchPseudofunctor.ObjectProperty := C.objects
  have : P.IsClosedUnderMapObj := C.isClosedUnderMapObj
  have : P.IsClosedUnderIsomorphisms := C.isClosedUnderIsomorphisms
  obtain ⟨B, i, hi, R, eZ, heZ, e, hJ⟩ := exists_closedSubstack_chart V A C
  have hstr := atlasStr_eq_of_chart V A C B i e
  have : LocallyOfFiniteType ((C.toStackOver V).atlasStr B) := by
    rw [hstr]; infer_instance
  have hdim_eq : ∀ z : B.U, TauCeti.topologicalKrullDimAt B.U z =
      TauCeti.topologicalKrullDimAt A.U (i z) := by
    intro z
    let K' := AlgebraicClosure (B.U.residueField z)
    let t : Spec (CommRingCat.of K') ⟶ B.U :=
      Spec.map (CommRingCat.ofHom (algebraMap (B.U.residueField z) K')) ≫
        B.U.fromSpecResidueField z
    have ht : t.base (IsLocalRing.closedPoint K') = z :=
      AlgebraicGeometry.Scheme.fromSpecResidueField_apply z _
    obtain ⟨p, hp⟩ := exists_nat_topologicalKrullDimAt_eq (i ≫ V.atlasStr A) z
    obtain ⟨q, hq⟩ := exists_nat_topologicalKrullDimAt_eq (V.atlasStr A) (i z)
    have hpq : p = q :=
      natDim_eq_of_chart (SmoothAtlas.isAlgebraicStack _ B) hVAlg B A C.objects.ι i e t
        (fun b => hJ _ _ b) (hdim _) (hVdim _) (by rw [ht]; exact hp)
        (by
          show TauCeti.topologicalKrullDimAt A.U
            (i.base (t.base (IsLocalRing.closedPoint K'))) = _
          rw [ht]; exact hq)
    rw [hp, hq, hpq]
  have hpre : StackPoints.ofScheme A.map ⁻¹' Set.range C.pointsMap = Set.range i :=
    preimage_range_pointsMap_eq_range C A.map R i eZ heZ
  have hquot := @IsOpenMap.isQuotientMap A.U (dmFiniteTypeProperStacks.points V.X)
    (dmFiniteTypeProperStacks.pointOfScheme V.X A.U A.map) _
    (dmFiniteTypeProperStacks.pointsTopology V.X)
    (smoothAtlas_pointOfScheme_isOpenMap V.X A)
    (smoothAtlas_pointOfScheme_continuous V.X A)
    (smoothAtlas_pointOfScheme_surjective V.X A)
  have hopen_iff : @IsOpen (dmFiniteTypeProperStacks.points V.X)
        (dmFiniteTypeProperStacks.pointsTopology V.X) (Set.range C.pointsMap) ↔
      @IsOpen A.U _ ((dmFiniteTypeProperStacks.pointOfScheme V.X A.U A.map) ⁻¹'
        Set.range C.pointsMap) :=
    (@Topology.IsCoinducing.isOpen_preimage A.U
      (dmFiniteTypeProperStacks.points V.X)
      (dmFiniteTypeProperStacks.pointOfScheme V.X A.U A.map) _
      (dmFiniteTypeProperStacks.pointsTopology V.X)
      (@Topology.IsQuotientMap.isCoinducing A.U
        (dmFiniteTypeProperStacks.points V.X) _
        (dmFiniteTypeProperStacks.pointsTopology V.X)
        (dmFiniteTypeProperStacks.pointOfScheme V.X A.U A.map) hquot) _).symm
  rw [hopen_iff]
  show IsOpen (StackPoints.ofScheme A.map ⁻¹' Set.range C.pointsMap)
  rw [hpre]
  exact isOpen_range_isClosedImmersion_of_topologicalKrullDimAt_eq (V.atlasStr A) i
    hdim_eq

end HodgeAtoms.Stack

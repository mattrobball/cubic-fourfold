module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.slice_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.slice_cover
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.immersion_quasi_compact_of_noetherian_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.equiv_points
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedProduct
import StacksFrontier.Topology.Noetherian.QuasiCompactLocally
import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u
variable {k : Type u} [Field k] {r : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))
local notation "stackOf" Z => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- Whiskering a 2-isomorphism of strong transformations by vertical
composition on the left, with associativity identifications. -/
theorem mixedSliceCover_whisker {F G H H' K : SchPseudofunctor.{u}} (m : F ⟶ G)
    {f : G ⟶ H} {f' : G ⟶ H'} {kk : H ⟶ K} {kk' : H' ⟶ K}
    (θ0 : @Iso (G ⟶ K) Pseudofunctor.StrongTrans.homCategory (f.vcomp kk) (f'.vcomp kk')) :
    Nonempty (@Iso (F ⟶ K) Pseudofunctor.StrongTrans.homCategory
      ((m.vcomp f).vcomp kk) (m.vcomp (f'.vcomp kk'))) := by
  letI : Category (Pseudofunctor.StrongTrans F K) :=
    Pseudofunctor.StrongTrans.homCategory
  exact ⟨(Pseudofunctor.StrongTrans.associator m f kk) ≪≫
    Bicategory.whiskerLeftIso m θ0 ≪≫
    (Pseudofunctor.StrongTrans.associator m f' kk').symm ≪≫
    eqToIso (show (m ≫ f') ≫ kk' = m.vcomp (f'.vcomp kk')
      from strongTrans_vcomp_assoc m f' kk')⟩

/-- Every point of a scheme stack comes from a point of the scheme. -/
theorem mixedSliceCover_points (s : Scheme.{u}) (x : StackPoints (schemeStack s)) :
    ∃ pt : s, x = StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack s).toSchPseudofunctor) pt := by
  obtain ⟨⟨W, hW, obj⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨Ω, hΩ, ⟨e⟩⟩ := hW
  haveI : Nontrivial Ω := hΩ.nontrivial
  obtain ⟨⟨h⟩⟩ := obj
  change W ⟶ s at h
  obtain ⟨I, hI⟩ := Ideal.exists_maximal Ω
  let ptΩ : Spec (CommRingCat.of Ω) := ⟨I, hI.isPrime⟩
  let ptW : W := e.inv.base ptΩ
  have happ : ∀ {X Y W : Scheme.{u}} (φ : X ⟶ Y) (k : W ⟶ X),
      ((schemeStackMap φ).app ⟨op W⟩).toFunctor.obj (schemePt k) = schemePt (k ≫ φ) := by
    intro X Y W φ k
    rw [schemePt_eq_mk, schemePt_eq_mk, HodgeAtoms.schemeStackMap_def]
    rfl
  have hx : (Quot.mk _ ⟨W, ⟨Ω, hΩ, ⟨e⟩⟩, schemePt h⟩ : StackPoints (schemeStack s)) =
      StackPoints.ofScheme (schemeStackMap h) ptW := by
    apply stackPoints_exact.mpr
    refine ⟨Spec (W.residueField ptW), ⟨W.residueField ptW, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      W.fromSpecResidueField ptW, 𝟙 _, ⟨?_⟩⟩
    dsimp only
    rw [schemePt_map, ← schemePt_eq_mk, happ, schemePt_map, schemePt_map]
    have hcomm : (W.fromSpecResidueField ptW).op.unop ≫ h =
        (𝟙 (Spec (W.residueField ptW))).op.unop ≫ (W.fromSpecResidueField ptW).op.unop ≫
          𝟙 W ≫ h := by simp
    exact eqToIso (congrArg schemePt hcomm)
  rw [← schemePt_eq_mk]
  exact ⟨h ptW, hx.trans (schemeStackMap_ofScheme_id h ptW)⟩

/-- The structure map of the image of a scheme point under a morphism to a
classifying stack factors through the structure map at the identity point:
naturality of the morphism. -/
theorem mixedSliceCover_twist
    {BT0 : StackOver S} (t : StackInGroupoids.Hom (schemeStack S) BT0.X)
    (W : Scheme.{u}) (m : W ⟶ S) :
    BT0.str ((t.app ⟨op W⟩).toFunctor.obj (schemePt m)) =
      m ≫ BT0.str ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))) := by
  have happ : ∀ {X Y W : Scheme.{u}} (φ : X ⟶ Y) (k : W ⟶ X),
      ((schemeStackMap φ).app ⟨op W⟩).toFunctor.obj (schemePt k) = schemePt (k ≫ φ) := by
    intro X Y W φ k
    rw [schemePt_eq_mk, schemePt_eq_mk, HodgeAtoms.schemeStackMap_def]
    rfl
  have hobj : ∀ {s W : Scheme.{u}} (x : (schemeStack s).toSchPseudofunctor.obj ⟨op W⟩),
      ∃ h : W ⟶ s, x = schemePt h := by
    intro s W x
    obtain ⟨⟨h⟩⟩ := x
    exact ⟨h, by rw [schemePt_eq_mk]⟩
  have hiso1 : (t.app ⟨op W⟩).toFunctor.obj (schemePt m) ≅
      (BT0.X.toSchPseudofunctor.map (m.op.toLoc)).toFunctor.obj
        ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))) := by
    have hs : ((schemeStack S).toSchPseudofunctor.map (m.op.toLoc)).toFunctor.obj
        (schemePt (𝟙 S)) = schemePt m := by
      rw [schemePt_map]
      simp
    refine eqToIso (congrArg (fun o => (t.app ⟨op W⟩).toFunctor.obj o) hs).symm ≪≫
      ⟨?_, ?_, ?_, ?_⟩
    · exact (t.naturality (m.op.toLoc)).hom.toNatTrans.app (schemePt (𝟙 S))
    · exact (t.naturality (m.op.toLoc)).inv.toNatTrans.app (schemePt (𝟙 S))
    · have h := congrArg Cat.Hom₂.toNatTrans (t.naturality (m.op.toLoc)).hom_inv_id
      simpa [NatTrans.comp_app] using
        congrFun (congrArg NatTrans.app h) (schemePt (𝟙 S))
    · have h := congrArg Cat.Hom₂.toNatTrans (t.naturality (m.op.toLoc)).inv_hom_id
      simpa [NatTrans.comp_app] using
        congrFun (congrArg NatTrans.app h) (schemePt (𝟙 S))
  have hiso2 : (BT0.toBase.app ⟨op W⟩).toFunctor.obj
        ((BT0.X.toSchPseudofunctor.map (m.op.toLoc)).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S)))) ≅
      ((schemeStack S).toSchPseudofunctor.map (m.op.toLoc)).toFunctor.obj
        ((BT0.toBase.app ⟨op S⟩).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S)))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (BT0.toBase.naturality (m.op.toLoc)).hom.toNatTrans.app _
    · exact (BT0.toBase.naturality (m.op.toLoc)).inv.toNatTrans.app _
    · have h := congrArg Cat.Hom₂.toNatTrans (BT0.toBase.naturality (m.op.toLoc)).hom_inv_id
      simpa [NatTrans.comp_app] using congrFun (congrArg NatTrans.app h) _
    · have h := congrArg Cat.Hom₂.toNatTrans (BT0.toBase.naturality (m.op.toLoc)).inv_hom_id
      simpa [NatTrans.comp_app] using congrFun (congrArg NatTrans.app h) _
  have hfin := Discrete.eq_of_hom
    (((BT0.toBase.app ⟨op W⟩).toFunctor.mapIso hiso1 ≪≫ hiso2).hom)
  have hobjz : (BT0.toBase.app ⟨op S⟩).toFunctor.obj
        ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))) =
      schemePt (BT0.str ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S)))) := by
    obtain ⟨h, hh⟩ := hobj ((BT0.toBase.app ⟨op S⟩).toFunctor.obj
      ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))))
    rw [hh]
    congr 1
    show h = Stack.pt (yoneda.obj S)
      ((BT0.toBase.app ⟨op S⟩).toFunctor.obj ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))))
    rw [hh, schemePt_eq_mk]
    rfl
  have heq : ((schemeStack S).toSchPseudofunctor.map (m.op.toLoc)).toFunctor.obj
        ((BT0.toBase.app ⟨op S⟩).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S)))) =
      schemePt (m ≫ BT0.str ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S)))) := by
    rw [hobjz]
    exact schemePt_map (m.op) _
  calc BT0.str ((t.app ⟨op W⟩).toFunctor.obj (schemePt m))
      = (((schemeStack S).toSchPseudofunctor.map (m.op.toLoc)).toFunctor.obj
          ((BT0.toBase.app ⟨op S⟩).toFunctor.obj
            ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))))).down.as := hfin
    _ = m ≫ BT0.str ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))) := by
        have h2 := congrArg (fun o => o.down.as) heq
        refine h2.trans ?_
        rw [schemePt_eq_mk]

/-- The structure map of a chart point is detected by the compatibility
isomorphism with the classifying morphism. -/
theorem mixedSliceCover_thetaStr {Q : StackOver S} {BT0 : StackOver S} (q : StackOver.Hom Q BT0)
    (t : StackInGroupoids.Hom (schemeStack S) BT0.X)
    {U : Over S} (c : StackInGroupoids.Hom (schemeStack U.left) Q.X)
    (θ0 : @Iso ((schemeStack U.left).toSchPseudofunctor ⟶
      BT0.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (c.vcomp q.left) ((schemeStackMap U.hom).vcomp t))
    (W : Scheme.{u}) (k' : W ⟶ U.left) :
    Q.str ((c.app ⟨op W⟩).toFunctor.obj (schemePt k')) =
      (k' ≫ U.hom) ≫ BT0.str ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))) := by
  have happ : ∀ {X Y W : Scheme.{u}} (φ : X ⟶ Y) (k : W ⟶ X),
      ((schemeStackMap φ).app ⟨op W⟩).toFunctor.obj (schemePt k) = schemePt (k ≫ φ) := by
    intro X Y W φ k
    rw [schemePt_eq_mk, schemePt_eq_mk, HodgeAtoms.schemeStackMap_def]
    rfl
  have h := hom_eq (yoneda.obj S) ((BT0.toBase.app ⟨op W⟩).toFunctor.map
    ((Pseudofunctor.StrongTrans.isoApp θ0 ⟨op W⟩).hom.toNatTrans.app (schemePt k')))
  have h1 : BT0.str ((q.left.app ⟨op W⟩).toFunctor.obj
        ((c.app ⟨op W⟩).toFunctor.obj (schemePt k'))) =
      BT0.str ((t.app ⟨op W⟩).toFunctor.obj
        (((schemeStackMap U.hom).app ⟨op W⟩).toFunctor.obj (schemePt k'))) := h
  rw [happ, mixedSliceCover_twist] at h1
  exact (q.str_app W _).symm.trans h1

/-- A self-map of the spectrum of a field that fixes every point of a
nonempty scheme over it is the identity. -/
theorem mixedSliceCover_u_eq_id {E : Over S} (u : S ⟶ S) [Nonempty E.left]
    (h : E.hom ≫ u = E.hom) :
    u = 𝟙 S := by
  have hcomp : (E.hom.appTop).hom.comp (u.appTop).hom = (E.hom.appTop).hom := by
    have h2 := congrArg (fun φ : E.left ⟶ S => φ.appTop) h
    rw [Scheme.Hom.comp_appTop] at h2
    exact congrArg CommRingCat.Hom.hom h2
  have hinv_hom : ∀ a : (S).presheaf.obj (op ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom a) = a := by
    intro a
    simpa using congrFun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom_inv_id) a
  have hinj : Function.Injective (E.hom.appTop).hom := by
    have hcompinj : Function.Injective ((E.hom.appTop).hom.comp
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)) :=
      RingHom.injective _
    intro x y hxy
    have h2 := hcompinj (show (E.hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x)) =
        (E.hom.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y)) by
      rw [hinv_hom, hinv_hom]; exact hxy)
    calc x = (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x) := (hinv_hom x).symm
      _ = (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom y) := by rw [h2]
      _ = y := hinv_hom y
  have huapp : ∀ a : (S).presheaf.obj (op ⊤), (u.appTop).hom a = a := by
    intro a
    apply hinj
    exact RingHom.congr_fun hcomp a
  apply ext_of_isAffine
  first
    | (rw [Scheme.Hom.id_appTop]; ext a; exact huapp a)
    | (ext a; simpa using huapp a)

/-- Pasting the scheme pullback square for the slice times a torsor total
space with the classifying cartesian square. -/
theorem mixedSliceCover_paste {E0 : Over S} {B0 B : Scheme.{u}} {P : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom (schemeStack S) P)
    (classifying : StackInGroupoids.Hom (schemeStack B0) P)
    (e0 : E0.left ⟶ B0) (iU : B ⟶ S)
    (hE : IsTwoCartesian (schemeStackMap E0.hom) (schemeStackMap e0) t classifying) :
    IsTwoCartesian (schemeStackMap (pullback.snd E0.hom iU))
      ((schemeStackMap (pullback.fst E0.hom iU)).vcomp (schemeStackMap e0))
      ((schemeStackMap iU).vcomp t) classifying := by
  have hpull := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback E0.hom iU)
  have hfin0 := isTwoCartesian_paste_left (isTwoCartesian_swap hE) hpull rfl rfl
  exact isTwoCartesian_swap hfin0

/-- Transporting a cartesian square along a fibrewise equivalence of apexes
that is the identity on the nose after composition. -/
theorem mixedSliceCover_transport {N N2 E0 S0 B0 : Scheme.{u}} {P : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom (schemeStack N) (schemeStack N2)} (hk : k.IsFiberwiseEquiv)
    (fst2 : N2 ⟶ N) (snd2 : N2 ⟶ E0) (n0 : N ⟶ S0) (e0 : E0 ⟶ B0)
    (t : StackInGroupoids.Hom (schemeStack S0) P)
    (classifying : StackInGroupoids.Hom (schemeStack B0) P)
    (cc : StackInGroupoids.Hom (schemeStack N) (schemeStack B0))
    (hk1 : k.vcomp (schemeStackMap fst2) = 𝟙 (schemeStack N).toSchPseudofunctor)
    (hk2 : k.vcomp ((schemeStackMap snd2).vcomp (schemeStackMap e0)) = cc)
    (hfin : IsTwoCartesian (schemeStackMap fst2)
      ((schemeStackMap snd2).vcomp (schemeStackMap e0)) ((schemeStackMap n0).vcomp t)
      classifying) :
    IsTwoCartesian (𝟙 (schemeStack N).toSchPseudofunctor) cc
      ((schemeStackMap n0).vcomp t) classifying := by
  have hT := isTwoCartesian_vcomp_fiberwiseEquiv hk hfin
  rwa [hk1, hk2] at hT

/-- The slice pullback maps to the mixed space, its points lie in the chosen
stratum piece, and the resulting lift is a finite surjective scheme cover. -/
theorem mixedSliceCover_cover {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S} (q : StackOver.Hom Q BT)
    {U : Over S} (c : StackInGroupoids.Hom (schemeStack U.left) Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) c)
    (he : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (B : Scheme.{u}) (i : B ⟶ U.left) (F : Set (StackPoints Q.X))
    (hB : ∀ b, StackPoints.ofScheme c (i b) ∈ F)
    (tests : ∀ (D : Scheme.{u}) (d : D ⟶ U.left), (∀ z, StackPoints.ofScheme c (d z) ∈ F) →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ D) (g : Y ⟶ B), IsFinite f ∧ Surjective f ∧
        IsTwoCartesian (schemeStackMap f) (schemeStackMap g)
          ((schemeStackMap d).vcomp c) ((schemeStackMap i).vcomp c))
    {Y : StackOver S} (hY : IsSeparatedDMFiniteType Y) (w : StackOver.Hom Y (a.mixed q))
    (hw : ∀ b, (w.left.app b).toFunctor.Full ∧ (w.left.app b).toFunctor.Faithful)
    (hF : ∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap w.left x) ∈ F)
    (hl : ∀ (N : Over S) [IsReduced N.left] (n : StackOver.Hom (stackOf N) (a.mixed q)),
      (∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap n.left x) ∈ F) →
      ∃ m : StackOver.Hom (stackOf N) Y, m.left.vcomp w.left = n.left)
    {E0 : Over S} (iU : B ⟶ S)
    [IsReduced (pullback E0.hom iU)]
    [IsSeparated (pullback.snd E0.hom iU ≫ iU)] [LocallyOfFiniteType (pullback.snd E0.hom iU ≫ iU)]
    [QuasiCompact (pullback.snd E0.hom iU ≫ iU)]
    (m : StackOver.Hom (stackOf (Over.mk (pullback.snd E0.hom iU ≫ iU))) (a.mixed q))
    (hm : HodgeAtoms.Stack.IsTwoCartesian m.left (schemeStackMap (pullback.snd E0.hom iU))
      (StackOver.twoFibreProductFst q a.classifying).left ((schemeStackMap i).vcomp c)) :
    ∃ p : StackOver.Hom (stackOf (Over.mk (pullback.snd E0.hom iU ≫ iU))) Y,
      IsFiniteSurjectiveSchemeCoverDMStack Y (Over.mk (pullback.snd E0.hom iU ≫ iU)) p ∧
        p.left.vcomp w.left = m.left := by
  have hTQ : (a.toQuotient q).left =
      (StackOver.twoFibreProductFst q a.classifying).left :=
    congrArg (fun φ => φ.left) (EdidinGrahamStablePair.toQuotient_def a q)
  have hpts : ∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap m.left x) ∈ F := by
    intro x
    obtain ⟨pt, rfl⟩ := mixedSliceCover_points (pullback E0.hom iU) x
    obtain ⟨commm⟩ := hm.twoCell
    let P := StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack (pullback E0.hom iU)).toSchPseudofunctor) pt
    have e1 := congrArg (fun f => stackPointsMap f (stackPointsMap m.left P)) hTQ
    have e2 := stackPointsMap_vcomp_apply m.left
      (StackOver.twoFibreProductFst q a.classifying).left P
    have e3 := congrFun (stackPointsMap_eq_of_nonempty_iso ⟨commm⟩) P
    have e4 := stackPointsMap_vcomp_apply (schemeStackMap (pullback.snd E0.hom iU))
      ((schemeStackMap i).vcomp c) P
    have e5 : stackPointsMap ((schemeStackMap i).vcomp c)
        (stackPointsMap (schemeStackMap (pullback.snd E0.hom iU)) P) =
        StackPoints.ofScheme c (i (pullback.snd E0.hom iU pt)) := by
      rw [stackPointsMap_ofScheme_comp, stackPointsMap_ofScheme_comp, ← schemeStackMap_id_eq,
        ← schemeStackMap_comp_eq, Category.id_comp, ofScheme_schemeStackMap_comp,
        ofScheme_schemeStackMap_comp]
    have hEq := e1.trans (e2.symm.trans (e3.trans (e4.trans e5)))
    exact (congrArg (fun y => y ∈ F) hEq).mpr (hB _)
  haveI : IsReduced (Over.mk (pullback.snd E0.hom iU ≫ iU)).left :=
    inferInstanceAs (IsReduced (pullback E0.hom iU))
  obtain ⟨p, hp⟩ := hl (Over.mk (pullback.snd E0.hom iU ≫ iU)) m hpts
  refine ⟨p, ?_, hp⟩
  have hsq : HodgeAtoms.Stack.IsTwoCartesian (schemeStackMap (pullback.snd E0.hom iU))
      (p.left.vcomp w.left) ((schemeStackMap i).vcomp c) ((a.toQuotient q).left) := by
    rw [hp, hTQ]
    exact isTwoCartesian_swap hm
  have htests' : ∀ (D : Scheme.{u}) (d : D ⟶ U.left),
      (∀ z, StackPoints.ofScheme c (d z) ∈ F) →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ D) (g : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)),
        IsFinite f ∧ Surjective f ∧
          IsTwoCartesian (schemeStackMap f) g ((schemeStackMap d).vcomp c)
            ((schemeStackMap i).vcomp c) := by
    intro D d hd
    obtain ⟨Y, f, g, hf, hsuf, hc⟩ := tests D d hd
    exact ⟨Y, f, schemeStackMap g, hf, hsuf, hc⟩
  haveI : IsSeparated (Over.mk (pullback.snd E0.hom iU ≫ iU)).hom :=
    inferInstanceAs (IsSeparated (pullback.snd E0.hom iU ≫ iU))
  haveI : LocallyOfFiniteType (Over.mk (pullback.snd E0.hom iU ≫ iU)).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd E0.hom iU ≫ iU))
  haveI : QuasiCompact (Over.mk (pullback.snd E0.hom iU ≫ iU)).hom :=
    inferInstanceAs (QuasiCompact (pullback.snd E0.hom iU ≫ iU))
  exact finiteSurjectiveCover_of_slice_tests c hs he ((schemeStackMap i).vcomp c) F htests' hY
    (Over.mk (pullback.snd E0.hom iU ≫ iU)) p w.left (a.toQuotient q).left hw hF
    (schemeStackMap (pullback.snd E0.hom iU)) hsq

/-- The total space of a torsor over a nonempty scheme, when it forms a
cartesian square with the classifying morphism, forces the twist of the
classifying morphism to be trivial on the base. -/
theorem mixedSliceCover_hEu {E0 B0 : Over S} {BT0 : StackOver S}
    (t : StackInGroupoids.Hom (schemeStack S) BT0.X)
    (classifying : StackOver.Hom (stackOf B0) BT0) (e0 : E0 ⟶ B0)
    (hE : IsTwoCartesian (schemeStackMap E0.hom) (schemeStackMap e0.left) t classifying.left) :
    E0.hom ≫ BT0.str ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S))) = E0.hom := by
  have happ : ∀ {X Y W : Scheme.{u}} (φ : X ⟶ Y) (k : W ⟶ X),
      ((schemeStackMap φ).app ⟨op W⟩).toFunctor.obj (schemePt k) = schemePt (k ≫ φ) := by
    intro X Y W φ k
    rw [schemePt_eq_mk, schemePt_eq_mk, HodgeAtoms.schemeStackMap_def]
    rfl
  have hstr : ∀ {P : Over S} {W : Scheme.{u}} (h : W ⟶ P.left),
      (stackOf P).str (schemePt h) = h ≫ P.hom := by
    intro P W h
    rw [schemePt_eq_mk]
    rfl
  obtain ⟨cell⟩ := hE.twoCell
  have h := hom_eq (yoneda.obj S) ((BT0.toBase.app ⟨op E0.left⟩).toFunctor.map
    ((Pseudofunctor.StrongTrans.isoApp cell ⟨op E0.left⟩).hom.toNatTrans.app
      (schemePt (𝟙 E0.left))))
  have h1 : BT0.str ((t.app ⟨op E0.left⟩).toFunctor.obj
        (((schemeStackMap E0.hom).app ⟨op E0.left⟩).toFunctor.obj (schemePt (𝟙 E0.left)))) =
      BT0.str ((classifying.left.app ⟨op E0.left⟩).toFunctor.obj
        (((schemeStackMap e0.left).app ⟨op E0.left⟩).toFunctor.obj (schemePt (𝟙 E0.left)))) := h
  rw [happ, happ, Category.id_comp, Category.id_comp, mixedSliceCover_twist] at h1
  exact h1.trans ((classifying.str_app E0.left _).trans ((hstr e0.left).trans (Over.w e0)))

/-- The value of a map of scheme stacks at a point of the source. -/
theorem mixedSliceCover_app {X Y W : Scheme.{u}} (φ : X ⟶ Y) (h : W ⟶ X) :
    ((schemeStackMap φ).app ⟨op W⟩).toFunctor.obj (schemePt h) = schemePt (h ≫ φ) := by
  rw [schemePt_eq_mk, schemePt_eq_mk, HodgeAtoms.schemeStackMap_def]
  rfl

/-- The structure map of a point of a scheme over the base. -/
theorem mixedSliceCover_str {P : Over S} {W : Scheme.{u}} (h : W ⟶ P.left) :
    (stackOf P).str (schemePt h) = h ≫ P.hom := by
  rw [schemePt_eq_mk]
  rfl

/-- Every object of a scheme stack is a map to the scheme. -/
theorem mixedSliceCover_exists_pt {s W : Scheme.{u}}
    (x : (schemeStack s).toSchPseudofunctor.obj ⟨op W⟩) : ∃ h : W ⟶ s, x = schemePt h := by
  obtain ⟨⟨h⟩⟩ := x
  exact ⟨h, by rw [schemePt_eq_mk]⟩

/-- A map of schemes over the base gives a map of their stacks over the base. -/
theorem mixedSliceCover_hom {P P' : Over S} (φ : P ⟶ P') :
    ∃ ψ : StackOver.Hom (stackOf P) (stackOf P'), ψ.left = schemeStackMap φ.left := by
  refine ⟨StackOver.ofAlgSpaceMap (Over.homMk (AlgSpace.ofScheme.map φ.left) ?_ :
    Over.mk (AlgSpace.ofScheme.map P.hom) ⟶ Over.mk (AlgSpace.ofScheme.map P'.hom)), ?_⟩
  · exact (AlgSpace.ofScheme.map_comp φ.left P'.hom).symm.trans
      (congrArg AlgSpace.ofScheme.map φ.w)
  · rw [StackOver.ofAlgSpaceMap_left]
    rfl

/-- The pullback of a torsor total space to a slice maps to the 2-fibre product, and this map is
the base change of the slice. -/
theorem mixedSliceCover_map {Q Z : StackOver S} (q : StackOver.Hom Q Z)
    (t : StackInGroupoids.Hom (schemeStack S) Z.X) {E P U : Over S} (e : E ⟶ P)
    (κ : StackOver.Hom (stackOf P) Z)
    (hE : IsTwoCartesian (schemeStackMap E.hom) (schemeStackMap e.left) t κ.left)
    (c : StackInGroupoids.Hom (schemeStack U.left) Q.X)
    (θ0 : @Iso ((schemeStack U.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.vcomp q.left) ((schemeStackMap U.hom).vcomp t))
    {B : Scheme.{u}} (i : B ⟶ U.left) :
    ∃ m : StackOver.Hom (stackOf (Over.mk (pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom))))
        (StackOver.twoFibreProduct q κ),
      IsTwoCartesian m.left (schemeStackMap (pullback.snd E.hom (i ≫ U.hom)))
        (StackOver.twoFibreProductFst q κ).left ((schemeStackMap i).vcomp c) := by
  have hu := mixedSliceCover_hEu t κ e hE
  let uT : S ⟶ S := Z.str ((t.app ⟨op S⟩).toFunctor.obj (schemePt (𝟙 S)))
  let L : StackOver S := ⟨schemeStack S, t.vcomp Z.toBase⟩
  have hL : ∀ {W : Scheme.{u}} (h : W ⟶ S), L.str (schemePt h) = h ≫ uT := fun {W} h =>
    mixedSliceCover_twist t W h
  have hsnd : pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom) ≫ uT =
      pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ uT) pullback.condition.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun z => pullback.fst E.hom (i ≫ U.hom) ≫ z) hu).trans pullback.condition)))
  obtain ⟨b, hb⟩ := mixedSliceCover_hom
    (Over.homMk (pullback.snd E.hom (i ≫ U.hom)) hsnd :
      Over.mk (pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom)) ⟶ Over.mk ((i ≫ U.hom) ≫ uT))
  obtain ⟨d, hd⟩ := mixedSliceCover_hom
    (Over.homMk (pullback.fst E.hom (i ≫ U.hom)) pullback.condition :
      Over.mk (pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom)) ⟶ E)
  obtain ⟨p, hp⟩ := mixedSliceCover_hom e
  obtain ⟨t', ht'⟩ : ∃ t' : StackOver.Hom L Z, t'.left = t :=
    ⟨StackOver.Hom.mk' t (fun W x => rfl), rfl⟩
  obtain ⟨π, hπ⟩ : ∃ π : StackOver.Hom (stackOf E) L, π.left = schemeStackMap E.hom := by
    refine ⟨StackOver.Hom.mk' (schemeStackMap E.hom) ?_, rfl⟩
    intro W x
    obtain ⟨h, rfl⟩ := mixedSliceCover_exists_pt x
    rw [mixedSliceCover_app, hL, mixedSliceCover_str, Category.assoc]
    exact congrArg (fun z => h ≫ z) hu
  obtain ⟨σ, hσ⟩ : ∃ σ : StackOver.Hom (stackOf (Over.mk ((i ≫ U.hom) ≫ uT))) L,
      σ.left = schemeStackMap (i ≫ U.hom) := by
    refine ⟨StackOver.Hom.mk' (schemeStackMap (i ≫ U.hom)) ?_, rfl⟩
    intro W x
    obtain ⟨h, rfl⟩ := mixedSliceCover_exists_pt x
    rw [mixedSliceCover_app, hL, mixedSliceCover_str]
    exact Category.assoc _ _ _
  obtain ⟨g, hg⟩ : ∃ g : StackOver.Hom (stackOf (Over.mk ((i ≫ U.hom) ≫ uT))) Q,
      g.left = (schemeStackMap i).vcomp c := by
    refine ⟨StackOver.Hom.mk' ((schemeStackMap i).vcomp c) ?_, rfl⟩
    intro W x
    obtain ⟨h, rfl⟩ := mixedSliceCover_exists_pt x
    show Q.str ((c.app ⟨op W⟩).toFunctor.obj
      (((schemeStackMap i).app ⟨op W⟩).toFunctor.obj (schemePt h))) = _
    rw [mixedSliceCover_app, mixedSliceCover_thetaStr q t c θ0, mixedSliceCover_str]
    simp only [Category.assoc, Over.mk_hom, uT]
  obtain ⟨θ1⟩ := mixedSliceCover_whisker (F := (schemeStack B).toSchPseudofunctor)
    (G := (schemeStack U.left).toSchPseudofunctor) (H := Q.X.toSchPseudofunctor)
    (H' := (schemeStack S).toSchPseudofunctor) (K := Z.X.toSchPseudofunctor)
    ((schemeStackMap i) : (schemeStack B).toSchPseudofunctor ⟶
      (schemeStack U.left).toSchPseudofunctor) (f := c) (f' := schemeStackMap U.hom)
    (kk := q.left) (kk' := t) θ0
  have hθ : Nonempty (@Iso ((schemeStack B).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (((schemeStackMap i).vcomp c).vcomp q.left)
      ((schemeStackMap (i ≫ U.hom)).vcomp t)) :=
    ⟨θ1 ≪≫ eqToIso (by rw [← strongTrans_vcomp_assoc, ← schemeStackMap_comp_eq])⟩
  obtain ⟨θ'⟩ := hθ
  rw [← hg, ← hσ, ← ht'] at θ'
  have hV : IsTwoCartesian b.left d.left σ.left π.left := by
    rw [hb, hd, hσ, hπ]
    exact isTwoCartesian_swap (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback _ _))
  have hE' : IsTwoCartesian π.left p.left t'.left κ.left := by
    rw [hπ, hp, ht']
    exact hE
  obtain ⟨m, hm⟩ := exists_cartesian_map_of_slice_square b d σ π p κ t' g q θ' hE' hV
  rw [hb, hg] at hm
  exact ⟨m, hm⟩

/-- When the base point map is over the base, the pullback of a torsor total space to a scheme is
the 2-fibre product with the classifying map. -/
theorem mixedSliceCover_target {Z : StackOver S} (t : StackInGroupoids.Hom (schemeStack S) Z.X)
    (ht : ∀ (W : Scheme.{u}) (h : W ⟶ S), Z.str ((t.app ⟨op W⟩).toFunctor.obj (schemePt h)) = h)
    {E P : Over S} (e : E ⟶ P) (κ : StackOver.Hom (stackOf P) Z)
    (hE : IsTwoCartesian (schemeStackMap E.hom) (schemeStackMap e.left) t κ.left)
    {B : Scheme.{u}} (j : B ⟶ S) [IsSeparated j] [LocallyOfFiniteType j] [QuasiCompact j] :
    ∃ (B' : StackOver S) (q' : StackOver.Hom B' Z), IsSeparatedDMFiniteType B' ∧
      ∃ (b : StackOver.Hom (stackOf (Over.mk (pullback.snd E.hom j ≫ j))) B')
        (c' : StackOver.Hom (stackOf (Over.mk (pullback.snd E.hom j ≫ j))) (stackOf P)),
        IsTwoCartesian b.left c'.left q'.left κ.left := by
  have h1 : IsSeparated (Over.mk j).hom := inferInstanceAs (IsSeparated j)
  have h2 : LocallyOfFiniteType (Over.mk j).hom := inferInstanceAs (LocallyOfFiniteType j)
  have h3 : QuasiCompact (Over.mk j).hom := inferInstanceAs (QuasiCompact j)
  obtain ⟨b, hb⟩ := mixedSliceCover_hom (Over.homMk (pullback.snd E.hom j) rfl :
    Over.mk (pullback.snd E.hom j ≫ j) ⟶ Over.mk j)
  obtain ⟨c', hc'⟩ := mixedSliceCover_hom ((Over.homMk (pullback.fst E.hom j) pullback.condition :
    Over.mk (pullback.snd E.hom j ≫ j) ⟶ E) ≫ e)
  obtain ⟨q', hq'⟩ : ∃ q' : StackOver.Hom (stackOf (Over.mk j)) Z,
      q'.left = (schemeStackMap j).vcomp t := by
    refine ⟨StackOver.Hom.mk' ((schemeStackMap j).vcomp t) ?_, rfl⟩
    intro W x
    obtain ⟨h, rfl⟩ := mixedSliceCover_exists_pt x
    show Z.str ((t.app ⟨op W⟩).toFunctor.obj
      (((schemeStackMap j).app ⟨op W⟩).toFunctor.obj (schemePt h))) = _
    rw [mixedSliceCover_app, ht, mixedSliceCover_str]
    rfl
  refine ⟨stackOf (Over.mk j), q', schemeStackOver_dm_ft (Over.mk j), b, c', ?_⟩
  rw [hb, hc', hq', Over.comp_left, schemeStackMap_comp_eq]
  exact mixedSliceCover_paste t κ.left e.left j hE

/-- Maps out of an empty scheme are equal. -/
theorem mixedSliceCover_hom_ext {X Y : Scheme.{u}} [IsEmpty X] (f g : X ⟶ Y) : f = g :=
  isInitialOfIsEmpty.hom_ext f g

/-- When the total space of the torsor is empty, its pullback to a scheme is again a 2-fibre
product with the classifying map. -/
theorem mixedSliceCover_target_of_isEmpty {Z : StackOver S}
    (t : StackInGroupoids.Hom (schemeStack S) Z.X)
    {E P : Over S} [IsEmpty E.left] (e : E ⟶ P) (κ : StackOver.Hom (stackOf P) Z)
    (hE : IsTwoCartesian (schemeStackMap E.hom) (schemeStackMap e.left) t κ.left)
    {B : Scheme.{u}} (j : B ⟶ S) (N : Over S) (hN : N = Over.mk (pullback.snd E.hom j ≫ j))
    [IsSeparated N.hom] [LocallyOfFiniteType N.hom] [QuasiCompact N.hom] :
    ∃ (B' : StackOver S) (q' : StackOver.Hom B' Z), IsSeparatedDMFiniteType B' ∧
      ∃ (b : StackOver.Hom (stackOf N) B') (c' : StackOver.Hom (stackOf N) (stackOf P)),
        IsTwoCartesian b.left c'.left q'.left κ.left := by
  obtain ⟨f⟩ : Nonempty (N ⟶ E) := by
    subst hN
    exact ⟨Over.homMk (pullback.fst E.hom j) pullback.condition⟩
  have : IsEmpty N.left := ⟨fun x => IsEmpty.false (f.left x)⟩
  have : IsEmpty ↥(pullback E.hom N.hom) := ⟨fun x => IsEmpty.false (pullback.fst E.hom N.hom x)⟩
  obtain ⟨c', hc'⟩ := mixedSliceCover_hom (f ≫ e)
  obtain ⟨q', hq'⟩ : ∃ q' : StackOver.Hom (stackOf N) Z,
      q'.left = (schemeStackMap N.hom).vcomp t := by
    refine ⟨StackOver.Hom.mk' ((schemeStackMap N.hom).vcomp t) ?_, rfl⟩
    intro W x
    obtain ⟨h, rfl⟩ := mixedSliceCover_exists_pt x
    have : IsEmpty W := ⟨fun w => IsEmpty.false (h w)⟩
    exact mixedSliceCover_hom_ext _ _
  let l : N.left ⟶ pullback E.hom N.hom :=
    pullback.lift f.left (𝟙 N.left) (mixedSliceCover_hom_ext _ _)
  have hl₁ : l ≫ pullback.snd E.hom N.hom = 𝟙 N.left := mixedSliceCover_hom_ext _ _
  have hl₂ : pullback.snd E.hom N.hom ≫ l = 𝟙 _ := mixedSliceCover_hom_ext _ _
  have hl₃ : l ≫ pullback.fst E.hom N.hom = f.left := mixedSliceCover_hom_ext _ _
  have hl : (schemeStackMap l).IsFiberwiseEquiv :=
    isFiberwiseEquiv_of_inverse (schemeStackMap l) (schemeStackMap (pullback.snd E.hom N.hom))
      ⟨eqToIso (by rw [← schemeStackMap_comp_eq, hl₁, schemeStackMap_id_eq]; rfl)⟩
      ⟨eqToIso (by rw [← schemeStackMap_comp_eq, hl₂, schemeStackMap_id_eq]; rfl)⟩
  refine ⟨stackOf N, q', schemeStackOver_dm_ft N, 𝟙 (stackOf N).toOver, c', ?_⟩
  change IsTwoCartesian (𝟙 (schemeStack N.left).toSchPseudofunctor) c'.left q'.left κ.left
  rw [hq', hc', Over.comp_left, schemeStackMap_comp_eq]
  exact mixedSliceCover_transport hl (pullback.snd E.hom N.hom) (pullback.fst E.hom N.hom) N.hom
    e.left t κ.left ((schemeStackMap f.left).vcomp (schemeStackMap e.left))
    (by rw [← schemeStackMap_comp_eq, hl₁, schemeStackMap_id_eq]; rfl)
    (by rw [← strongTrans_vcomp_assoc, ← schemeStackMap_comp_eq, hl₃])
    (mixedSliceCover_paste t κ.left e.left N.hom hE)

/-- One slice covers one stratum of a mixed space: the pullback of the slice
along the torsor total space maps to the mixed space, lifts to the stratum,
and forms a finite surjective scheme cover there. -/
theorem exists_mixed_slice_cover {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    {Q : StackOver S} (q : StackOver.Hom Q BT)
    (t : StackInGroupoids.Hom (schemeStack S) (StackOver.X BT))
    (E : Over S) [Smooth E.hom] [IsSeparated E.hom] [QuasiCompact E.hom]
    (e : E ⟶ a.pair.quotient)
    (hE : IsTwoCartesian (schemeStackMap E.hom) (schemeStackMap e.left) t a.classifying.left)
    {U : Over S} [IsSeparated U.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    (c : StackInGroupoids.Hom (schemeStack U.left) Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) c)
    (he : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (θ : Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
      (StackOver.X BT).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (c.vcomp q.left) ((schemeStackMap U.hom).vcomp t)))
    (B : Scheme.{u}) (i : B ⟶ U.left) [IsReduced B] [IsImmersion i]
    (F : Set (StackPoints Q.X)) (hB : ∀ b, StackPoints.ofScheme c (i b) ∈ F)
    (tests : ∀ (D : Scheme.{u}) (d : D ⟶ U.left), (∀ z, StackPoints.ofScheme c (d z) ∈ F) →
      ∃ (Y : Scheme.{u}) (f : Y ⟶ D) (g : Y ⟶ B), IsFinite f ∧ Surjective f ∧
        IsTwoCartesian (schemeStackMap f) (schemeStackMap g)
          ((schemeStackMap d).vcomp c) ((schemeStackMap i).vcomp c))
    {Y : StackOver S} (hY : IsSeparatedDMFiniteType Y) (w : StackOver.Hom Y (a.mixed q))
    (hw : ∀ b, (w.left.app b).toFunctor.Full ∧ (w.left.app b).toFunctor.Faithful)
    (hF : ∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap w.left x) ∈ F)
    (hl : ∀ (N : Over S) [IsReduced N.left] (n : StackOver.Hom (stackOf N) (a.mixed q)),
      (∀ x, stackPointsMap (a.toQuotient q).left (stackPointsMap n.left x) ∈ F) →
      ∃ m : StackOver.Hom (stackOf N) Y, m.left.vcomp w.left = n.left) :
    ∃ (N : Over S) (p : StackOver.Hom (stackOf N) Y),
      IsFiniteSurjectiveSchemeCoverDMStack Y N p ∧ IsSeparatedDMFiniteType (stackOf N) ∧
      ∃ (B' : StackOver S) (q' : StackOver.Hom B' BT), IsSeparatedDMFiniteType B' ∧
        ∃ (b : StackOver.Hom (stackOf N) B')
          (c' : StackOver.Hom (stackOf N) (stackOf a.pair.quotient)),
          IsTwoCartesian b.left c'.left q'.left a.classifying.left := by
  obtain ⟨θ0⟩ := θ
  have : CompactSpace U.left := QuasiCompact.compactSpace_of_compactSpace U.hom
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have : TopologicalSpace.NoetherianSpace U.left :=
    Stacks.noetherianSpace_of_isLocallyNoetherianSpace U.left
      (Stacks.AlgebraicGeometry.isLocallyNoetherianSpace_of_isLocallyNoetherian U.left)
  have : QuasiCompact i := quasiCompact_of_isImmersion_of_noetherianSpace i
  have : IsReduced (pullback E.hom (i ≫ U.hom)) :=
    Stacks.AlgebraicGeometry.isReduced_pullback E.hom (i ≫ U.hom)
  obtain ⟨m, hm⟩ := mixedSliceCover_map q t e a.classifying hE c θ0 i
  obtain ⟨p, hp, -⟩ := mixedSliceCover_cover a q c hs he B i F hB tests hY w hw hF hl
    (i ≫ U.hom) m hm
  let N : Over S := Over.mk (pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom))
  have h1 : IsSeparated N.hom :=
    inferInstanceAs (IsSeparated (pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom)))
  have h2 : LocallyOfFiniteType N.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom)))
  have h3 : QuasiCompact N.hom :=
    inferInstanceAs (QuasiCompact (pullback.snd E.hom (i ≫ U.hom) ≫ (i ≫ U.hom)))
  refine ⟨N, p, hp, schemeStackOver_dm_ft N, ?_⟩
  rcases isEmpty_or_nonempty E.left with h | h
  · exact mixedSliceCover_target_of_isEmpty t e a.classifying hE (i ≫ U.hom) N rfl
  · have hu := mixedSliceCover_u_eq_id _ (mixedSliceCover_hEu t a.classifying e hE)
    refine mixedSliceCover_target t (fun W x => ?_) e a.classifying hE (i ≫ U.hom)
    rw [mixedSliceCover_twist, hu, Category.comp_id]

end HodgeAtoms.Stack

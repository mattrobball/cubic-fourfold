module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The component at a point of an invertible square of strong transformations, as an
isomorphism in the fibre over that point. -/
@[no_expose]
def flatChartIsoCompApp {F G H G' : SchPseudofunctor.{u}}
    {b : F.StrongTrans G} {g : G.StrongTrans H} {φs : F.StrongTrans G'}
    {a : G'.StrongTrans H}
    (η : Iso (C := (F ⟶ H)) (b ≫ g) (φs ≫ a)) {T : Scheme.{u}} (x : F.obj ⟨op T⟩) :
    (g.app ⟨op T⟩).toFunctor.obj ((b.app ⟨op T⟩).toFunctor.obj x) ≅
      (a.app ⟨op T⟩).toFunctor.obj ((φs.app ⟨op T⟩).toFunctor.obj x) :=
  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op T⟩)).app x

/-- Compatibility for the isomorphism defined from a square component and a lift
isomorphism: mapping the lift isomorphism by `g` and composing with the inverse of the
defined isomorphism cancels the lift factors, leaving the square component followed by
the transport along the point identification. -/
theorem flatChartCompatEq {F G H G' : SchPseudofunctor.{u}}
    {b : F.StrongTrans G} {g : G.StrongTrans H} {φs : F.StrongTrans G'}
    {a : G'.StrongTrans H} {T : Scheme.{u}} {x : F.obj ⟨op T⟩} {y : G.obj ⟨op T⟩}
    {sPt : G'.obj ⟨op T⟩}
    (ηsqcomp : (g.app ⟨op T⟩).toFunctor.obj ((b.app ⟨op T⟩).toFunctor.obj x) ≅
      (a.app ⟨op T⟩).toFunctor.obj ((φs.app ⟨op T⟩).toFunctor.obj x))
    (ηT : (b.app ⟨op T⟩).toFunctor.obj x ≅ y)
    (hφsEq : (φs.app ⟨op T⟩).toFunctor.obj x = sPt) :
    (g.app ⟨op T⟩).toFunctor.map ηT.hom ≫
        ((eqToIso (congrArg (a.app ⟨op T⟩).toFunctor.obj hφsEq)).symm ≪≫
          ηsqcomp.symm ≪≫ (g.app ⟨op T⟩).toFunctor.mapIso ηT).inv =
      ηsqcomp.hom ≫ (a.app ⟨op T⟩).toFunctor.map (eqToHom hφsEq) := by
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, eqToIso.hom,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [eqToHom_map]

/-- The core square for a representation `R` of the 2-fibre product `X' ×_X h_U`:
the first projection followed by `g` is isomorphic to the representation projection
followed by the chart `a`, via associators, the product square, and the compatibility
of the representation equivalence with the second projection. -/
@[no_expose]
def flatChartEtaCore {X X' : StackInGroupoids.{u}} {U : Scheme.{u}}
    {g : StackInGroupoids.Hom X' X} {a : StackInGroupoids.Hom (schemeStack U) X}
    (R : SpaceRep g a) :
    Iso (C := (Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ X.toSchPseudofunctor))
      ((R.bicategoricalEquivalence.hom ≫
        (TauCeti.Stack.twoFiberProduct.fst g a)) ≫ g)
      ((HodgeAtoms.Stack.ofPresheafHom R.toBase) ≫ a) :=
  Bicategory.associator R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.fst g a) g ≪≫
    Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.iso g a) ≪≫
    (Bicategory.associator R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd g a) a).symm ≪≫
    Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase a

/-- The invertible square for a representation `R` of the 2-fibre product
`X' ×_X h_U`, whiskered along an étale presentation `π` of the representing space:
the presentation followed by the first projection and then `g` is isomorphic to the
scheme-stack map of the presenting scheme morphism `π.U → U` followed by the chart
`a`. -/
@[no_expose]
def flatChartSquare {X X' : StackInGroupoids.{u}} {U : Scheme.{u}}
    {g : StackInGroupoids.Hom X' X} {a : StackInGroupoids.Hom (schemeStack U) X}
    (R : SpaceRep g a) (π : EtalePresentation R.space) :
    Iso (C := (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj π.U) ⟶
        X.toSchPseudofunctor))
      ((Pseudofunctor.ofPresheafMap π.a) ≫
        ((R.bicategoricalEquivalence.hom ≫
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g a)) ≫ g))
      ((HodgeAtoms.schemeStackMap (yoneda.preimage (π.a ≫ R.toBase))) ≫ a) := by
  let πToBaseIso : Iso (C := (schemeStack π.U).toSchPseudofunctor ⟶
        (schemeStack U).toSchPseudofunctor)
      ((Pseudofunctor.ofPresheafMap π.a) ≫ (HodgeAtoms.Stack.ofPresheafHom R.toBase))
      (HodgeAtoms.schemeStackMap (yoneda.preimage (π.a ≫ R.toBase))) :=
    (Pseudofunctor.ofPresheafMapComp π.a R.toBase).symm ≪≫
      eqToIso (congrArg (Pseudofunctor.ofPresheafMap.{u + 1}
        (P := yoneda.obj π.U) (Q := yoneda.obj U))
        (by rw [yoneda.map_preimage] :
          π.a ≫ R.toBase = yoneda.map (yoneda.preimage (π.a ≫ R.toBase)))) ≪≫
      (@eqToIso ((schemeStack π.U).toSchPseudofunctor ⟶
        (schemeStack U).toSchPseudofunctor) _ _ _
        (HodgeAtoms.schemeStackMap_def _)).symm
  let ηsq1 := @Bicategory.whiskerLeftIso _ _
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj π.U))
    (Pseudofunctor.ofPresheaf.{u + 1} R.space) X.toSchPseudofunctor
    (Pseudofunctor.ofPresheafMap π.a)
    ((R.bicategoricalEquivalence.hom ≫
      (TauCeti.Stack.twoFiberProduct.fst g a)) ≫ g)
    ((HodgeAtoms.Stack.ofPresheafHom R.toBase) ≫ a) (flatChartEtaCore R)
  exact ηsq1 ≪≫
    (@Bicategory.associator _ _
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj π.U))
      (Pseudofunctor.ofPresheaf.{u + 1} R.space)
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) X.toSchPseudofunctor
      (Pseudofunctor.ofPresheafMap π.a)
      (HodgeAtoms.Stack.ofPresheafHom R.toBase) a).symm ≪≫
    Bicategory.whiskerRightIso πToBaseIso a

/-- Chart data at a geometric point: for a flat representable morphism `g` of
Deligne-Mumford stacks and a geometric point `x` of the source, there are flat étale
scheme charts as in `exists_flatEtaleChart_at_geometricPoint`, together with a lift
`t` of the point to the source chart (the comparison lifts and the compatibility of
the lifts are proved in `exists_flatEtaleChart_at_geometricPoint` from this data). -/
theorem exists_flatEtaleChart_data {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X)
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (x : GeometricPoint X') :
    ∃ (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) X),
      IsRepresentableWith (HoldsViaSome @Etale) a ∧
      ∃ (V : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack V) X'),
        IsRepresentableWith (HoldsViaSome @Etale) b ∧
        ∃ (f : V ⟶ U), AlgebraicGeometry.Flat f ∧
        ∃ (φs : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
          (_hφs : ∀ (T : Scheme.{u}) (w : T ⟶ V),
            (φs.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
              ULift.up (Discrete.mk (w ≫ f)))
          (_ηsq : Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
            (b ≫ g) (φs ≫ a)),
        ∃ (t : Spec (CommRingCat.of x.K) ⟶ V),
          Nonempty ((b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk t)) ≅
            (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) := by
  -- Étale atlas `a : h_U ⟶ X` of `X`.
  obtain ⟨U, a, haEt, haSurj⟩ := hX.exists_etale_atlas
  -- Representation `R` of `X' ×_X h_U`, flat on some étale presentation `π`.
  obtain ⟨R, hRflat⟩ := hg.2.2 U a
  obtain ⟨π, hπflat⟩ := (holdsViaSome_iff_exists R.toBase).mp hRflat
  set f : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toBase) with hf_def
  -- Lift `g(x)` to `U` over `Spec x.K`.
  let A : SmoothAtlas X.toSchPseudofunctor :=
    { U := U, map := a, isSmooth := repEtale_to_repSmooth a haEt,
      isSurjective := haSurj }
  let xObj : X'.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of x.K))⟩ :=
    (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))
  obtain ⟨s0, ⟨ηS0⟩⟩ := A.lift_geometricPoint x.K
    ((g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj xObj)
  -- The point `q` of `R.space` over `Spec x.K` from `x` and `s0`.
  let c : CategoricalPullback (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
      (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor :=
    ⟨xObj, ULift.up (Discrete.mk s0), ηS0.symm⟩
  let q : R.space.obj (op (Spec (CommRingCat.of x.K))) := R.pointOf c
  obtain ⟨eC⟩ := (R.pointOf_eq_iff (c := R.objOf q) (d := c)).mp (by rw [R.pointOf_objOf])
  -- Lift `q` along the presentation `π`: a section of the pullback étale surjection.
  let hr := π.isEtaleAtlas.relativelyRepresentable
  let qmap : yoneda.obj (Spec (CommRingCat.of x.K)) ⟶ R.space := yonedaEquiv.symm q
  have hs_surj : Surjective (hr.snd qmap) := π.isEtaleAtlas.surjective_snd qmap
  have hEtπ : Etale (hr.snd qmap) := π.isEtaleAtlas.etale_snd qmap
  have : LocallyOfFiniteType (hr.snd qmap) := inferInstance
  have : JacobsonSpace (hr.pullback qmap) :=
    LocallyOfFiniteType.jacobsonSpace (hr.snd qmap)
  obtain ⟨v₀, -⟩ := hs_surj.surj (IsLocalRing.closedPoint x.K)
  obtain ⟨v, -, hv⟩ := nonempty_inter_closedPoints (X := hr.pullback qmap) (Z := Set.univ)
    ⟨v₀, trivial⟩ isClosed_univ.isLocallyClosed
  let ksec : Spec (CommRingCat.of x.K) ⟶ hr.pullback qmap :=
    pointOfClosedPoint (hr.snd qmap) v hv
  have hksec : ksec ≫ hr.snd qmap = 𝟙 (Spec (CommRingCat.of x.K)) :=
    pointOfClosedPoint_comp _ v hv
  let t : Spec (CommRingCat.of x.K) ⟶ π.U := ksec ≫ hr.fst' qmap
  have ht_eq : π.a.app (op (Spec (CommRingCat.of x.K))) t = q := by
    have h1 : yoneda.map t ≫ π.a = qmap := by
      show yoneda.map (ksec ≫ hr.fst' qmap) ≫ π.a = qmap
      rw [Functor.map_comp, Category.assoc, hr.map_fst', hr.w, ← Category.assoc,
        ← Functor.map_comp, hksec]
      simp
    have h2 := congrArg (fun φ : yoneda.obj (Spec (CommRingCat.of x.K)) ⟶ R.space =>
      φ.app (op (Spec (CommRingCat.of x.K))) (𝟙 (Spec (CommRingCat.of x.K)))) h1
    simpa [qmap, yonedaEquiv_symm_app] using h2
  -- The chart `b` and its étale representability.
  let b : StackInGroupoids.Hom (schemeStack π.U) X' :=
    (Pseudofunctor.ofPresheafMap π.a).vcomp
      (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst g a))
  have hbEt : IsRepresentableWith (HoldsViaSome @Etale) b :=
    compositionRepresentableEtale _ _
      (etalePresentation_representable π).1
      (R.firstProjection_isRepresentableWith X'.isGroupoid haEt)
  -- `φs` and its object formula.
  have hφs : ∀ (T : Scheme.{u}) (w : T ⟶ π.U),
      ((HodgeAtoms.schemeStackMap f).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk w)) = ULift.up (Discrete.mk (w ≫ f)) := by
    intro T w
    rw [HodgeAtoms.schemeStackMap_def]
    refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T)).injective ?_
    rfl
  -- The square `ηsq`, from the product square whiskered along the presentation.
  let ηsq := flatChartSquare R π
  -- The component of `ηsq` at `t` as an isomorphism in `X(Spec x.K)`.
  let tPt : (schemeStack π.U).toSchPseudofunctor.obj
      ⟨op (Spec (CommRingCat.of x.K))⟩ := ULift.up (Discrete.mk t)
  let ηsqcomp := flatChartIsoCompApp ηsq tPt
  -- `ηT` from `t` over `x`, and `ηS` defined from the square.
  have hbObj : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj tPt =
      (R.objOf q).fst := by
    show (R.objOf (π.a.app (op (Spec (CommRingCat.of x.K))) t)).fst = (R.objOf q).fst
    rw [ht_eq]
  let ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj tPt ≅ xObj :=
    eqToIso hbObj ≪≫ (Limits.CategoricalPullback.π₁ _ _).mapIso eC
  let hφsEq : ((HodgeAtoms.schemeStackMap f).app
        ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj tPt =
      ULift.up (Discrete.mk (t ≫ f)) := hφs _ t
  have hηsq : Iso (C := (schemeStack π.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (b ≫ g) ((HodgeAtoms.schemeStackMap f) ≫ a) :=
    (@Bicategory.associator _ _
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj π.U))
      (Pseudofunctor.ofPresheaf.{u + 1} R.space)
      X'.toSchPseudofunctor X.toSchPseudofunctor
      (Pseudofunctor.ofPresheafMap π.a)
      (R.bicategoricalEquivalence.hom ≫
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g a)) g) ≪≫ ηsq
  exact ⟨U, a, haEt, π.U, b, hbEt, f, hπflat, HodgeAtoms.schemeStackMap f, hφs,
    hηsq, t, ⟨ηT⟩⟩

/-- Flat scheme charts at a geometric point: for a flat representable morphism `g` of
Deligne–Mumford stacks and a geometric point `x` of the source, there are étale scheme
charts `a : h_U ⟶ X` and `b : h_V ⟶ X'` forming a 2-commuting square with `g` over a flat
scheme morphism `f : V ⟶ U`, with lifts `s : Spec K ⟶ U` of `g(x)` and `t : Spec K ⟶ V` of
`x` compatible with `f` and with the 2-cell of the square. -/
@[blueprint "flat_etale_chart_at_geometric_point"]
theorem exists_flatEtaleChart_at_geometricPoint {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (x : GeometricPoint X') :
    ∃ (U : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack U) X),
      IsRepresentableWith (HoldsViaSome @Etale) a ∧
      ∃ (V : Scheme.{u}) (b : StackInGroupoids.Hom (schemeStack V) X'),
        IsRepresentableWith (HoldsViaSome @Etale) b ∧
        ∃ (f : V ⟶ U), AlgebraicGeometry.Flat f ∧
        ∃ (φs : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
          (hφs : ∀ (T : Scheme.{u}) (w : T ⟶ V),
            (φs.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk w)) =
              ULift.up (Discrete.mk (w ≫ f)))
          (hsq : Nonempty (Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
            (b ≫ g) (φs ≫ a))),
        ∃ (s : Spec (CommRingCat.of x.K) ⟶ U) (t : Spec (CommRingCat.of x.K) ⟶ V)
          (htf : t ≫ f = s),
          Nonempty ((b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk t)) ≅
            (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) ∧
          Nonempty ((a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
            (ULift.up (Discrete.mk s)) ≅
            (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
              ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
                (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))) ∧
          ∃ (ηT : (b.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
              (ULift.up (Discrete.mk t)) ≅
              (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
                (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K))))))
            (ηS : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
              (ULift.up (Discrete.mk s)) ≅
              (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
                ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
                  (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))))
            (ηsq : Iso (C := (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
              (b ≫ g) (φs ≫ a)),
            ((g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map ηT.hom) ≫ ηS.inv =
              ((ηsq.hom.as.app ⟨op (Spec (CommRingCat.of x.K))⟩).toNatTrans.app
                (ULift.up (Discrete.mk t))) ≫
                (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.map
                  (eqToHom ((hφs (Spec (CommRingCat.of x.K)) t).trans
                    (congrArg (fun w => ULift.up (Discrete.mk w)) htf))) := by
  obtain ⟨U, a, haEt, V, b, hbEt, f, hflat, φs, hφs, ηsq, t, ⟨ηT⟩⟩ :=
    exists_flatEtaleChart_data g hX hg x
  let ηsqcomp := flatChartIsoCompApp ηsq (ULift.up (Discrete.mk t))
  let hφsEq := hφs _ t
  let ηS : (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (t ≫ f))) ≅
      (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
        ((x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of x.K)))))) :=
    (eqToIso (congrArg (a.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.obj
      hφsEq)).symm ≪≫
      ηsqcomp.symm ≪≫
      (g.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor.mapIso ηT
  refine ⟨U, a, haEt, V, b, hbEt, f, hflat, φs, hφs, ⟨ηsq⟩,
    t ≫ f, t, rfl, ⟨ηT⟩, ⟨ηS⟩, ηT, ηS, ηsq, ?_⟩
  have hhom : ηsqcomp.hom =
      (ηsq.hom.as.app ⟨op (Spec (CommRingCat.of x.K))⟩).toNatTrans.app
        (ULift.up (Discrete.mk t)) := by
    exact congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk t)))
      (Pseudofunctor.StrongTrans.isoApp_hom ηsq ⟨op (Spec (CommRingCat.of x.K))⟩)
  rw [← hhom]
  exact flatChartCompatEq ηsqcomp ηT hφsEq

end HodgeAtoms.Stack

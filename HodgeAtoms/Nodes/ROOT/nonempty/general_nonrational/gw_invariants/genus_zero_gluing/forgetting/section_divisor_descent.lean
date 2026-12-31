module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import Mathlib.RingTheory.Regular.RegularSequence
import StacksFrontier.AlgebraicGeometry.Descent.MorphismProperty.LocalFiniteness
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_stack_hom_descent
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.classifying_map
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.regular_immersion_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

/-! # Descent of codimension-1 regular closed immersions and 2-Cartesian section cancellation -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An effective Cartier divisor ideal sheaf is locally cut out by a regular sequence of length 1. -/
theorem isLocallyRegular_one_of_isEffectiveCartier {X : Scheme.{u}}
    (I : X.IdealSheafData) (hI : I.IsEffectiveCartier) :
    I.IsLocallyRegular 1 := by
  rw [Scheme.IdealSheafData.isLocallyRegular_iff]
  intro y hy
  obtain ⟨U, hyU, a, ha, hspan⟩ := (Scheme.IdealSheafData.isEffectiveCartier_iff I).mp hI y
  have hof : Ideal.ofList [a] = Ideal.span {a} := by
    simp [Ideal.ofList]
  refine ⟨U, hyU, [a], rfl,
    ⟨(RingTheory.Sequence.isWeaklyRegular_singleton_iff Γ(X, U) a).mpr ha, ?_⟩, ?_⟩
  · intro htop
    have hI_top : I.ideal U = ⊤ := by
      rw [hspan, ← hof]
      rw [smul_eq_mul, Ideal.mul_top] at htop
      exact htop.symm
    have hz := (I.mem_support_iff_of_mem (U := U) hyU).mp hy
    rw [Scheme.mem_zeroLocus_iff] at hz
    refine hz 1 ?_ ((X.mem_basicOpen 1 y hyU).mpr (by rw [map_one]; exact isUnit_one))
    rw [hI_top]
    trivial
  · rw [hof, hspan]

/-- Every smooth atlas of a finite-type stack over a locally Noetherian base scheme is locally
Noetherian. -/
theorem isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X : StackOver B}
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (a : SmoothAtlas X.X.toSchPseudofunctor) :
    IsLocallyNoetherian a.U := by
  obtain ⟨_, A, -, hA_lft⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hX
  obtain ⟨R, π, hv_sm, hv_surj⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation X.X A a.map
  let v : π.U ⟶ a.U := yoneda.preimage (π.a ≫ R.toBase)
  let w : π.U ⟶ A.U := yoneda.preimage (π.a ≫ R.toSource)
  have hv : yoneda.map v = π.a ≫ R.toBase := yoneda.map_preimage _
  have hw : yoneda.map w = π.a ≫ R.toSource := yoneda.map_preimage _
  have hw_sm : Smooth w :=
    (holdsViaEvery_iff_forall R.toSource).mp
      ((holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
        R.isAlgebraicSpace R.toSource).mp
        (holdsViaSome_smooth_toSource R (schemeStack A.U).isGroupoid a.isSmooth)) π
  let x := π.a.app (op π.U) (𝟙 π.U)
  let d := (R.equiv (op π.U)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨x⟩⟩)
  have hb : d.snd = (show ULift.{u + 1} (Discrete (π.U ⟶ a.U)) from ⟨⟨v⟩⟩) := by
    refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj a.U) (op π.U)).injective ?_
    exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj a.U =>
      n.app (op π.U) (𝟙 π.U)) hv).symm.trans (Category.id_comp v)
  have hs : d.fst = (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨w⟩⟩) := by
    refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op π.U)).injective ?_
    exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj A.U =>
      n.app (op π.U) (𝟙 π.U)) hw).symm.trans (Category.id_comp w)
  have e : (A.map.app ⟨op π.U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (π.U ⟶ A.U)) from ⟨⟨w⟩⟩) ≅
    (a.map.app ⟨op π.U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (π.U ⟶ a.U)) from ⟨⟨v⟩⟩) :=
    (eqToIso (congrArg (A.map.app ⟨op π.U⟩).toFunctor.obj hs)).symm ≪≫ d.iso ≪≫
      eqToIso (congrArg (a.map.app ⟨op π.U⟩).toFunctor.obj hb)
  have hcomp : w ≫ X.atlasStr A = v ≫ X.atlasStr a :=
    (StacksBridge.str_atlasMap X A π.U w).symm.trans
      ((StacksBridge.str_eq_of_hom X e.hom).trans (StacksBridge.str_atlasMap X a π.U v))
  have : Smooth v := hv_sm
  have : Surjective v := hv_surj
  have : Smooth w := hw_sm
  have : LocallyOfFiniteType (X.atlasStr A) := hA_lft
  have : LocallyOfFiniteType (v ≫ X.atlasStr a) :=
    hcomp ▸ (inferInstance : LocallyOfFiniteType (w ≫ X.atlasStr A))
  have : LocallyOfFiniteType (X.atlasStr a) :=
    Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_of_fppf v (X.atlasStr a)
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (X.atlasStr a)

/-- Descent of `IsStackRegularClosedImmersionOfCodimension d` from a single smooth atlas
2-Cartesian square when all smooth atlases of the target are locally Noetherian. -/
theorem isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square
    {X Y : StackInGroupoids.{u}} {i : StackInGroupoids.Hom X Y} {d : ℕ}
    (c : SmoothAtlas Y.toSchPseudofunctor)
    {Q : Scheme.{u}} (j₀ : Q ⟶ c.U) [AlgebraicGeometry.IsClosedImmersion j₀]
    (b : StackInGroupoids.Hom (schemeStack Q) X)
    (hsq : IsTwoCartesian b (schemeStackMap j₀) i c.map)
    (hreg₀ : j₀.ker.IsLocallyRegular d)
    (hnoeth : ∀ a : SmoothAtlas Y.toSchPseudofunctor, IsLocallyNoetherian a.U) :
    IsStackRegularClosedImmersionOfCodimension d i := by
  rw [isStackRegularClosedImmersionOfCodimension_iff]
  have hcl : IsClosedImmersion i := by
    refine isClosedImmersion_of_isTwoCartesian_of_locallyLiftable hsq ?_
      (schemeStackMap_isClosedImmersion j₀)
    intro T y
    obtain ⟨cl, ⟨hcl⟩⟩ := exists_classifying_strongTrans.{0, u, u + 1, 0}
      (Y.toSchPseudofunctor.comp catULift.{0}) T (ULiftHom.objUp.{u + 1, 0} y)
    let t : StackInGroupoids.Hom (schemeStack T) Y := unliftStrongTrans.{0} cl
    have ht : (t.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅ y :=
      Iso.mk hcl.hom.down hcl.inv.down
        (congrArg ULift.down hcl.hom_inv_id) (congrArg ULift.down hcl.inv_hom_id)
    obtain ⟨R, π, hg_sm, hg_surj⟩ :=
      SmoothAtlas.atlasPullback_smooth_surj_etale_presentation Y c t
    let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
    let w : π.U ⟶ c.U := yoneda.preimage (π.a ≫ R.toSource)
    have hg_eq : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
    have hw_eq : yoneda.map w = π.a ≫ R.toSource := yoneda.map_preimage _
    have : Smooth g := hg_sm
    refine ⟨π.U, g, inferInstance, inferInstance, hg_surj,
      (show ULift.{u + 1} (Discrete (π.U ⟶ c.U)) from ⟨⟨w⟩⟩), ?_⟩
    let x := π.a.app (op π.U) (𝟙 π.U)
    let d₀ := (R.equiv (op π.U)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨x⟩⟩)
    have hfst : d₀.fst = (show ULift.{u + 1} (Discrete (π.U ⟶ c.U)) from ⟨⟨w⟩⟩) := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj c.U) (op π.U)).injective ?_
      exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj c.U =>
        n.app (op π.U) (𝟙 π.U)) hw_eq).symm.trans (Category.id_comp w)
    have hsnd : d₀.snd = (show ULift.{u + 1} (Discrete (π.U ⟶ T)) from ⟨⟨g⟩⟩) := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U)).injective ?_
      exact (congrArg (fun n : yoneda.obj π.U ⟶ yoneda.obj T =>
        n.app (op π.U) (𝟙 π.U)) hg_eq).symm.trans (Category.id_comp g)
    have e₁ : (c.map.app ⟨op π.U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (π.U ⟶ c.U)) from ⟨⟨w⟩⟩) ≅
      (t.app ⟨op π.U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (π.U ⟶ T)) from ⟨⟨g⟩⟩) :=
      (eqToIso (congrArg (c.map.app ⟨op π.U⟩).toFunctor.obj hfst)).symm ≪≫ d₀.iso ≪≫
        eqToIso (congrArg (t.app ⟨op π.U⟩).toFunctor.obj hsnd)
    let x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
      show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
    have hpt : (show (schemeStack T).toSchPseudofunctor.obj ⟨op π.U⟩ from ⟨⟨g⟩⟩) =
        ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x₀ := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U)).injective ?_
      exact (Category.comp_id g).symm.trans
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj T)
          g.op.toLoc x₀).symm
    have e₂ : (t.app ⟨op π.U⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (π.U ⟶ T)) from ⟨⟨g⟩⟩) ≅
      (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ((t.app ⟨op T⟩).toFunctor.obj x₀) :=
      (t.app ⟨op π.U⟩).toFunctor.mapIso (eqToIso hpt) ≪≫
        (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app x₀
    exact ⟨e₁ ≪≫ e₂ ≪≫ (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso ht⟩
  refine ⟨hcl, ⟨c⟩, fun a U j _ q hq => ?_⟩
  have : IsLocallyNoetherian a.U := hnoeth a
  suffices hreg : j.ker.IsLocallyRegular d by
    have key : ∀ z : U, ∃ V : a.U.affineOpens, ∃ rs : List Γ(a.U, V),
        j z ∈ (V : a.U.Opens) ∧ rs.length = d ∧
          RingTheory.Sequence.IsRegular Γ(a.U, V) rs ∧ Ideal.ofList rs = j.ker.ideal V := by
      intro z
      obtain ⟨V, hz, rs, hlen, hrs, hspan⟩ :=
        Scheme.IdealSheafData.isLocallyRegular_iff.1 hreg (j z)
          (Scheme.Hom.range_subset_ker_support j ⟨z, rfl⟩)
      exact ⟨V, rs, hz, hlen, hrs, hspan.symm⟩
    refine ⟨⟨inferInstance, fun z => ?_⟩, key⟩
    obtain ⟨V, rs, hz, -, hrs, hspan⟩ := key z
    exact ⟨V, hz, rs, hrs, hspan⟩
  obtain ⟨R, π, hv_sm, hv_surj⟩ :=
    SmoothAtlas.atlasPullback_smooth_surj_etale_presentation Y c a.map
  let V := π.U
  let v : V ⟶ a.U := yoneda.preimage (π.a ≫ R.toBase)
  let w : V ⟶ c.U := yoneda.preimage (π.a ≫ R.toSource)
  have hv : yoneda.map v = π.a ≫ R.toBase := yoneda.map_preimage _
  have hw : yoneda.map w = π.a ≫ R.toSource := yoneda.map_preimage _
  have : Smooth v := hv_sm
  have : Surjective v := hv_surj
  have : Smooth w :=
    (holdsViaEvery_iff_forall R.toSource).mp
      ((holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
        R.isAlgebraicSpace R.toSource).mp
        (holdsViaSome_smooth_toSource R (schemeStack c.U).isGroupoid a.isSmooth)) π
  have exists_left_iff : ∀ {A B C D : StackInGroupoids.{u}}
      {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
      {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
      (_ : IsTwoCartesian top left right bottom) (T : Scheme.{u})
      (p : C.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ u : A.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((left.app ⟨op T⟩).toFunctor.obj u ≅ p)) ↔
        ∃ u' : B.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((right.app ⟨op T⟩).toFunctor.obj u' ≅ (bottom.app ⟨op T⟩).toFunctor.obj p) := by
    intro A B C D top left right bottom hcart T p
    obtain ⟨θ, hθ⟩ := hcart.exists_lift_isEquivalence
    constructor
    · rintro ⟨u, ⟨e⟩⟩
      exact ⟨(top.app ⟨op T⟩).toFunctor.obj u,
        ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)).app u ≪≫
          (bottom.app ⟨op T⟩).toFunctor.mapIso e⟩⟩
    · rintro ⟨u', ⟨e⟩⟩
      let z : CategoricalPullback (right.app ⟨op T⟩).toFunctor (bottom.app ⟨op T⟩).toFunctor :=
        ⟨u', p, e⟩
      let M := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left θ).app
        ⟨op T⟩).toFunctor
      have : M.IsEquivalence := hθ (op T)
      exact ⟨M.objPreimage z, ⟨(CategoricalPullback.π₂ _ _).mapIso (M.objObjPreimageIso z)⟩⟩
  have hfactor : ∀ (T : Scheme.{u}) (t : T ⟶ V),
      (∃ g : T ⟶ U, g ≫ j = t ≫ v) ↔ ∃ g : T ⟶ Q, g ≫ j₀ = t ≫ w := by
    intro T t
    let x := π.a.app (op T) t
    let d₀ := (R.equiv (op T)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨x⟩⟩)
    let p₁ : (schemeStack a.U).toSchPseudofunctor.obj ⟨op T⟩ :=
      show ULift.{u + 1} (Discrete (T ⟶ a.U)) from ⟨⟨t ≫ v⟩⟩
    let p₂ : (schemeStack c.U).toSchPseudofunctor.obj ⟨op T⟩ :=
      show ULift.{u + 1} (Discrete (T ⟶ c.U)) from ⟨⟨t ≫ w⟩⟩
    have hfst : d₀.fst = p₂ := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj c.U) (op T)).injective ?_
      exact (congrArg (fun n : yoneda.obj V ⟶ yoneda.obj c.U => n.app (op T) t) hw).symm
    have hsnd : d₀.snd = p₁ := by
      refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj a.U) (op T)).injective ?_
      exact (congrArg (fun n : yoneda.obj V ⟶ yoneda.obj a.U => n.app (op T) t) hv).symm
    have he : (c.map.app ⟨op T⟩).toFunctor.obj p₂ ≅ (a.map.app ⟨op T⟩).toFunctor.obj p₁ :=
      (eqToIso (congrArg (c.map.app ⟨op T⟩).toFunctor.obj hfst)).symm ≪≫ d₀.iso ≪≫
        eqToIso (congrArg (a.map.app ⟨op T⟩).toFunctor.obj hsnd)
    have h₁ : (∃ g : T ⟶ U, g ≫ j = t ≫ v) ↔
        ∃ u : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (((schemeStackMap j).app ⟨op T⟩).toFunctor.obj u ≅ p₁) := by
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨⟨⟨g⟩⟩, ⟨eqToIso (congrArg (fun m : T ⟶ a.U =>
          (show ULift.{u + 1} (Discrete (T ⟶ a.U)) from ⟨⟨m⟩⟩)) hg)⟩⟩
      · rintro ⟨u, ⟨e⟩⟩
        exact ⟨Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op T) u,
          Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj a.U) e.hom⟩
    have h₂ : (∃ g : T ⟶ Q, g ≫ j₀ = t ≫ w) ↔
        ∃ u : (schemeStack Q).toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (((schemeStackMap j₀).app ⟨op T⟩).toFunctor.obj u ≅ p₂) := by
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨⟨⟨g⟩⟩, ⟨eqToIso (congrArg (fun m : T ⟶ c.U =>
          (show ULift.{u + 1} (Discrete (T ⟶ c.U)) from ⟨⟨m⟩⟩)) hg)⟩⟩
      · rintro ⟨u, ⟨e⟩⟩
        exact ⟨Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) (op T) u,
          Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj c.U) e.hom⟩
    rw [h₁, h₂, exists_left_iff hq T p₁, exists_left_iff hsq T p₂]
    constructor
    · rintro ⟨u', ⟨e⟩⟩
      exact ⟨u', ⟨e ≪≫ he.symm⟩⟩
    · rintro ⟨u', ⟨e⟩⟩
      exact ⟨u', ⟨e ≪≫ he⟩⟩
  have hideal : j.ker.comap v = j₀.ker.comap w := by
    have factor : ∀ {S₁ S₂ W : Scheme.{u}} (m : S₁ ⟶ S₂)
        [AlgebraicGeometry.IsClosedImmersion m] (f : W ⟶ S₂),
        (∃ g : W ⟶ S₁, g ≫ m = f) ↔ m.ker ≤ f.ker := by
      intro S₁ S₂ W m _ f
      constructor
      · rintro ⟨g, rfl⟩
        exact Scheme.Hom.le_ker_comp g m
      · intro hle
        exact ⟨IsClosedImmersion.lift m f hle, IsClosedImmersion.lift_fac _ _ _⟩
    have ker_le : ∀ {S₂ W : Scheme.{u}} (J : S₂.IdealSheafData) (f : W ⟶ S₂),
        J ≤ f.ker ↔ J.comap f = ⊥ := by
      intro S₂ W J f
      rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le, le_bot_iff]
    have key : ∀ (T : Scheme.{u}) (t : T ⟶ V),
        (j.ker.comap v).comap t = ⊥ ↔ (j₀.ker.comap w).comap t = ⊥ := by
      intro T t
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        ← ker_le, ← ker_le, ← factor, ← factor]
      exact hfactor T t
    have hle : ∀ (I J : V.IdealSheafData),
        (∀ (T : Scheme.{u}) (t : T ⟶ V), I.comap t = ⊥ → J.comap t = ⊥) → J ≤ I := by
      intro I J hIJ
      have h₀ : I.comap I.subschemeι = ⊥ := by
        rw [← ker_le, I.ker_subschemeι]
      have h₁ := hIJ _ _ h₀
      rwa [← ker_le, I.ker_subschemeι] at h₁
    exact le_antisymm (hle _ _ fun T t => (key T t).2) (hle _ _ fun T t => (key T t).1)
  have hpull : (j₀.ker.comap w).IsLocallyRegular d :=
    HodgeAtoms.isLocallyRegular_comap_of_flat w j₀.ker d hreg₀
  rw [← hideal] at hpull
  exact HodgeAtoms.isLocallyRegular_of_comap_of_flat v j.ker d hpull

/-- 2-Cartesian cancellation for a section of a stack morphism over a scheme-represented
pullback square. -/
theorem isTwoCartesian_section_of_retraction_square
    {M M' : StackInGroupoids.{u}} {Q C : Scheme.{u}}
    {q : StackInGroupoids.Hom M' M} {σ : StackInGroupoids.Hom M M'}
    {b : StackInGroupoids.Hom (schemeStack Q) M}
    {c : StackInGroupoids.Hom (schemeStack C) M'}
    {π : C ⟶ Q} {s : Q ⟶ C}
    (hbot : IsTwoCartesian c (schemeStackMap π) q b)
    (hε : (show M.toSchPseudofunctor ⟶ M'.toSchPseudofunctor from σ) ≫
         (show M'.toSchPseudofunctor ⟶ M.toSchPseudofunctor from q) ≅
         𝟙 M.toSchPseudofunctor)
    (hsπ : s ≫ π = 𝟙 Q)
    (α : (show (schemeStack Q).toSchPseudofunctor ⟶ M.toSchPseudofunctor from b) ≫
         (show M.toSchPseudofunctor ⟶ M'.toSchPseudofunctor from σ) ≅
         (show (schemeStack Q).toSchPseudofunctor ⟶ (schemeStack C).toSchPseudofunctor from
           schemeStackMap s) ≫
         (show (schemeStack C).toSchPseudofunctor ⟶ M'.toSchPseudofunctor from c)) :
    IsTwoCartesian b (schemeStackMap s) σ c := by
  obtain ⟨β, hβ⟩ := hbot.exists_lift_isEquivalence
  refine isTwoCartesian_of_lift_isEquivalence b (schemeStackMap s) σ c α fun Top => ?_
  let T : Scheme.{u} := Top.unop
  let σT : M.toSchPseudofunctor.obj ⟨op T⟩ ⥤ M'.toSchPseudofunctor.obj ⟨op T⟩ :=
    (σ.app ⟨op T⟩).toFunctor
  let qT : M'.toSchPseudofunctor.obj ⟨op T⟩ ⥤ M.toSchPseudofunctor.obj ⟨op T⟩ :=
    (q.app ⟨op T⟩).toFunctor
  let bT : (schemeStack Q).toSchPseudofunctor.obj ⟨op T⟩ ⥤ M.toSchPseudofunctor.obj ⟨op T⟩ :=
    (b.app ⟨op T⟩).toFunctor
  let cT : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩ ⥤ M'.toSchPseudofunctor.obj ⟨op T⟩ :=
    (c.app ⟨op T⟩).toFunctor
  let sT : (schemeStack Q).toSchPseudofunctor.obj ⟨op T⟩ ⥤
      (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩ :=
    ((schemeStackMap s).app ⟨op T⟩).toFunctor
  let πT : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩ ⥤
      (schemeStack Q).toSchPseudofunctor.obj ⟨op T⟩ :=
    ((schemeStackMap π).app ⟨op T⟩).toFunctor
  let L_top := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    σ c b (schemeStackMap s) α).app ⟨op T⟩).toFunctor
  let L_bot := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    q b c (schemeStackMap π) β).app ⟨op T⟩).toFunctor
  have : L_bot.IsEquivalence := hβ (op T)
  let εT : σT ⋙ qT ≅ 𝟭 (M.toSchPseudofunctor.obj ⟨op T⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hε ⟨op T⟩)
  let αT : ∀ k : (schemeStack Q).toSchPseudofunctor.obj ⟨op T⟩,
      σT.obj (bT.obj k) ≅ cT.obj (sT.obj k) :=
    fun k => TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u}
      σ c b (schemeStackMap s) α ⟨op T⟩ k
  let βT : ∀ k : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩,
      qT.obj (cT.obj k) ≅ bT.obj (πT.obj k) :=
    fun k => TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u}
      q b c (schemeStackMap π) β ⟨op T⟩ k
  have hQ_sub : ∀ (k₁ k₂ : (schemeStack Q).toSchPseudofunctor.obj ⟨op T⟩),
      Subsingleton (k₁ ⟶ k₂) :=
    fun k₁ k₂ => instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj Q) k₁ k₂
  have hC_sub : ∀ (k₁ k₂ : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
      Subsingleton (k₁ ⟶ k₂) :=
    fun k₁ k₂ => instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj C) k₁ k₂
  have hsT_obj : ∀ f : T ⟶ Q,
      sT.obj (show ULift.{u + 1} (Discrete (T ⟶ Q)) from ⟨⟨f⟩⟩) =
        (show ULift.{u + 1} (Discrete (T ⟶ C)) from ⟨⟨f ≫ s⟩⟩) := by
    intro f
    change (((schemeStackMap s).app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ Q)) from ⟨⟨f⟩⟩)) = _
    rw [schemeStackMap_def]
    rfl
  have hπT_obj : ∀ g : T ⟶ C,
      πT.obj (show ULift.{u + 1} (Discrete (T ⟶ C)) from ⟨⟨g⟩⟩) =
        (show ULift.{u + 1} (Discrete (T ⟶ Q)) from ⟨⟨g ≫ π⟩⟩) := by
    intro g
    change (((schemeStackMap π).app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ C)) from ⟨⟨g⟩⟩)) = _
    rw [schemeStackMap_def]
    rfl
  have : L_top.Faithful := ⟨fun _ => (hQ_sub _ _).elim _ _⟩
  have : L_top.Full := {
    map_surjective := fun {k₁ k₂} m => by
      let f₁ : T ⟶ Q := k₁.down.as
      let f₂ : T ⟶ Q := k₂.down.as
      have hk₁ : k₁ = (show ULift.{u + 1} (Discrete (T ⟶ Q)) from ⟨⟨f₁⟩⟩) := rfl
      have hk₂ : k₂ = (show ULift.{u + 1} (Discrete (T ⟶ Q)) from ⟨⟨f₂⟩⟩) := rfl
      have hs_eq : f₁ ≫ s = f₂ ≫ s := by
        have hm : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op T) (sT.obj k₁) =
            Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op T) (sT.obj k₂) :=
          hom_eq (yoneda.obj C) m.snd
        rwa [hk₁, hk₂, hsT_obj f₁, hsT_obj f₂] at hm
      have hf_eq : f₁ = f₂ := by
        calc
          f₁ = f₁ ≫ 𝟙 Q := (Category.comp_id f₁).symm
          _ = f₁ ≫ (s ≫ π) := by rw [hsπ]
          _ = (f₁ ≫ s) ≫ π := (Category.assoc f₁ s π).symm
          _ = (f₂ ≫ s) ≫ π := by rw [hs_eq]
          _ = f₂ ≫ (s ≫ π) := Category.assoc f₂ s π
          _ = f₂ ≫ 𝟙 Q := by rw [hsπ]
          _ = f₂ := Category.comp_id f₂
      have hk : k₁ = k₂ := by
        rw [hk₁, hk₂, hf_eq]
      subst hk
      have hmsnd : m.snd = 𝟙 (sT.obj k₁) := (hC_sub _ _).elim _ _
      have hcid : cT.map m.snd = 𝟙 (cT.obj (sT.obj k₁)) :=
        (congrArg cT.map hmsnd).trans (cT.map_id (sT.obj k₁))
      have hw : σT.map m.fst ≫ (αT k₁).hom = (αT k₁).hom :=
        m.w.trans ((congrArg (fun g => (αT k₁).hom ≫ g) hcid).trans (Category.comp_id _))
      have hσm : σT.map m.fst = 𝟙 (σT.obj (bT.obj k₁)) :=
        (cancel_mono (αT k₁).hom).mp (hw.trans (Category.id_comp _).symm)
      have hqσm : qT.map (σT.map m.fst) = 𝟙 (qT.obj (σT.obj (bT.obj k₁))) :=
        (congrArg qT.map hσm).trans (qT.map_id (σT.obj (bT.obj k₁)))
      have hnat : qT.map (σT.map m.fst) ≫ εT.hom.app (bT.obj k₁) =
          εT.hom.app (bT.obj k₁) ≫ m.fst := εT.hom.naturality m.fst
      have hnat' : εT.hom.app (bT.obj k₁) = εT.hom.app (bT.obj k₁) ≫ m.fst :=
        (Category.id_comp (εT.hom.app (bT.obj k₁))).symm.trans
          ((congrArg (fun g => g ≫ εT.hom.app (bT.obj k₁)) hqσm.symm).trans hnat)
      have hmfst : m.fst = 𝟙 (bT.obj k₁) :=
        (cancel_epi (εT.hom.app (bT.obj k₁))).mp (hnat'.symm.trans (Category.comp_id _).symm)
      refine ⟨𝟙 k₁, CategoricalPullback.hom_ext ?_ ?_⟩
      · exact (bT.map_id k₁).trans hmfst.symm
      · exact (sT.map_id k₁).trans hmsnd.symm
  }
  have : L_top.EssSurj := {
    mem_essImage := fun z => by
      let x := z.fst
      let kc := z.snd
      let φ : σT.obj x ≅ cT.obj kc := z.iso
      let c₀ : T ⟶ C := kc.down.as
      have hkc : kc = (show ULift.{u + 1} (Discrete (T ⟶ C)) from ⟨⟨c₀⟩⟩) := rfl
      let f : T ⟶ Q := c₀ ≫ π
      let kf : (schemeStack Q).toSchPseudofunctor.obj ⟨op T⟩ :=
        show ULift.{u + 1} (Discrete (T ⟶ Q)) from ⟨⟨f⟩⟩
      have hπc : πT.obj kc = kf := by
        rw [hkc, hπT_obj c₀]
      have hπsf : πT.obj (sT.obj kf) = kf := by
        rw [hsT_obj f, hπT_obj (f ≫ s)]
        have hcomp : (f ≫ s) ≫ π = f := by
          rw [Category.assoc, hsπ, Category.comp_id]
        exact congrArg (fun m : T ⟶ Q =>
          (show ULift.{u + 1} (Discrete (T ⟶ Q)) from ⟨⟨m⟩⟩)) hcomp
      let θf : bT.obj kf ≅ bT.obj kf :=
        (εT.app (bT.obj kf)).symm ≪≫ qT.mapIso (αT kf) ≪≫
          βT (sT.obj kf) ≪≫ bT.mapIso (eqToIso hπsf)
      let ψ : x ≅ bT.obj kf :=
        (εT.app x).symm ≪≫ qT.mapIso φ ≪≫ βT kc ≪≫ bT.mapIso (eqToIso hπc)
      let ψ' : x ≅ bT.obj kf := ψ ≪≫ θf.symm
      let ω' : cT.obj (sT.obj kf) ≅ cT.obj kc :=
        (αT kf).symm ≪≫ σT.mapIso ψ'.symm ≪≫ φ
      have hcomm : qT.map ω'.hom ≫ (βT kc).hom =
          (βT (sT.obj kf)).hom ≫ bT.map (eqToIso (hπsf.trans hπc.symm)).hom := by
        have hnat := εT.hom.naturality ψ'.inv
        change qT.map (σT.map ψ'.inv) ≫ εT.hom.app x =
          εT.hom.app (bT.obj kf) ≫ ψ'.inv at hnat
        have hqσ : qT.map (σT.map ψ'.inv) =
            εT.hom.app (bT.obj kf) ≫ ψ'.inv ≫ εT.inv.app x := by
          rw [← Category.assoc, ← hnat, Category.assoc, εT.hom_inv_id_app]
          exact (Category.comp_id _).symm
        have hψ : εT.inv.app x ≫ qT.map φ.hom ≫ (βT kc).hom =
            ψ.hom ≫ bT.map (eqToIso hπc).inv := by
          have : ψ.hom = εT.inv.app x ≫ qT.map φ.hom ≫ (βT kc).hom ≫
              bT.map (eqToIso hπc).hom := by
            simp [ψ]
          rw [this, Category.assoc, Category.assoc, Category.assoc,
            ← bT.map_comp, Iso.hom_inv_id, bT.map_id, Category.comp_id]
        have hθ : qT.map (αT kf).inv ≫ εT.hom.app (bT.obj kf) ≫ θf.hom =
            (βT (sT.obj kf)).hom ≫ bT.map (eqToIso hπsf).hom := by
          have : θf.hom = εT.inv.app (bT.obj kf) ≫ qT.map (αT kf).hom ≫
              (βT (sT.obj kf)).hom ≫ bT.map (eqToIso hπsf).hom := by
            simp [θf]
          rw [this, ← Category.assoc (εT.hom.app (bT.obj kf)), εT.hom_inv_id_app,
            Category.id_comp, ← Category.assoc, ← qT.map_comp, Iso.inv_hom_id,
            qT.map_id, Category.id_comp]
        calc
          qT.map ω'.hom ≫ (βT kc).hom
              = qT.map (αT kf).inv ≫ qT.map (σT.map ψ'.inv) ≫ qT.map φ.hom ≫ (βT kc).hom := by
                simp [ω', qT.map_comp, Category.assoc]
          _ = qT.map (αT kf).inv ≫ (εT.hom.app (bT.obj kf) ≫ θf.hom ≫ ψ.inv ≫ εT.inv.app x) ≫
                qT.map φ.hom ≫ (βT kc).hom := by
                rw [hqσ]; simp [ψ', Category.assoc]
          _ = (qT.map (αT kf).inv ≫ εT.hom.app (bT.obj kf) ≫ θf.hom) ≫
                ψ.inv ≫ (εT.inv.app x ≫ qT.map φ.hom ≫ (βT kc).hom) := by
                simp [Category.assoc]
          _ = ((βT (sT.obj kf)).hom ≫ bT.map (eqToIso hπsf).hom) ≫
                ψ.inv ≫ (ψ.hom ≫ bT.map (eqToIso hπc).inv) := by
                rw [hθ, hψ]
          _ = (βT (sT.obj kf)).hom ≫ bT.map (eqToIso hπsf).hom ≫ bT.map (eqToIso hπc).inv := by
                rw [← Category.assoc ψ.inv ψ.hom, Iso.inv_hom_id, Category.id_comp, Category.assoc]
          _ = (βT (sT.obj kf)).hom ≫ bT.map (eqToIso (hπsf.trans hπc.symm)).hom := by
                rw [← bT.map_comp]
                congr 2
      let mbot : L_bot.obj (sT.obj kf) ⟶ L_bot.obj kc :=
        ⟨ω'.hom, (eqToIso (hπsf.trans hπc.symm)).hom, hcomm⟩
      let u : sT.obj kf ⟶ kc := L_bot.preimage mbot
      have hu_eq : sT.obj kf = kc := by
        refine (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op T)).injective ?_
        exact hom_eq (yoneda.obj C) u
      have hu_iso : u = (eqToIso hu_eq).hom := (hC_sub _ _).elim _ _
      have hcu : cT.map (eqToIso hu_eq).hom = ω'.hom := by
        have hmap := congrArg CategoricalPullback.Hom.fst (L_bot.map_preimage mbot)
        change cT.map u = ω'.hom at hmap
        rwa [hu_iso] at hmap
      refine ⟨kf, ⟨CategoricalPullback.mkIso ψ'.symm (eqToIso hu_eq) ?_⟩⟩
      change σT.map ψ'.inv ≫ φ.hom = (αT kf).hom ≫ cT.map (eqToIso hu_eq).hom
      rw [hcu]
      simp [ω']
  }
  exact { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }

end HodgeAtoms.Stack

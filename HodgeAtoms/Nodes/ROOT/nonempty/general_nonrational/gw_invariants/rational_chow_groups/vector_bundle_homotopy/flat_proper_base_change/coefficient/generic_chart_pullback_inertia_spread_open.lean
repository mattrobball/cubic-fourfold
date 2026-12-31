module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.dm_separated_finite_self_isom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.chart_locally_of_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.representative_properties
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_delignemumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Step of `genericChartPullbackSpreadSpaceRep`: triviality of the inertia
of the pullback stack spreads from the generic point to an open neighbourhood.
The pullback stack is a proper Deligne-Mumford stack over `U_V` with finite
inertia; the locus of points of `U_V` over which some object of the pullback
has a nontrivial automorphism is the closed image of the nontrivial part of
the inertia stack (the inertia minus its identity section). It does not
contain the generic point by the hypothesis `hgen`: a point of that image
over the generic point would give an object over some extension field of
the residue field at the generic point with a nontrivial automorphism,
contrary to `hgen` for that extension. Triviality over the residue field
alone would not suffice (for `Bμ₃` over `ℝ` every real automorphism is
trivial, but the trivial torsor over `ℂ` has three), so `hgen` is assumed
over every extension field. The complement of the closed image is an open
`Ω` containing the generic point over which every object of the restricted
pullback has only the identity automorphism. -/
@[blueprint "generic_chart_pullback_inertia_spread_open"]
theorem genericChartPullbackInertiaSpreadOpen {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgen : ∀ (L : Type u) [Field L]
        (a : U_V.residueField (genericPoint U_V) →+* L)
        (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left aV).obj
          ⟨op (Spec (CommRingCat.of L))⟩),
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV).app
            ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj x =
          ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a) ≫
              U_V.fromSpecResidueField (genericPoint U_V))) →
        ∀ α : x ⟶ x, α = 𝟙 x) :
    ∃ Ω : U_V.Opens, (genericPoint U_V : U_V) ∈ Ω ∧
      ∀ (B : Scheme.{u}) (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q.left
          ((HodgeAtoms.schemeStackMap Ω.ι).vcomp aV)).obj ⟨op B⟩),
        ∀ α : x ⟶ x, α = 𝟙 x := by
  classical
  -- Step 1: Elementary scheme lemmas for sections of finite / unramified morphisms.
  have hsec_open : ∀ {X' Y' : Scheme.{u}} (e : X' ⟶ Y') (s : Y' ⟶ X'),
      s ≫ e = 𝟙 Y' → FormallyUnramified e → LocallyOfFiniteType e →
      IsOpenImmersion s := by
    intro X' Y' e s hse _ _
    let k : X' ⟶ Limits.pullback e e :=
      Limits.pullback.lift (𝟙 X') (e ≫ s) (by simp [Category.assoc, hse])
    have hpb : IsPullback s s (Limits.pullback.diagonal e) k := by
      refine IsPullback.of_isLimit (Limits.PullbackCone.isLimitAux'
        (Limits.PullbackCone.mk s s (by
          apply Limits.pullback.hom_ext
          · simp [k, Category.assoc]
          · simp [k, Category.assoc, reassoc_of% hse])) fun c => ?_)
      have h1 : c.fst = c.snd := by
        have h := congrArg (· ≫ Limits.pullback.fst e e) c.condition
        simpa [Category.assoc, k] using h
      have h2 : c.fst = c.snd ≫ e ≫ s := by
        have h := congrArg (· ≫ Limits.pullback.snd e e) c.condition
        simpa [Category.assoc, k] using h
      refine ⟨c.snd ≫ e, ?_, ?_, fun _ hl₂ => ?_⟩
      · simpa [Category.assoc] using h2.symm
      · simpa [Category.assoc] using h2.symm.trans h1
      · have h3 := congrArg (· ≫ e) hl₂
        simpa [Category.assoc, hse] using h3
    exact MorphismProperty.of_isPullback hpb (inferInstance : IsOpenImmersion (Limits.pullback.diagonal e))
  have hsec_eq : ∀ {X' Y' S' : Scheme.{u}} (e : X' ⟶ Y') (s : Y' ⟶ X'),
      s ≫ e = 𝟙 Y' → IsOpenImmersion s →
      ∀ (h : S' ⟶ X'), Set.range h ⊆ Set.range s → h = h ≫ e ≫ s := by
    intro X' Y' S' e s hse _ h H
    have hl : IsOpenImmersion.lift s h H = h ≫ e := by
      rw [← Category.comp_id (IsOpenImmersion.lift s h H), ← hse, ← Category.assoc,
        IsOpenImmersion.lift_fac]
    calc h = IsOpenImmersion.lift s h H ≫ s := (IsOpenImmersion.lift_fac s h H).symm
      _ = h ≫ e ≫ s := by rw [hl, Category.assoc]
  -- Step 2: Finite, formally unramified inertia scheme for any map from a scheme to an
  -- integral closed substack.
  have hInertia : ∀ {Z : StackOver (Spec (CommRingCat.of K))}
      (Y : IntegralClosedSubstack Z) (T : Scheme.{u})
      (a : StackInGroupoids.Hom (schemeStack T) Y.W.toStack),
      ∃ (R : SpaceRep a a) (I : Scheme.{u}) (p : I ⟶ T)
        (e : yoneda.obj I ≅ R.isomSpace),
        e.hom ≫ R.isomToBase = yoneda.map p ∧
        IsFinite p ∧ FormallyUnramified p ∧ LocallyOfFinitePresentation p := by
    intro Z Y T a
    have hYDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack Y.W.toStack := by
      simpa [dmFiniteTypeProperStacks] using closedSubstack_is_delignemumford Z Y
    have hYsep : dmFiniteTypeProperStacks.IsSeparatedStack (Y.W.toStackOver Z) :=
      closedSubstack_is_separated Z Y
    obtain ⟨R, -⟩ := (hYDM.isAlgebraicStack.diagonal T a).2.2 T a
    have hfinPres : MorphismProperty.presheaf @IsFinite R.isomToBase :=
      dmSeparated_finiteSelfIsom (Y.W.toStackOver Z)
        (closedSubstack_is_delignemumford Z Y) hYsep T a R
    obtain ⟨I, e, hfin⟩ := (IntegralSubstack.finite_presheaf_iff R.isomToBase).mp hfinPres
    set p : I ⟶ T := yoneda.preimage (e.hom ≫ R.isomToBase)
    have hbase : e.hom ≫ R.isomToBase = yoneda.map p := (yoneda.map_preimage _).symm
    obtain ⟨π, hUnr, -⟩ :=
      HodgeAtoms.Stack.unramified_diagonal_of_dm Y.W.toStack hYDM T a a R
    have hLFP := IntegralSubstack.inertia_chart_locally_of_finite_presentation Z Y T a R π
      hYDM Y.isFiniteType
    obtain ⟨hunr, hlfp⟩ := IntegralSubstack.inertia_representative_properties
      R.isomToBase I p e hbase π hUnr hLFP
    exact ⟨R, I, p, e, hbase, hfin, hunr, hlfp⟩
  -- Step 3: Functorial bijection between automorphisms of `a(g)` and sections of `I ⟶ T`.
  have hToSec : ∀ {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
      (a : (schemeStack T).toSchPseudofunctor.StrongTrans G)
      (R : SpaceRep a a) (I : Scheme.{u}) (p : I ⟶ T)
      (e : yoneda.obj I ≅ R.isomSpace),
      e.hom ≫ R.isomToBase = yoneda.map p →
      ∃ toSec : ∀ {S' : Scheme.{u}} (g : S' ⟶ T),
          ((a.app ⟨op S'⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨g⟩⟩) ≅
          (a.app ⟨op S'⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨g⟩⟩)) → (S' ⟶ I),
        (∀ {S' : Scheme.{u}} (g : S' ⟶ T) (α), toSec g α ≫ p = g) ∧
        (∀ {S' : Scheme.{u}} (g : S' ⟶ T) (α β), toSec g α = toSec g β → α = β) ∧
        (∀ {S' : Scheme.{u}} (σ : S' ⟶ I),
          ∃ α, toSec (σ ≫ p) α = σ) ∧
        (∀ {S' S'' : Scheme.{u}} (f : S'' ⟶ S') (g : S' ⟶ T)
          (α : (a.app ⟨op S'⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨g⟩⟩) ≅ _),
          f ≫ toSec g α = toSec (f ≫ g)
            ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨g⟩⟩) ≪≫
              (G.map f.op.toLoc).toFunctor.mapIso α ≪≫
              ((Cat.Hom.toNatIso (a.naturality f.op.toLoc)).app
                (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨g⟩⟩)).symm)) := by
    intro G T a R I p e hbase
    have htoBase_eq : ∀ {S' : Scheme.{u}} (z : R.isomSpace.obj (op S')),
        R.isomToBase.app (op S') z =
          R.toBase.app (op S') ((Limits.equalizer.ι R.toSource R.toBase).app (op S') z) := by
      intro S' z
      have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
        (congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app (op S'))
          (SpaceRep.isomToBase_eq R)) z
      exact h1.trans (CategoryTheory.comp_apply _ _ _)
    have hinv_comp : ∀ {S' : Scheme.{u}} (σ : S' ⟶ I),
        R.isomToBase.app (op S') (e.hom.app (op S') σ) = σ ≫ p := by
      intro S' σ
      have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app hbase (op S')) σ
      rw [NatTrans.comp_app, CategoryTheory.comp_apply] at h1
      exact h1
    let hmkZ : ∀ {S' : Scheme.{u}} (y : R.space.obj (op S')),
        R.toSource.app (op S') y = R.toBase.app (op S') y →
        R.isomSpace.obj (op S') := fun {S'} y hy =>
      (Limits.PreservesEqualizer.iso ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op S'))
        R.toSource R.toBase).inv
        ((Limits.Types.equalizerIso (R.toSource.app (op S'))
          (R.toBase.app (op S'))).inv ⟨y, hy⟩)
    have hmkZ_ι : ∀ {S' : Scheme.{u}} (y : R.space.obj (op S'))
        (hy : R.toSource.app (op S') y = R.toBase.app (op S') y),
        (Limits.equalizer.ι R.toSource R.toBase).app (op S') (hmkZ y hy) = y := by
      intro S' y hy
      dsimp only [hmkZ]
      have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
        (Limits.PreservesEqualizer.iso_inv_ι ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op S'))
          R.toSource R.toBase)
        ((Limits.Types.equalizerIso (R.toSource.app (op S'))
          (R.toBase.app (op S'))).inv ⟨y, hy⟩)
      rw [CategoryTheory.comp_apply] at h1
      have hEv := ConcreteCategory.congr_hom (CC := fun X => X)
        (evaluation_obj_map (C := Scheme.{u}ᵒᵖ) (D := Type u) (X := op S')
          (Limits.equalizer.ι R.toSource R.toBase))
        ((Limits.PreservesEqualizer.iso ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op S'))
          R.toSource R.toBase).inv
          ((Limits.Types.equalizerIso (R.toSource.app (op S'))
            (R.toBase.app (op S'))).inv ⟨y, hy⟩))
      have h2 := ConcreteCategory.congr_hom (CC := fun X => X)
        (Limits.Types.equalizerIso_inv_comp_ι (R.toSource.app (op S'))
          (R.toBase.app (op S'))) ⟨y, hy⟩
      rw [CategoryTheory.comp_apply] at h2
      exact (hEv.symm.trans h1).trans h2
    have hι_inj : ∀ {S' : Scheme.{u}},
        Function.Injective ((Limits.equalizer.ι R.toSource R.toBase).app (op S')) := by
      intro S'
      have : Mono ((Limits.equalizer.ι R.toSource R.toBase).app (op S')) :=
        inferInstanceAs (Mono (((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op S')).map
          (Limits.equalizer.ι R.toSource R.toBase)))
      exact injective_of_mono _
    have hc_eq : ∀ {S' : Scheme.{u}} (g : S' ⟶ T)
        (α : (a.app ⟨op S'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨g⟩⟩) ≅ _),
        R.toSource.app (op S') (R.pointOf (b := op S') ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, α⟩) = g ∧
        R.toBase.app (op S') (R.pointOf (b := op S') ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, α⟩) = g := by
      intro S' g α
      constructor
      · exact (R.toSource_pointOf _).trans rfl
      · exact (R.toBase_pointOf _).trans rfl
    let toSec : ∀ {S' : Scheme.{u}} (g : S' ⟶ T),
        ((a.app ⟨op S'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨g⟩⟩) ≅ _) → (S' ⟶ I) :=
      fun {S'} g α =>
        e.inv.app (op S') (hmkZ (R.pointOf (b := op S') ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, α⟩)
          ((hc_eq g α).1.trans (hc_eq g α).2.symm))
    have he_hom_inv : ∀ {S' : Scheme.{u}} (z : R.isomSpace.obj (op S')),
        e.hom.app (op S') (e.inv.app (op S') z) = z := by
      intro S' z
      have h := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app e.inv_hom_id (op S')) z
      simpa using h
    have he_inv_hom : ∀ {S' : Scheme.{u}} (σ : S' ⟶ I),
        e.inv.app (op S') (e.hom.app (op S') σ) = σ := by
      intro S' σ
      have h := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app e.hom_inv_id (op S')) σ
      simpa using h
    have htoSec_y : ∀ {S' : Scheme.{u}} (g : S' ⟶ T)
        (α : (a.app ⟨op S'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨g⟩⟩) ≅ _),
        (Limits.equalizer.ι R.toSource R.toBase).app (op S')
          (e.hom.app (op S') (toSec g α)) =
        R.pointOf (b := op S') ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, α⟩ := by
      intro S' g α
      dsimp only [toSec]
      rw [he_hom_inv, hmkZ_ι]
    have htoSec_ext : ∀ {S' : Scheme.{u}} {σ₁ σ₂ : S' ⟶ I},
        (Limits.equalizer.ι R.toSource R.toBase).app (op S') (e.hom.app (op S') σ₁) =
        (Limits.equalizer.ι R.toSource R.toBase).app (op S') (e.hom.app (op S') σ₂) →
        σ₁ = σ₂ := by
      intro S' σ₁ σ₂ h
      have hz := hι_inj h
      rw [← he_inv_hom σ₁, ← he_inv_hom σ₂, hz]
    refine ⟨toSec, ?_, ?_, ?_, ?_⟩
    · intro S' g α
      rw [← hinv_comp, htoBase_eq, htoSec_y, (hc_eq g α).2]
    · intro S' g α β h
      have hy : R.pointOf (b := op S') ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, α⟩ =
          R.pointOf (b := op S') ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, β⟩ :=
        (htoSec_y g α).symm.trans
          ((congrArg (fun σ => (Limits.equalizer.ι R.toSource R.toBase).app (op S')
            (e.hom.app (op S') σ)) h).trans (htoSec_y g β))
      obtain ⟨u⟩ := R.pointOf_eq_iff.mp hy
      have : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨op S'⟩) :=
        inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj T)).obj ⟨op S'⟩))
      have hw := u.hom.w
      dsimp only at hw
      rw [Subsingleton.elim u.hom.fst (𝟙 _), Subsingleton.elim u.hom.snd (𝟙 _)] at hw
      have hmid : (a.app ⟨op S'⟩).toFunctor.map
          (𝟙 (show ((schemeStack T).toSchPseudofunctor.obj ⟨op S'⟩) from ⟨⟨g⟩⟩)) = 𝟙 _ :=
        CategoryTheory.Functor.map_id (a.app ⟨op S'⟩).toFunctor _
      erw [hmid, Category.id_comp, Category.comp_id] at hw
      exact Iso.ext hw.symm
    · intro S' σ
      set y := (Limits.equalizer.ι R.toSource R.toBase).app (op S') (e.hom.app (op S') σ)
      have hcond : R.toSource.app (op S') y = R.toBase.app (op S') y :=
        ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (Limits.equalizer.condition R.toSource R.toBase) (op S'))
          (e.hom.app (op S') σ)
      have hby : R.toBase.app (op S') y = σ ≫ p := by
        rw [← hinv_comp σ, htoBase_eq]
      have hsy : R.toSource.app (op S') y = σ ≫ p := hcond.trans hby
      have hcfst : (R.objOf y).fst = (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨σ ≫ p⟩⟩) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S')).injective
        exact (SpaceRep.toSource_app R (op S') y).symm.trans hsy
      have hcsnd : (R.objOf y).snd = (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨σ ≫ p⟩⟩) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S')).injective
        exact (SpaceRep.toBase_app R (op S') y).symm.trans hby
      rcases heqc : R.objOf y with ⟨cf, cs, ci⟩
      rw [heqc] at hcfst hcsnd
      dsimp only at hcfst hcsnd
      have hpair : ∀ (cf' cs' : (schemeStack T).toSchPseudofunctor.obj ⟨op S'⟩)
          (ci' : (a.app ⟨op S'⟩).toFunctor.obj cf' ≅ (a.app ⟨op S'⟩).toFunctor.obj cs')
          (hf : cf' = (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨σ ≫ p⟩⟩))
          (hs : cs' = (show ULift.{u + 1} (Discrete (S' ⟶ T)) from ⟨⟨σ ≫ p⟩⟩)),
          ∃ α : (a.app ⟨op S'⟩).toFunctor.obj ⟨⟨σ ≫ p⟩⟩ ≅
              (a.app ⟨op S'⟩).toFunctor.obj ⟨⟨σ ≫ p⟩⟩,
            (⟨⟨⟨σ ≫ p⟩⟩, ⟨⟨σ ≫ p⟩⟩, α⟩ :
              Limits.CategoricalPullback (a.app ⟨op S'⟩).toFunctor (a.app ⟨op S'⟩).toFunctor) =
            ⟨cf', cs', ci'⟩ := by
        rintro _ _ ci' rfl rfl; exact ⟨ci', rfl⟩
      obtain ⟨α, hαeq⟩ := hpair cf cs ci hcfst hcsnd
      refine ⟨α, htoSec_ext ?_⟩
      refine (htoSec_y (σ ≫ p) α).trans ?_
      rw [hαeq, ← heqc, R.pointOf_objOf]
    · intro S' S'' f g α
      apply htoSec_ext
      rw [htoSec_y]
      have hnat1 : e.hom.app (op S'') (f ≫ toSec g α) =
          R.isomSpace.map f.op (e.hom.app (op S') (toSec g α)) := by
        have h := ConcreteCategory.congr_hom (CC := fun X => X)
          (e.hom.naturality f.op) (toSec g α)
        simpa using h
      have hnat2 : (Limits.equalizer.ι R.toSource R.toBase).app (op S'')
          (R.isomSpace.map f.op (e.hom.app (op S') (toSec g α))) =
          R.space.map f.op ((Limits.equalizer.ι R.toSource R.toBase).app (op S')
            (e.hom.app (op S') (toSec g α))) :=
        ConcreteCategory.congr_hom (CC := fun X => X)
          ((Limits.equalizer.ι R.toSource R.toBase).naturality f.op) _
      rw [hnat1, hnat2, htoSec_y]
      set y := R.pointOf (b := op S') ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, α⟩
      rw [← R.pointOf_objOf (R.space.map f.op y)]
      obtain ⟨ε⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf y)
      have hν : R.objOf (R.space.map f.op y) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a a f.op).obj (R.objOf y) :=
        eqToIso (R.objOf_eq _) ≪≫ (R.naturality f.op).app ⟨⟨y⟩⟩
      exact R.pointOf_eq_iff.mpr ⟨hν ≪≫
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a a f.op).mapIso ε⟩
  -- Step 4: Automorphisms of an object of `W` over a field cannot become trivial over a
  -- field extension.
  have hfield_inj : ∀ {L M : Type u} [Field L] [Field M]
      (i : Spec (CommRingCat.of M) ⟶ Spec (CommRingCat.of L))
      (y : W.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩)
      (β : y ⟶ y),
      (W.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.map β = 𝟙 _ →
      β = 𝟙 y := by
    intro L M _ _ i y β hβ
    set aY : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of L))) W.W.toStack :=
      (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of L)) W.W.toStack).inverse.obj y
    obtain ⟨R, I, p, e, hbase, hfin, -, -⟩ := hInertia W (Spec (CommRingCat.of L)) aY
    obtain ⟨toSec, -, htoSec_inj, -, htoSec_nat⟩ := hToSec aY R I p e hbase
    haveI : IsFinite p := hfin
    haveI : IsAffine I := isAffine_of_isAffineHom p
    haveI : IsIso β := (W.W.toStack.isGroupoid (Spec (CommRingCat.of L))).all_isIso β
    set Φ : (aY.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete _) from ⟨⟨𝟙 (Spec (CommRingCat.of L))⟩⟩) ≅ y :=
      (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId _)).app y
    let α : (aY.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅ _ :=
      Φ ≪≫ asIso β ≪≫ Φ.symm
    have hα_map : (W.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso α =
        Iso.refl _ := by
      apply Iso.ext
      simp [α, hβ]
    have hpull_eq : i ≫ toSec (𝟙 _) α = i ≫ toSec (𝟙 _) (Iso.refl _) := by
      rw [htoSec_nat i (𝟙 _) α, htoSec_nat i (𝟙 _) (Iso.refl _), hα_map]
      simp
    have hsec_eq' : toSec (𝟙 _) α = toSec (𝟙 _) (Iso.refl _) := by
      apply ext_of_isAffine
      have happ : (i ≫ toSec (𝟙 _) α).appTop = (i ≫ toSec (𝟙 _) (Iso.refl _)).appTop :=
        congrArg Scheme.Hom.appTop hpull_eq
      ext s
      have hs := ConcreteCategory.congr_hom happ s
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at hs
      have hΓL : IsField Γ(Spec (CommRingCat.of L), ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of L)).commRingCatIsoToRingEquiv.toMulEquiv
          |>.isField (Field.toIsField L)
      letI : Field Γ(Spec (CommRingCat.of L), ⊤) := hΓL.toField
      have : Nontrivial Γ(Spec (CommRingCat.of M), ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of M)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
      exact i.appTop.hom.injective hs
    have hα_refl : α = Iso.refl _ := htoSec_inj (𝟙 _) α (Iso.refl _) hsec_eq'
    have hα_hom : Φ.hom ≫ β ≫ Φ.inv = 𝟙 _ := by simpa [α] using congrArg Iso.hom hα_refl
    calc β = Φ.inv ≫ (Φ.hom ≫ β ≫ Φ.inv) ≫ Φ.hom := by simp
      _ = 𝟙 y := by simp [hα_hom]
  -- Step 5: `W ×_V U_V` has a smooth atlas `A`.
  set P : StackInGroupoids.{u} := twoFibreProductStack q.left aV
  set fstHom : StackInGroupoids.Hom P W.W.toStack :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left aV
  set sndHom : StackInGroupoids.Hom P (schemeStack U_V) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left aV
  have hPalg : IsAlgebraicStack P :=
    twoFibreProduct_isAlgebraicStack q.left aV
      (closedSubstack_is_delignemumford S W).isAlgebraicStack
      (closedSubstack_is_delignemumford X V).isAlgebraicStack
      (schemeStack_isDeligneMumford U_V).isAlgebraicStack
  obtain ⟨A⟩ := hPalg.nonempty_smoothAtlas
  set aW : StackInGroupoids.Hom (schemeStack A.U) W.W.toStack := A.map.vcomp fstHom
  set aVq : StackInGroupoids.Hom (schemeStack A.U) V.W.toStack := aW.vcomp q.left
  -- Step 6: Build the inertia schemes `I_W` and `I_V` over `A.U` and the map `ψ : I_W ⟶ I_V`.
  obtain ⟨RW, IW, pW, eW, hbaseW, hfinW, hunrW, -⟩ := hInertia W A.U aW
  obtain ⟨RV, IV, pV, eV, hbaseV, hfinV, hunrV, -⟩ := hInertia V A.U aVq
  obtain ⟨toSecW, hW_comp, hW_inj, hW_surj, hW_nat⟩ := hToSec aW RW IW pW eW hbaseW
  obtain ⟨toSecV, hV_comp, hV_inj, -, hV_nat⟩ := hToSec aVq RV IV pV eV hbaseV
  have hconj_refl : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
      (F : C ⥤ D) {X : C} {Y : D} (e : Y ≅ F.obj X),
      (e ≪≫ F.mapIso (Iso.refl X) ≪≫ e.symm).hom = 𝟙 Y := by
    intro C D _ _ F X Y e; simp
  have hW_refl : ∀ {S' : Scheme.{u}} (g : S' ⟶ A.U),
      toSecW g (Iso.refl _) = g ≫ toSecW (𝟙 A.U) (Iso.refl _) := by
    intro S' g
    have h := hW_nat g (𝟙 A.U) (Iso.refl _)
    have hcongr : ∀ {g₁ g₂ : S' ⟶ A.U} (hg : g₁ = g₂)
        (α : (aW.app ⟨op S'⟩).toFunctor.obj ⟨⟨g₁⟩⟩ ≅ _),
        α.hom = 𝟙 _ → toSecW g₂ (Iso.refl _) = toSecW g₁ α := by
      rintro g₁ _ rfl α hα
      exact congrArg (toSecW g₁) (show Iso.refl _ = α from Iso.ext hα.symm)
    refine (hcongr (Category.comp_id g) _ ?_).trans h.symm
    exact hconj_refl (W.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor
      ((Cat.Hom.toNatIso (aW.naturality g.op.toLoc)).app ⟨⟨𝟙 A.U⟩⟩)
  have hV_refl : ∀ {S' : Scheme.{u}} (g : S' ⟶ A.U),
      toSecV g (Iso.refl _) = g ≫ toSecV (𝟙 A.U) (Iso.refl _) := by
    intro S' g
    have h := hV_nat g (𝟙 A.U) (Iso.refl _)
    have hcongr : ∀ {g₁ g₂ : S' ⟶ A.U} (hg : g₁ = g₂)
        (α : (aVq.app ⟨op S'⟩).toFunctor.obj ⟨⟨g₁⟩⟩ ≅ _),
        α.hom = 𝟙 _ → toSecV g₂ (Iso.refl _) = toSecV g₁ α := by
      rintro g₁ _ rfl α hα
      exact congrArg (toSecV g₁) (show Iso.refl _ = α from Iso.ext hα.symm)
    refine (hcongr (Category.comp_id g) _ ?_).trans h.symm
    exact hconj_refl (V.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor
      ((Cat.Hom.toNatIso (aVq.naturality g.op.toLoc)).app ⟨⟨𝟙 A.U⟩⟩)
  set idW : A.U ⟶ IW := toSecW (𝟙 A.U) (Iso.refl _)
  set idV : A.U ⟶ IV := toSecV (𝟙 A.U) (Iso.refl _)
  have hidW_sec : idW ≫ pW = 𝟙 A.U := hW_comp (𝟙 A.U) (Iso.refl _)
  have hidV_sec : idV ≫ pV = 𝟙 A.U := hV_comp (𝟙 A.U) (Iso.refl _)
  have : IsProper pW := (IsFinite.iff_isProper_and_isAffineHom.mp hfinW).1
  have : IsProper pV := (IsFinite.iff_isProper_and_isAffineHom.mp hfinV).1
  have hidW_open : IsOpenImmersion idW := hsec_open pW idW hidW_sec hunrW inferInstance
  have hidV_open : IsOpenImmersion idV := hsec_open pV idV hidV_sec hunrV inferInstance
  have hidV_closed : AlgebraicGeometry.IsClosedImmersion idV :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id idV hidV_sec
  obtain ⟨α_univ, hα_univ⟩ := hW_surj (𝟙 IW)
  have h1pW : 𝟙 IW ≫ pW = pW := Category.id_comp pW
  set αU : (aW.app ⟨op IW⟩).toFunctor.obj ⟨⟨pW⟩⟩ ≅
      (aW.app ⟨op IW⟩).toFunctor.obj ⟨⟨pW⟩⟩ :=
    eqToIso (by rw [h1pW]) ≪≫ α_univ ≪≫ eqToIso (by rw [h1pW])
  have hαU : toSecW pW αU = 𝟙 IW := by
    have hcongr : ∀ {g₁ g₂ : IW ⟶ A.U} (hg : g₁ = g₂)
        (β₁ : (aW.app ⟨op IW⟩).toFunctor.obj ⟨⟨g₁⟩⟩ ≅ _)
        (β₂ : (aW.app ⟨op IW⟩).toFunctor.obj ⟨⟨g₂⟩⟩ ≅ _),
        β₂.hom = eqToHom (by rw [hg]) ≫ β₁.hom ≫ eqToHom (by rw [hg]) →
        toSecW g₂ β₂ = toSecW g₁ β₁ := by
      rintro g₁ _ rfl β₁ β₂ h; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
      rw [Iso.ext h]
    exact (hcongr h1pW α_univ αU (by simp [αU, Category.assoc])).trans hα_univ
  set ψ : IW ⟶ IV := toSecV pW ((q.left.app ⟨op IW⟩).toFunctor.mapIso αU)
  have hvcomp_conj : ∀ {C₁ C₂ C₃ : SchPseudofunctor}
      (F : Pseudofunctor.StrongTrans C₁ C₂) (G : Pseudofunctor.StrongTrans C₂ C₃)
      {X₁ Y₁ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : X₁ ⟶ Y₁) (x : C₁.obj X₁)
      (u : (F.app X₁).toFunctor.obj x ≅ (F.app X₁).toFunctor.obj x),
      (Cat.Hom.toNatIso ((F.vcomp G).naturality f)).app x ≪≫
        (C₃.map f).toFunctor.mapIso ((G.app X₁).toFunctor.mapIso u) ≪≫
        ((Cat.Hom.toNatIso ((F.vcomp G).naturality f)).app x).symm =
      (G.app Y₁).toFunctor.mapIso
        ((Cat.Hom.toNatIso (F.naturality f)).app x ≪≫
          (C₂.map f).toFunctor.mapIso u ≪≫
          ((Cat.Hom.toNatIso (F.naturality f)).app x).symm) := by
    intro C₁ C₂ C₃ F G X₁ Y₁ f x u
    apply Iso.ext
    have hgnat := (G.naturality f).hom.toNatTrans.naturality u.hom
    have hginv : (G.naturality f).hom.toNatTrans.app ((F.app X₁).toFunctor.obj x) ≫
        (G.naturality f).inv.toNatTrans.app ((F.app X₁).toFunctor.obj x) = 𝟙 _ :=
      ((Cat.Hom.toNatIso (G.naturality f)).app ((F.app X₁).toFunctor.obj x)).hom_inv_id
    have hgnat' : (G.naturality f).hom.toNatTrans.app ((F.app X₁).toFunctor.obj x) ≫
        (C₃.map f).toFunctor.map ((G.app X₁).toFunctor.map u.hom) ≫
        (G.naturality f).inv.toNatTrans.app ((F.app X₁).toFunctor.obj x) =
        (G.app Y₁).toFunctor.map ((C₂.map f).toFunctor.map u.hom) := by
      rw [← Category.assoc]
      erw [← hgnat]
      rw [Category.assoc, hginv, Category.comp_id]
      rfl
    have hvhom : ((Cat.Hom.toNatIso ((F.vcomp G).naturality f)).app x).hom =
        (G.app Y₁).toFunctor.map ((Cat.Hom.toNatIso (F.naturality f)).app x).hom ≫
        (G.naturality f).hom.toNatTrans.app ((F.app X₁).toFunctor.obj x) := by
      have hnat : ((Oplax.StrongTrans.vcomp F.toOplax G.toOplax).naturality f).hom =
          (F.toOplax.naturality f).hom ▷ G.toOplax.app Y₁ ≫
            F.toOplax.app X₁ ◁ (G.toOplax.naturality f).hom := by
        rw [Oplax.StrongTrans.vcomp_naturality_hom]
        simp
        erw [Category.id_comp, Category.comp_id]
        rfl
      exact (congrArg (fun t => t.toNatTrans.app x) hnat)
    have hvinv : ((Cat.Hom.toNatIso ((F.vcomp G).naturality f)).app x).inv =
        (G.naturality f).inv.toNatTrans.app ((F.app X₁).toFunctor.obj x) ≫
        (G.app Y₁).toFunctor.map ((Cat.Hom.toNatIso (F.naturality f)).app x).inv := by
      have hnat : ((Oplax.StrongTrans.vcomp F.toOplax G.toOplax).naturality f).inv =
          F.toOplax.app X₁ ◁ (G.toOplax.naturality f).inv ≫
            (F.toOplax.naturality f).inv ▷ G.toOplax.app Y₁ := by
        rw [Oplax.StrongTrans.vcomp_naturality_inv]
        simp
        erw [Category.id_comp, Category.comp_id]
        rfl
      exact (congrArg (fun t => t.toNatTrans.app x) hnat)
    change ((Cat.Hom.toNatIso ((F.vcomp G).naturality f)).app x).hom ≫
        (C₃.map f).toFunctor.map ((G.app X₁).toFunctor.map u.hom) ≫
        ((Cat.Hom.toNatIso ((F.vcomp G).naturality f)).app x).inv =
      (G.app Y₁).toFunctor.map (((Cat.Hom.toNatIso (F.naturality f)).app x).hom ≫
        (C₂.map f).toFunctor.map u.hom ≫
        ((Cat.Hom.toNatIso (F.naturality f)).app x).inv)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hvhom, hvinv]
    erw [Category.assoc, reassoc_of% hgnat']
    rfl
  have hψ_compat : ∀ {S' : Scheme.{u}} (g : S' ⟶ A.U)
      (α : (aW.app ⟨op S'⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S' ⟶ A.U)) from ⟨⟨g⟩⟩) ≅ _),
      toSecW g α ≫ ψ = toSecV g ((q.left.app ⟨op S'⟩).toFunctor.mapIso α) := by
    intro S' g α
    set σ := toSecW g α
    have hσp : σ ≫ pW = g := hW_comp g α
    have hα_eq : σ ≫ toSecW pW αU = toSecW (σ ≫ pW) _ := hW_nat σ pW αU
    rw [hαU, Category.comp_id] at hα_eq
    have hψ_eq := hV_nat σ pW ((q.left.app ⟨op IW⟩).toFunctor.mapIso αU)
    have hcongrW : ∀ {g₁ g₂ : S' ⟶ A.U} (hg : g₁ = g₂)
        (β₁ : (aW.app ⟨op S'⟩).toFunctor.obj ⟨⟨g₁⟩⟩ ≅ _)
        (β₂ : (aW.app ⟨op S'⟩).toFunctor.obj ⟨⟨g₂⟩⟩ ≅ _),
        toSecW g₁ β₁ = toSecW g₂ β₂ →
        toSecV g₁ ((q.left.app ⟨op S'⟩).toFunctor.mapIso β₁) =
          toSecV g₂ ((q.left.app ⟨op S'⟩).toFunctor.mapIso β₂) := by
      rintro g₁ _ rfl β₁ β₂ heq
      rw [hW_inj g₁ β₁ β₂ heq]
    calc σ ≫ ψ = toSecV (σ ≫ pW) _ := hψ_eq
      _ = toSecV (σ ≫ pW) ((q.left.app ⟨op S'⟩).toFunctor.mapIso _) :=
          congrArg (toSecV (σ ≫ pW))
            (hvcomp_conj aW q.left σ.op.toLoc ⟨⟨pW⟩⟩ αU)
      _ = toSecV g ((q.left.app ⟨op S'⟩).toFunctor.mapIso α) :=
          hcongrW hσp _ α hα_eq.symm
  -- Step 7: The nontrivial-inertia locus `Z_A` in `A.U` is closed.
  set NW : Set IW := (ψ ⁻¹' Set.range idV) \ Set.range idW
  have hNW : IsClosed NW :=
    (hidV_closed.isClosedEmbedding.isClosed_range.preimage ψ.continuous).inter
      hidW_open.base_open.isOpen_range.isClosed_compl
  set ZA : Set A.U := pW '' NW
  have hZA : IsClosed ZA := pW.isClosedMap NW hNW
  -- Step 8: Define the nontrivial-inertia locus `Z_P` in `|P|` and prove it is closed.
  set ZP : Set (dmFiniteTypeProperStacks.points P) :=
    {z | ∃ (L : Type u) (_ : Field L)
      (x : P.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩) (α : x ⟶ x),
      StackPoints.mk ⟨Spec (CommRingCat.of L),
        IsSpecOfField.ofSpec _ (Field.toIsField L), x⟩ = z ∧ α ≠ 𝟙 x}
  have hmk_of_app : ∀ {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) Y)
      (L : Type u) [Field L] (g : Spec (CommRingCat.of L) ⟶ T),
      StackPoints.mk ⟨Spec (CommRingCat.of L),
        IsSpecOfField.ofSpec _ (Field.toIsField L),
        (t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of L) ⟶ T)) from ⟨⟨g⟩⟩)⟩ =
      StackPoints.ofScheme t (g (IsLocalRing.closedPoint L)) := by
    intro Y T t L _ g
    rw [StackPoints.ofScheme_eq_ofObj]
    set s := g (IsLocalRing.closedPoint L)
    set φ : Spec (CommRingCat.of L) ⟶ Spec (T.residueField s) :=
      Spec.map (T.descResidueField (Scheme.stalkClosedPointTo g))
    have hφ : φ ≫ T.fromSpecResidueField s = g :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L T g
    have e1 : (Y.toSchPseudofunctor.map (𝟙 (Spec (CommRingCat.of L))).op.toLoc).toFunctor.obj
        ((t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨g⟩⟩) ≅
        (t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨g⟩⟩ :=
      (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId _)).app _
    have e2 : (t.app ⟨op (Spec (CommRingCat.of L))⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅
        (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) :=
      eqToIso (by congr 1) ≪≫
        (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app ⟨⟨𝟙 T⟩⟩
    have e3 : (Y.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) ≅
        (Y.toSchPseudofunctor.map φ.op.toLoc).toFunctor.obj
          ((Y.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :=
      eqToIso (by rw [← hφ, op_comp]; rfl) ≪≫
        (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapComp
          (T.fromSpecResidueField s).op.toLoc φ.op.toLoc)).app _
    exact StackPoints.mk_eq_of_pullback_iso
      (IsSpecOfField.ofSpec _ (Field.toIsField L))
      (IsSpecOfField.ofSpec _ (Field.toIsField _))
      (IsSpecOfField.ofSpec _ (Field.toIsField L))
      (𝟙 _) φ (e1 ≪≫ e2 ≪≫ e3)
  let gA : A.U → dmFiniteTypeProperStacks.points P :=
    dmFiniteTypeProperStacks.pointOfScheme P A.U A.map
  obtain ⟨-, hgAOpen, hgASurj⟩ := points_atlas_and_space_agreement.2 A
  have hpre_eq : gA ⁻¹' ZP = ZA := by
    ext a
    simp only [Set.mem_preimage, Set.mem_setOf_eq, gA, dmFiniteTypeProperStacks_pointOfScheme, ZP]
    constructor
    · rintro ⟨L, hL, x, α, hmk, hαne⟩
      rw [StackPoints.ofScheme_eq_ofObj] at hmk
      have heqv := StackPoints.mk_eq_mk.mp hmk
      have hexact : ∀ {p₁ p₂ : StackFieldPoint P.toSchPseudofunctor},
          Relation.EqvGen StackPoints.Rel p₁ p₂ →
          ∃ (M' : Scheme.{u}) (_ : IsSpecOfField M') (i : M' ⟶ p₁.S) (j : M' ⟶ p₂.S),
            Nonempty ((P.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj p₁.x ≅
              (P.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj p₂.x) := by
        intro p₁ p₂ hab
        induction hab with
        | rel _ _ hrel => exact StackPoints.rel_iff.mp hrel
        | refl p => exact ⟨p.S, p.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
        | symm _ _ _ ih =>
          obtain ⟨M', hM', i, j, ⟨e⟩⟩ := ih
          exact ⟨M', hM', j, i, ⟨e.symm⟩⟩
        | trans _ _ _ _ _ ih₁ ih₂ => exact StackPoints.rel_trans ih₁ ih₂
      obtain ⟨M', hM', i', j', ⟨e'⟩⟩ := hexact heqv
      obtain ⟨RM, hRM, ⟨eM⟩⟩ := (IsSpecOfField.iff M').mp hM'
      letI : Field RM := hRM.toField
      set i : Spec (CommRingCat.of RM) ⟶ Spec (CommRingCat.of L) := eM.inv ≫ i'
      set j : Spec (CommRingCat.of RM) ⟶ Spec (A.U.residueField a) := eM.inv ≫ j'
      set g : Spec (CommRingCat.of RM) ⟶ A.U := j ≫ A.U.fromSpecResidueField a
      have hg_pt : g (IsLocalRing.closedPoint RM) = a :=
        Scheme.fromSpecResidueField_apply a (j (IsLocalRing.closedPoint RM))
      have hα_fst_ne : α.fst ≠ 𝟙 x.fst := by
        intro hf
        apply hαne
        apply Limits.CategoricalPullback.hom_ext hf
        haveI : IsDiscrete ((schemeStack U_V).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of L))⟩) :=
          inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U_V)).obj _))
        exact Subsingleton.elim _ _
      set xM := (P.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x
      set αM : xM ⟶ xM := (P.toSchPseudofunctor.map i.op.toLoc).toFunctor.map α
      have hαM_ne : αM ≠ 𝟙 xM := by
        intro h1
        apply hα_fst_ne
        exact hfield_inj i x.fst α.fst (congrArg Limits.CategoricalPullback.Hom.fst h1)
      have e_iso : xM ≅ (A.map.app ⟨op (Spec (CommRingCat.of RM))⟩).toFunctor.obj ⟨⟨g⟩⟩ :=
        (Cat.Hom.toNatIso (P.toSchPseudofunctor.mapComp i'.op.toLoc eM.inv.op.toLoc)).app x ≪≫
          (P.toSchPseudofunctor.map eM.inv.op.toLoc).toFunctor.mapIso e' ≪≫
          ((Cat.Hom.toNatIso (P.toSchPseudofunctor.mapComp j'.op.toLoc eM.inv.op.toLoc)).app _).symm ≪≫
          ((Cat.Hom.toNatIso (P.toSchPseudofunctor.mapComp
            (A.U.fromSpecResidueField a).op.toLoc j.op.toLoc)).app _).symm ≪≫
          eqToIso rfl ≪≫
          ((Cat.Hom.toNatIso (A.map.naturality g.op.toLoc)).app ⟨⟨𝟙 A.U⟩⟩).symm ≪≫
          eqToIso (congrArg (A.map.app ⟨op (Spec (CommRingCat.of RM))⟩).toFunctor.obj
            (congrArg (fun h => (show ULift.{u + 1} (Discrete _) from ⟨⟨h⟩⟩)) (Category.comp_id g)))
      set yM := (A.map.app ⟨op (Spec (CommRingCat.of RM))⟩).toFunctor.obj ⟨⟨g⟩⟩
      set β : yM ⟶ yM := e_iso.inv ≫ αM ≫ e_iso.hom
      have hβ_ne : β ≠ 𝟙 yM := by
        intro h1
        apply hαM_ne
        calc αM = e_iso.hom ≫ β ≫ e_iso.inv := by simp [β]
          _ = 𝟙 xM := by simp [h1]
      have hβ_fst_ne : β.fst ≠ 𝟙 yM.fst := by
        intro hf
        apply hβ_ne
        apply Limits.CategoricalPullback.hom_ext hf
        haveI : IsDiscrete ((schemeStack U_V).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of RM))⟩) :=
          inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U_V)).obj _))
        exact Subsingleton.elim _ _
      have hβiso : IsIso β.fst := (W.W.toStack.isGroupoid _).all_isIso β.fst
      let β_iso : yM.fst ≅ yM.fst := @asIso _ _ _ _ β.fst hβiso
      set σ : Spec (CommRingCat.of RM) ⟶ IW := toSecW g β_iso
      have hσp : σ ≫ pW = g := hW_comp g β_iso
      refine ⟨σ (IsLocalRing.closedPoint RM), ⟨?_, ?_⟩, ?_⟩
      · have hβ_snd : β.snd = 𝟙 yM.snd := by
          have : IsDiscrete ((schemeStack U_V).toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of RM))⟩) :=
            inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U_V)).obj _))
          exact Subsingleton.elim _ _
        have hqβ : (q.left.app ⟨op (Spec (CommRingCat.of RM))⟩).toFunctor.mapIso β_iso =
            Iso.refl _ := by
          apply Iso.ext
          have hw := β.w
          rw [hβ_snd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
          exact (cancel_mono yM.iso.hom).mp (hw.trans (Category.id_comp _).symm)
        have hσψ : σ ≫ ψ = g ≫ idV :=
          (hψ_compat g β_iso).trans ((congrArg (toSecV g) hqβ).trans (hV_refl g))
        refine ⟨g (IsLocalRing.closedPoint RM), ?_⟩
        exact congrArg (fun f => f (IsLocalRing.closedPoint RM)) hσψ.symm
      · intro hmem
        have hrange : Set.range σ ⊆ Set.range idW := by
          rintro _ ⟨t, rfl⟩
          rw [Subsingleton.elim t (IsLocalRing.closedPoint RM)]
          exact hmem
        have hσ_id : σ = g ≫ idW := by
          rw [hsec_eq pW idW hidW_sec hidW_open σ hrange, ← Category.assoc, hσp]
        rw [← hW_refl g] at hσ_id
        exact hβ_fst_ne (congrArg Iso.hom (hW_inj g _ _ hσ_id))
      · rw [← hg_pt]
        exact congrArg (fun f => f (IsLocalRing.closedPoint RM)) hσp
    · rintro ⟨w, ⟨hwV, hwW⟩, hpa⟩
      set k := ↥(IW.residueField w)
      set gw : Spec (CommRingCat.of k) ⟶ IW := IW.fromSpecResidueField w
      set g : Spec (CommRingCat.of k) ⟶ A.U := gw ≫ pW
      obtain ⟨α, hα⟩ := hW_surj gw
      set x := (A.map.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj ⟨⟨g⟩⟩
      have hα_ne : α.hom ≠ 𝟙 x.fst := by
        intro h1
        apply hwW
        have hαr : α = Iso.refl _ := Iso.ext h1
        rw [hαr, hW_refl g] at hα
        refine ⟨g (IsLocalRing.closedPoint k), ?_⟩
        calc idW (g (IsLocalRing.closedPoint k))
            = (g ≫ idW) (IsLocalRing.closedPoint k) := rfl
          _ = gw (IsLocalRing.closedPoint k) := by rw [hα]
          _ = w := Scheme.fromSpecResidueField_apply w _
      have hqα : (q.left.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.map α.hom = 𝟙 _ := by
        have hrange : Set.range (gw ≫ ψ) ⊆ Set.range idV := by
          rintro _ ⟨t, rfl⟩
          show ψ (gw t) ∈ Set.range idV
          rw [Scheme.fromSpecResidueField_apply w t]
          exact hwV
        have hψ_id : gw ≫ ψ = (gw ≫ ψ) ≫ pV ≫ idV :=
          hsec_eq pV idV hidV_sec hidV_open (gw ≫ ψ) hrange
        rw [← hα, hψ_compat g α] at hψ_id
        have hψ_p : toSecV g ((q.left.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.mapIso α) ≫
            pV = g := hV_comp g _
        rw [← Category.assoc, hψ_p, ← hV_refl g] at hψ_id
        exact congrArg Iso.hom (hV_inj g _ _ hψ_id)
      let αP : x ⟶ x := Limits.CategoricalPullback.Hom.mk α.hom (𝟙 x.snd) (by
        erw [hqα, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
      refine ⟨k, inferInstance, x, αP, ?_, ?_⟩
      · have hpt : g (IsLocalRing.closedPoint k) = a :=
          (congrArg pW (Scheme.fromSpecResidueField_apply w (IsLocalRing.closedPoint k))).trans hpa
        rw [← hpt]
        exact hmk_of_app A.map k g
      · intro h1
        exact hα_ne (congrArg Limits.CategoricalPullback.Hom.fst h1)
  have hZP : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology P) ZP := by
    letI := dmFiniteTypeProperStacks.pointsTopology P
    rw [← isOpen_compl_iff]
    have hcompl : ZPᶜ = gA '' (gA ⁻¹' ZP)ᶜ := by
      ext z
      constructor
      · intro hz
        obtain ⟨a, rfl⟩ := hgASurj z
        exact ⟨a, hz, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
    rw [hcompl, hpre_eq]
    exact hgAOpen _ hZA.isOpen_compl
  -- Step 9: Push `Z_P` forward along the proper projection `sndHom` to get a closed `Z_U ⊆ U_V`.
  have hsndClosed : @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology P)
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack U_V)) (stackPointsMap sndHom) :=
    ((IsProperMorphismDMStacks.iff_stackPointsMap
      (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q).mp hq).2.2.2 U_V aV
  let iU : U_V → dmFiniteTypeProperStacks.points (schemeStack U_V) :=
    StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor)
  have hiUhomeo : @IsHomeomorph _ _ inferInstance
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack U_V)) iU :=
    isHomeomorph_stackPointsOfScheme_id U_V
  set ZU : Set U_V := iU ⁻¹' (stackPointsMap sndHom '' ZP)
  have hZU : IsClosed ZU := by
    letI := dmFiniteTypeProperStacks.pointsTopology (schemeStack U_V)
    exact (hsndClosed ZP hZP).preimage hiUhomeo.continuous
  set Ω : U_V.Opens := ⟨ZUᶜ, hZU.isOpen_compl⟩
  refine ⟨Ω, ?_, ?_⟩
  · -- The generic point lies in `Ω = ZUᶜ`.
    rintro ⟨z, ⟨L, hL, x, α, rfl, hαne⟩, hzeq⟩
    have hx_snd : x.snd = ULift.up (Discrete.mk
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_V)
          (op (Spec (CommRingCat.of L))) x.snd)) := rfl
    set f : Spec (CommRingCat.of L) ⟶ U_V :=
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_V)
        (op (Spec (CommRingCat.of L))) x.snd
    have hf_eq : iU (f (IsLocalRing.closedPoint L)) = iU (genericPoint U_V) := by
      rw [← hzeq]
      erw [stackPointsMap_mk]
      exact (hmk_of_app (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor) L f).symm
    have hf_pt : f (IsLocalRing.closedPoint L) = genericPoint U_V := by
      letI := dmFiniteTypeProperStacks.pointsTopology (schemeStack U_V)
      exact hiUhomeo.injective hf_eq
    set φ : U_V.residueField (genericPoint U_V) ⟶ CommRingCat.of L :=
      (U_V.residueFieldCongr hf_pt.symm).hom ≫
        U_V.descResidueField (Scheme.stalkClosedPointTo f)
    have hf_fac : Spec.map (CommRingCat.ofHom φ.hom) ≫
        U_V.fromSpecResidueField (genericPoint U_V) = f := by
      show Spec.map ((U_V.residueFieldCongr hf_pt.symm).hom ≫
          U_V.descResidueField (Scheme.stalkClosedPointTo f)) ≫
        U_V.fromSpecResidueField (genericPoint U_V) = f
      rw [Spec.map_comp, Category.assoc,
        Scheme.residueFieldCongr_fromSpecResidueField,
        Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
    exact hαne (hgen L φ.hom x (by rw [hf_fac]; exact hx_snd) α)
  · -- Over `Ω = ZUᶜ`, every object over any scheme `B` has only the identity automorphism.
    intro B x α
    haveI : IsDiscrete ((schemeStack Ω.toScheme).toSchPseudofunctor.obj ⟨op B⟩) :=
      inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
        (yoneda.obj Ω.toScheme)).obj ⟨op B⟩))
    have hα_snd : α.snd = 𝟙 x.snd := Subsingleton.elim _ _
    apply Limits.CategoricalPullback.hom_ext _ hα_snd
    set aB : StackInGroupoids.Hom (schemeStack B) W.W.toStack :=
      (StackInGroupoids.yonedaEquiv B W.W.toStack).inverse.obj x.fst
    obtain ⟨RB, IB, pB, eB, hbaseB, hfinB, hunrB, -⟩ := hInertia W B aB
    obtain ⟨toSecB, hB_comp, hB_inj, -, hB_nat⟩ := hToSec aB RB IB pB eB hbaseB
    haveI : IsProper pB := (IsFinite.iff_isProper_and_isAffineHom.mp hfinB).1
    set idB : B ⟶ IB := toSecB (𝟙 B) (Iso.refl _)
    have hidB_sec : idB ≫ pB = 𝟙 B := hB_comp (𝟙 B) (Iso.refl _)
    haveI hidB_open : IsOpenImmersion idB := hsec_open pB idB hidB_sec hunrB inferInstance
    have hαiso : IsIso α.fst := (W.W.toStack.isGroupoid B).all_isIso α.fst
    set Φ : (aB.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅ x.fst :=
      (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId _)).app x.fst
    let αB : (aB.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩ ≅ _ := Φ ≪≫ @asIso _ _ _ _ α.fst hαiso ≪≫ Φ.symm
    set σ : B ⟶ IB := toSecB (𝟙 B) αB
    have hrange : Set.range σ ⊆ Set.range idB := by
      rintro _ ⟨b, rfl⟩
      set kb := ↥(B.residueField b)
      set gb : Spec (CommRingCat.of kb) ⟶ B := B.fromSpecResidueField b
      set xb := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q.left
        ((HodgeAtoms.schemeStackMap Ω.ι).vcomp aV) gb.op).obj x
      set αb : xb ⟶ xb := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q.left
        ((HodgeAtoms.schemeStackMap Ω.ι).vcomp aV) gb.op).map α
      set hb : Spec (CommRingCat.of kb) ⟶ Ω.toScheme :=
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Ω.toScheme)
          (op (Spec (CommRingCat.of kb))) xb.snd
      set xb' : P.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of kb))⟩ :=
        ⟨xb.fst, ⟨⟨hb ≫ Ω.ι⟩⟩, xb.iso⟩
      let αb' : xb' ⟶ xb' := Limits.CategoricalPullback.Hom.mk αb.fst (𝟙 _) (by
        have hw := αb.w
        haveI : IsDiscrete ((schemeStack Ω.toScheme).toSchPseudofunctor.obj
            ⟨op (Spec (CommRingCat.of kb))⟩) :=
          inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1}
            (yoneda.obj Ω.toScheme)).obj _))
        rw [Subsingleton.elim αb.snd (𝟙 _)] at hw
        erw [CategoryTheory.Functor.map_id, Category.comp_id] at hw ⊢
        exact hw)
      have hαb'_eq : αb' = 𝟙 xb' := by
        by_contra hne
        have hmem : Ω.ι (hb (IsLocalRing.closedPoint kb)) ∈ ZU := by
          refine ⟨StackPoints.mk ⟨Spec (CommRingCat.of kb),
            IsSpecOfField.ofSpec _ (Field.toIsField kb), xb'⟩,
            ⟨kb, inferInstance, xb', αb', rfl, hne⟩, ?_⟩
          erw [stackPointsMap_mk]
          exact hmk_of_app (Pseudofunctor.StrongTrans.id (schemeStack U_V).toSchPseudofunctor)
            kb (hb ≫ Ω.ι)
        exact (hb (IsLocalRing.closedPoint kb)).2 hmem
      have hα_gb : (W.W.toStack.toSchPseudofunctor.map gb.op.toLoc).toFunctor.map α.fst = 𝟙 _ :=
        congrArg Limits.CategoricalPullback.Hom.fst hαb'_eq
      have hαB_gb : (W.W.toStack.toSchPseudofunctor.map gb.op.toLoc).toFunctor.mapIso αB =
          Iso.refl _ := by
        apply Iso.ext
        dsimp only [αB, Iso.trans_hom, Iso.symm_hom, asIso_hom, Iso.refl_hom,
          CategoryTheory.Functor.mapIso_hom]
        erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hα_gb,
          Category.id_comp, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id]
      have hgb_eq : gb ≫ σ = gb ≫ idB := by
        rw [hB_nat gb (𝟙 B) αB, hB_nat gb (𝟙 B) (Iso.refl _), hαB_gb]
        simp
      refine ⟨b, ?_⟩
      calc idB b = (gb ≫ idB) (IsLocalRing.closedPoint kb) :=
            congrArg idB (Scheme.fromSpecResidueField_apply b _).symm
        _ = (gb ≫ σ) (IsLocalRing.closedPoint kb) := by rw [hgb_eq]
        _ = σ b :=
            congrArg σ (Scheme.fromSpecResidueField_apply b _)
    have hσ_eq : σ = idB := by
      rw [hsec_eq pB idB hidB_sec hidB_open σ hrange, ← Category.assoc,
        hB_comp (𝟙 B) αB, Category.id_comp]
    have hαB_refl : αB = Iso.refl _ := hB_inj (𝟙 B) αB (Iso.refl _) hσ_eq
    have hαB_hom : Φ.hom ≫ α.fst ≫ Φ.inv = 𝟙 _ := congrArg Iso.hom hαB_refl
    have h1 : α.fst = Φ.inv ≫ (Φ.hom ≫ α.fst ≫ Φ.inv) ≫ Φ.hom := by
      erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    erw [h1, hαB_hom, Category.id_comp, Iso.inv_hom_id]
    rfl

end HodgeAtoms.Stack

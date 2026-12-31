module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.PureDimension
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.def.stack_layer.space_representation
import HodgeAtoms.Nodes.def.stack_layer.representation_projection
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Diagonal
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas.atlas_map.pullback_iso_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas.atlas_map.pullback_iso_surjective

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The atlas map: the full generic fibre scheme maps to the representing algebraic
space `R`, and this map is an étale atlas: it is obtained from the restricted étale atlas
`X₁ →` normalization source by pullback along `R`, so every base change is the base change
of that restricted atlas along the corresponding test map (which lands over `B`), hence
étale and surjective. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.generic_fibre_atlas.atlas_map"]
theorem normalizationGenericFibre_atlas_genericFibre_atlas_map {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (U : Scheme.{u}) (hUred : AlgebraicGeometry.IsReduced U)
    (pU : U ⟶ Spec (CommRingCat.of K)) (hpU : LocallyOfFiniteType pU)
    (a : StackInGroupoids.Hom (schemeStack U) νM₁.sourceWhole.W.toStack)
    (φ : yoneda.obj U ⟶ M₂.left.obj)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hUdim : topologicalKrullDim U = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (hφ : φ = HodgeAtoms.Stack.homOfStrongTrans
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁)
              MW₁.W).left).vcomp
          gStack.left))
    (hφ_dense : DenseRange (Points.map φ))
    (X₁ : Scheme.{u}) (hX₁red : AlgebraicGeometry.IsReduced X₁)
    (i₁ : X₁ ⟶ U) (hi₁ : IsOpenImmersion i₁)
    (f₁ : X₁ ⟶ B) (hf₁ : IsDominant f₁)
    (pX₁ : X₁ ⟶ Spec (CommRingCat.of K)) (pB : B ⟶ Spec (CommRingCat.of K))
    (hpX₁ : LocallyOfFiniteType pX₁) (hpB : LocallyOfFiniteType pB)
    (hfp : f₁ ≫ pB = pX₁)
    (hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB)
    (hX₁dim : topologicalKrullDim X₁ = ((k.toNat + 1 : ℕ) : WithBot ℕ∞))
    (ha₁E : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t)) :
    ∃ p : yoneda.obj (f₁.fiber (genericPoint B)) ⟶ R.space, Spaces.EtaleAtlas p := by
  classical
  -- The lift `Ψ` of the generic fibre scheme to the 2-fibre product, with its two
  -- projection identifications, from the lift child.
  obtain ⟨Ψ, ⟨eFst⟩, ⟨eSnd⟩⟩ :=
    normalizationGenericFibre_atlas_genericFibre_lift M₁ M₂ MW₁ νM₁ gStack B jB hB_ne
      U a φ hφ X₁ i₁ f₁ hsq
  -- The atlas map: the lift to the 2-fibre product, transported along the
  -- bicategorical equivalence of `R`.
  set p : yoneda.obj (f₁.fiber (genericPoint B)) ⟶ R.space :=
    homOfStrongTrans (Ψ.vcomp
      (R.bicategoricalEquivalence.inv :
        TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp
            (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
              νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
            gStack.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) ⟶
        Pseudofunctor.ofPresheaf.{u + 1} R.space)) with hpdef
  refine ⟨p, ?_⟩
  have hjB_mono : Mono jB :=
    MorphismProperty.presheaf_mono_of_le
      (fun _ _ f (_ : IsOpenImmersion f) => (inferInstance : Mono f)) hjB_open
  have hrp : yoneda.relativelyRepresentable p :=
    (Stacks.CategoryTheory.Functor.relativelyRepresentable.diagonal_representable_iff
      yoneda R.space).mp
      (TauCeti.AlgebraicGeometry.Spaces.representableDiagonal_iff_diag.mp
        R.isAlgebraicSpace.representableDiagonal) p
  -- For a test map `τ`, the first projection of the corresponding map to the
  -- 2-fibre product factors through the whole normalization source (whose
  -- defining property is `⊤`).  The representing algebraic space of the
  -- restricted atlas (resp. of `a`) pulled back along that factorisation is
  -- isomorphic, over the test scheme, to the base-change scheme of `p` along
  -- `τ` (the two iso children), so an étale presentation of the former gives
  -- an étale surjective scheme over the base-change scheme whose composite to
  -- the test scheme is étale, and a presentation for surjectivity gives a
  -- surjective composite.
  have hmain : ∀ {T : Scheme.{u}} (τ : yoneda.obj T ⟶ R.space),
      (∃ (Wc : Scheme.{u}) (e : Wc ⟶ hrp.pullback τ),
        Etale e ∧ Surjective e ∧ Etale (e ≫ hrp.snd τ)) ∧
      (∃ (Wa : Scheme.{u}) (e : Wa ⟶ hrp.pullback τ),
        Surjective (e ≫ hrp.snd τ)) := by
    intro T τ
    set τStr := (HodgeAtoms.Stack.ofPresheafHom τ).vcomp
      R.bicategoricalEquivalence.hom with hτStrdef
    set α₁τ : StackInGroupoids.Hom (schemeStack T) νM₁.source.X :=
      τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _) with hα₁τdef
    have hα₁'prop : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack T).toSchPseudofunctor.obj S),
        νM₁.sourceWhole.W.objects.prop S
          ((α₁τ.app S).toFunctor.obj w) := by
      intro S w
      rw [νM₁.source_is_whole]
      trivial
    set α₁' := νM₁.sourceWhole.W.lift α₁τ hα₁'prop with hα₁'def
    have hα₁'comp : α₁'.vcomp
        (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left =
        α₁τ :=
      ClosedSubstack.lift_comp_inclusion νM₁.sourceWhole.W _ hα₁'prop
    constructor
    · obtain ⟨Rc, hRc⟩ := ha₁E.2.2 T α₁'
      obtain ⟨πc, hπc⟩ := (holdsViaSome_iff_exists Rc.toBase).mp hRc
      obtain ⟨Φc, hΦc⟩ :=
        normalizationGenericFibre_atlas_genericFibre_atlas_map_pullback_iso_etale
          M₁ M₂ MW₁ νM₁ gStack B jB hB_ne hjB_mono U a φ hφ X₁ i₁ f₁ hsq R Ψ ⟨eFst⟩ ⟨eSnd⟩ p hpdef
          hrp T τ τStr hτStrdef α₁' hα₁'comp Rc
      have hatlas : Spaces.EtaleAtlas (πc.a ≫ Φc.hom) :=
        πc.isEtaleAtlas.comp_iso Φc
      set e : πc.U ⟶ hrp.pullback τ := yoneda.preimage (πc.a ≫ Φc.hom) with hedef
      have hemap : yoneda.map e = πc.a ≫ Φc.hom := yoneda.map_preimage _
      have hes : Etale e ∧ Surjective e :=
        (etaleAtlas_yoneda_map_iff e).1 (by rw [hemap]; exact hatlas)
      have hcomp_eq : e ≫ hrp.snd τ = yoneda.preimage (πc.a ≫ Rc.toBase) := by
        apply yoneda.map_injective
        simp only [CategoryTheory.Functor.map_comp, hemap, Category.assoc, hΦc,
          CategoryTheory.yoneda.map_preimage]
      have hcomp : Etale (e ≫ hrp.snd τ) := by
        rw [hcomp_eq]; exact hπc
      exact ⟨πc.U, e, hes.1, hes.2, hcomp⟩
    · obtain ⟨Ra, hRa⟩ := haS.2.2 T α₁'
      obtain ⟨πa, hπa⟩ := (holdsViaSome_iff_exists Ra.toBase).mp hRa
      obtain ⟨Φa, hΦa⟩ :=
        normalizationGenericFibre_atlas_genericFibre_atlas_map_pullback_iso_surjective
          M₁ M₂ MW₁ νM₁ gStack B jB hB_ne U a φ hφ X₁ i₁ f₁ hsq R Ψ ⟨eFst⟩ ⟨eSnd⟩
          p hpdef hrp T τ τStr hτStrdef α₁' hα₁'comp Ra
      set e : πa.U ⟶ hrp.pullback τ := yoneda.preimage (πa.a ≫ Φa.hom) with hedef
      have hemap : yoneda.map e = πa.a ≫ Φa.hom := yoneda.map_preimage _
      have hcomp_eq : e ≫ hrp.snd τ = yoneda.preimage (πa.a ≫ Ra.toBase) := by
        apply yoneda.map_injective
        simp only [CategoryTheory.Functor.map_comp, hemap, Category.assoc, hΦa,
          CategoryTheory.yoneda.map_preimage]
      exact ⟨πa.U, e, by rw [hcomp_eq]; exact hπa⟩
  refine Spaces.EtaleAtlas.of_snd hrp ?_ ?_
  · intro T τ
    obtain ⟨⟨Wc, e, he, hsurj, hcomp⟩, _⟩ := hmain τ
    exact HodgeAtoms.SmoothArtin.etale_surjective_precomposition_cancellation
      e (hrp.snd τ) he hsurj hcomp
  · intro T τ
    obtain ⟨_, ⟨Wa, e, hcomp⟩⟩ := hmain τ
    exact ⟨fun t => by
      obtain ⟨w, hw⟩ := hcomp.surj t
      exact ⟨e w, hw⟩⟩

end HodgeAtoms.Stack

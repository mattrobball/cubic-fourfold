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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.Diagonal
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.etale_of_etale_on_etale_presentation
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.groupoid_valued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas.atlas_map.pullback_iso_etale

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The source equation for a point of a space representation: in the abstract setting of
two space representations `Rc` and `R` over a discrete presheaf target, with the first
projection of a test map `τStr` to the 2-fibre product of `R` factored through `incl`, the
composite of the first projection of `Rc` with the presheaf map induced by `CA`, `incl` and `H`
equals the composite of its second projection, `τ`, the second projection of `R` and the
presheaf map induced by `tκ`, because at each point the isomorphism of `Rc`, mapped along
`incl` and `H`, and the isomorphism of the object of `R` attached to `τ` identify the two
points of the discrete target. -/
private theorem atlasPullbackSourceEq {U T Sspec : Scheme.{u}}
    {W S : SchPseudofunctor.{u}} {Dp : Scheme.{u}ᵒᵖ ⥤ Type u}
    {CA : (schemeStack U).toSchPseudofunctor.StrongTrans W}
    {α : (schemeStack T).toSchPseudofunctor.StrongTrans W}
    (Rc : SpaceRep CA α)
    {incl : W.StrongTrans S}
    {H : S.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} Dp)}
    {tκ : (schemeStack Sspec).toSchPseudofunctor.StrongTrans
      (Pseudofunctor.ofPresheaf.{u + 1} Dp)}
    {R : SpaceRep H tκ}
    {τ : yoneda.obj T ⟶ R.space}
    {τStr : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} H tκ)}
    (hτStr : τStr = (HodgeAtoms.Stack.ofPresheafHom τ).vcomp
      R.bicategoricalEquivalence.hom)
    (hαIncl : α.vcomp incl =
      τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ)) :
    Rc.toSource ≫ homOfStrongTrans ((CA.vcomp incl).vcomp H) =
      (Rc.toBase ≫ τ ≫ R.toBase) ≫ homOfStrongTrans tκ := by
  classical
  have hptD : ∀ {W' : Scheme.{u}}
      (η : (schemeStack W').toSchPseudofunctor.StrongTrans
        (Pseudofunctor.ofPresheaf.{u + 1} Dp)) (b : Scheme.{u}ᵒᵖ)
      (y : (yoneda.obj W').obj b),
      (homOfStrongTrans η).app b y =
        HodgeAtoms.Stack.pt Dp
          ((η.app ⟨b⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv
              (P := yoneda.obj W') b).symm y)) := by
    intro W' η b y
    simp only [homOfStrongTrans, HodgeAtoms.Stack.pt, Pseudofunctor.ofPresheaf.objEquiv]
    rfl
  have hsymm : ∀ {W' : Scheme.{u}} {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ W'),
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W') b).symm w =
        schemePt w := by
    intro W' b w
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W') b).injective
    rw [Equiv.apply_symm_apply, objEquiv_schemePt]
  have hpt_eq : ∀ {W' : Scheme.{u}} {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ W'),
      schemePt w =
        (show ULift.{u + 1} (Discrete ((yoneda.obj W').obj b)) from ⟨⟨w⟩⟩) := by
    intro W' b w
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W') b).injective
    rw [objEquiv_schemePt]
    rfl
  ext b c
  have hx : (Rc.objOf c).fst = schemePt (Rc.toSource.app b c) := Rc.objOf_fst c
  have ht : (Rc.objOf c).snd = schemePt (Rc.toBase.app b c) := Rc.objOf_snd c
  have hLHS : ((Rc.toSource ≫ homOfStrongTrans ((CA.vcomp incl).vcomp H)).app b c) =
      HodgeAtoms.Stack.pt Dp
        ((((CA.vcomp incl).vcomp H).app ⟨b⟩).toFunctor.obj
          (schemePt (Rc.toSource.app b c))) := by
    have hptCA := hptD ((CA.vcomp incl).vcomp H) b (Rc.toSource.app b c)
    rw [hsymm] at hptCA
    exact hptCA
  have hmid : HodgeAtoms.Stack.pt Dp
        ((((CA.vcomp incl).vcomp H).app ⟨b⟩).toFunctor.obj
          (schemePt (Rc.toSource.app b c))) =
      HodgeAtoms.Stack.pt Dp
        (((incl.vcomp H).app ⟨b⟩).toFunctor.obj
          ((α.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c)))) := by
    have h1 : HodgeAtoms.Stack.pt Dp
          (((incl.vcomp H).app ⟨b⟩).toFunctor.obj
            ((CA.app ⟨b⟩).toFunctor.obj (Rc.objOf c).fst)) =
        HodgeAtoms.Stack.pt Dp
          (((incl.vcomp H).app ⟨b⟩).toFunctor.obj
            ((α.app ⟨b⟩).toFunctor.obj (Rc.objOf c).snd)) :=
      HodgeAtoms.Stack.hom_eq Dp
        (((incl.vcomp H).app ⟨b⟩).toFunctor.map (Rc.objOf c).iso.hom)
    rw [hx, ht] at h1
    exact h1
  have hmid2 : HodgeAtoms.Stack.pt Dp
        (((incl.vcomp H).app ⟨b⟩).toFunctor.obj
          ((α.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c)))) =
      HodgeAtoms.Stack.pt Dp
        ((H.app ⟨b⟩).toFunctor.obj
          ((τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))).fst) := by
    have hobj : ((incl.vcomp H).app ⟨b⟩).toFunctor.obj
          ((α.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))) =
        (H.app ⟨b⟩).toFunctor.obj
          ((τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))).fst := by
      have h1 : ((α.vcomp incl).app ⟨b⟩).toFunctor.obj
            (schemePt (Rc.toBase.app b c)) =
          ((τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ)).app
            ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c)) :=
        congrArg (fun η => (η.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))) hαIncl
      exact congrArg ((H.app ⟨b⟩).toFunctor.obj) h1
    rw [hobj]
  have hmid3 : HodgeAtoms.Stack.pt Dp
        ((H.app ⟨b⟩).toFunctor.obj
          ((τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))).fst) =
      HodgeAtoms.Stack.pt Dp
        ((tκ.app ⟨b⟩).toFunctor.obj
          ((τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))).snd) :=
    HodgeAtoms.Stack.hom_eq Dp
      ((τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))).iso.hom
  have hsndτ : ((τStr.app ⟨b⟩).toFunctor.obj
        (schemePt (Rc.toBase.app b c))).snd =
      schemePt (R.toBase.app b (τ.app b (Rc.toBase.app b c))) := by
    have hofτ : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom τ) = τ := by
      ext S y
      rfl
    have hofτobj : ((HodgeAtoms.Stack.ofPresheafHom τ).app ⟨b⟩).toFunctor.obj
          (schemePt (Rc.toBase.app b c)) =
        ⟨⟨τ.app b (Rc.toBase.app b c)⟩⟩ := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := R.space) b).injective
      rw [hpt_eq]
      have h2 := homOfStrongTrans_app (HodgeAtoms.Stack.ofPresheafHom τ) b
        (Rc.toBase.app b c)
      rw [hofτ] at h2
      exact h2.symm
    have h1 : (τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c)) =
        (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj
          ⟨⟨τ.app b (Rc.toBase.app b c)⟩⟩ := by
      rw [hτStr]
      exact congrArg ((R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj) hofτobj
    rw [h1]
    have hbicat := HodgeAtoms.Stack.SpaceRep.bicategoricalEquivalence_hom_app_obj R b
      ⟨⟨τ.app b (Rc.toBase.app b c)⟩⟩
    rw [hbicat]
    exact R.objOf_snd _
  have hRHS : HodgeAtoms.Stack.pt Dp
        ((tκ.app ⟨b⟩).toFunctor.obj
          ((τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))).snd) =
      (((Rc.toBase ≫ τ ≫ R.toBase) ≫ homOfStrongTrans tκ).app b c) := by
    rw [hsndτ]
    have h2 := hptD tκ b (R.toBase.app b (τ.app b (Rc.toBase.app b c)))
    rw [hsymm] at h2
    exact h2.symm
  exact hLHS.trans (hmid.trans (hmid2.trans (hmid3.trans hRHS)))

/-- The representing algebraic space of the atlas `a : U →` normalization
source, pulled back along the first projection of a test map `τ` to `R.space`, is
isomorphic (over the test scheme) to the scheme representing the base change of
the atlas map `p`: a point of the former is a point of `U` together with a test
point and an isomorphism in the source stack; the isomorphism is unique
because the 2-fibre product is represented by the algebraic space `R.space`
(hence has discrete fibres), so the `U` point lies over `B` (by the pullback
square defining `X₁`) and gives a point of `X₁`, hence of the generic fibre;
conversely a point of the base-change scheme gives such a `U` point and the
isomorphism is read off from the equality of the two points in `R.space`. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.generic_fibre_atlas.atlas_map.pullback_iso_surjective"]
theorem normalizationGenericFibre_atlas_genericFibre_atlas_map_pullback_iso_surjective
    {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (U : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack U) νM₁.sourceWhole.W.toStack)
    (φ : yoneda.obj U ⟶ M₂.left.obj)
    (hφ : φ = HodgeAtoms.Stack.homOfStrongTrans
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁)
              MW₁.W).left).vcomp
          gStack.left))
    (X₁ : Scheme.{u}) (i₁ : X₁ ⟶ U)
    (f₁ : X₁ ⟶ B)
    (hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB)
    (R : SpaceRep
      (Pseudofunctor.StrongTrans.vcomp
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
        gStack.left)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)))
    (Ψ : (schemeStack (f₁.fiber (genericPoint B))).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp
            (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
              νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
            gStack.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))))
    (eFst : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp
            (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
              νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
            gStack.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) ≅
        (HodgeAtoms.schemeStackMap (f₁.fiberι (genericPoint B) ≫ i₁)).vcomp
          (a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left)))
    (eSnd : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp
            (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
              νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
            gStack.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) ≅
        HodgeAtoms.schemeStackMap (f₁.fiberToSpecResidueField (genericPoint B))))
    (p : yoneda.obj (f₁.fiber (genericPoint B)) ⟶ R.space)
    (hp : p = homOfStrongTrans (Ψ.vcomp R.bicategoricalEquivalence.inv))
    (hrp : yoneda.relativelyRepresentable p)
    (T : Scheme.{u}) (τ : yoneda.obj T ⟶ R.space)
    (τStr : (schemeStack T).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp
            (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
              νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
            gStack.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))))
    (hτStr : τStr = (HodgeAtoms.Stack.ofPresheafHom τ).vcomp
      R.bicategoricalEquivalence.hom)
    (α₁' : (schemeStack T).toSchPseudofunctor.StrongTrans
      νM₁.sourceWhole.W.toStack.toSchPseudofunctor)
    (hα₁' : α₁'.vcomp ((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left) =
      τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (Pseudofunctor.StrongTrans.vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
          gStack.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))))
    (Ra : SpaceRep a α₁') :
    ∃ Φ : Ra.space ≅ yoneda.obj (hrp.pullback τ),
      Φ.hom ≫ yoneda.map (hrp.snd τ) = Ra.toBase := by
  classical
  let incl : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.StrongTrans
      νM₁.source.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let H : νM₁.source.X.toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp iν.left gStack.left
  have hφH : homOfStrongTrans ((a.vcomp incl).vcomp H) = φ := by
    rw [hφ]
    exact (homOfStrongTrans_functorial.2.2
      (CategoryTheory.Pseudofunctor.StrongTrans.associator (a.vcomp incl)
        (show νM₁.source.X.toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor from iν.left)
        gStack.left)).symm
  have htκhom : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) =
      yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB := by
    ext S y
    rfl
  have hsrc : Ra.toSource ≫ φ =
      (Ra.toBase ≫ τ ≫ R.toBase) ≫
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB) := by
    have h : Ra.toSource ≫ homOfStrongTrans ((a.vcomp incl).vcomp H) =
        (Ra.toBase ≫ τ ≫ R.toBase) ≫ homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) :=
      atlasPullbackSourceEq Ra hτStr hα₁'
    rw [hφH, htκhom] at h
    exact h
  have hfib : IsPullback (yoneda.map (f₁.fiberι (genericPoint B)))
      (yoneda.map (f₁.fiberToSpecResidueField (genericPoint B)))
      (yoneda.map f₁) (yoneda.map (B.fromSpecResidueField (genericPoint B))) :=
    Functor.map_isPullback yoneda
      (IsPullback.of_hasPullback f₁ (B.fromSpecResidueField (genericPoint B)))
  have hout := hfib.paste_horiz hsq
  set G : Ra.space ⟶ yoneda.obj (f₁.fiber (genericPoint B)) :=
    hout.lift Ra.toSource (Ra.toBase ≫ τ ≫ R.toBase) hsrc with hGdef
  have hGfst : G ≫ yoneda.map (f₁.fiberι (genericPoint B) ≫ i₁) = Ra.toSource := by
    rw [Functor.map_comp]
    exact hout.lift_fst _ _ _
  have hGsnd : G ≫ yoneda.map (f₁.fiberToSpecResidueField (genericPoint B)) =
      Ra.toBase ≫ τ ≫ R.toBase :=
    hout.lift_snd _ _ _
  have hFibExt : ∀ {Z : Scheme.{u}} (g g' : Z ⟶ f₁.fiber (genericPoint B)),
      g ≫ (f₁.fiberι (genericPoint B) ≫ i₁) = g' ≫ (f₁.fiberι (genericPoint B) ≫ i₁) →
      g ≫ f₁.fiberToSpecResidueField (genericPoint B) =
        g' ≫ f₁.fiberToSpecResidueField (genericPoint B) → g = g' := by
    intro Z g g' h1 h2
    apply yoneda.map_injective
    apply hout.hom_ext
    · simp only [← Functor.map_comp]
      exact congrArg yoneda.map h1
    · simp only [← Functor.map_comp]
      exact congrArg yoneda.map h2
  have hCApt : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ U),
      ((a.app ⟨b⟩).toFunctor.obj (schemePt w)) =
        ((a.app ⟨b⟩).toFunctor.obj (schemePt (w ≫ 𝟙 U))) := by
    intro b w
    rw [Category.comp_id]
  have eFst' : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (Pseudofunctor.StrongTrans.vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
          gStack.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) ≅
      (HodgeAtoms.schemeStackMap ((f₁.fiberι (genericPoint B) ≫ i₁) ≫ 𝟙 U)).vcomp
        (a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left)) := by
    rw [Category.comp_id]
    exact eFst
  have hS : IsGroupoidValued νM₁.source.X.toSchPseudofunctor :=
    fun T' => νM₁.source.X.isGroupoid T'
  have hff := closedSubstack_inclusionOver_fullyFaithful νM₁.source νM₁.sourceWhole.W
  exact atlasPullbackIsoOfLift (i₁ := 𝟙 U) (f₁.fiberι (genericPoint B) ≫ i₁)
    (f₁.fiberToSpecResidueField (genericPoint B)) Ra hCApt hff hS R hτStr hα₁'
    eFst' eSnd hp hrp hGfst hGsnd hFibExt

end HodgeAtoms.Stack

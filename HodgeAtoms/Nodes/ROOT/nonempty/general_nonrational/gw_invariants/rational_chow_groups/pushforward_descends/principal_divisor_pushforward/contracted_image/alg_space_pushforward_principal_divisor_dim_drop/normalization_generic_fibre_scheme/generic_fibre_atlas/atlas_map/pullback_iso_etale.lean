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
public import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.generic_fibre_atlas.point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.groupoid_valued

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The B-coordinate equality for a point of the restricted representation: in the
abstract setting of two space representations `Rc` and `R` over a discrete presheaf
target, with the Cartesian square over `φ` and `jB`, the identification of `φ` and of
the composite atlas map into the target, and the first-projection factorisation, the
`B`-coordinate of the `X₁` point of a point of `Rc` equals the prescribed composite
through the residue-field spectrum, because the two composites to the target agree
by the representation isomorphism and `jB` is a monomorphism. -/
private theorem atlasPullbackBCoordEq {X₁ U B T Sspec : Scheme.{u}}
    (fromSpec : Sspec ⟶ B)
    {W S : SchPseudofunctor.{u}} {Dp : Scheme.{u}ᵒᵖ ⥤ Type u}
    {CA : (schemeStack X₁).toSchPseudofunctor.StrongTrans W}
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
      τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ))
    {i₁ : X₁ ⟶ U} {f₁ : X₁ ⟶ B}
    {φ : yoneda.obj U ⟶ Dp} {jB : yoneda.obj B ⟶ Dp} (hjB : Mono jB)
    (hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB)
    (hCAinclH : homOfStrongTrans ((CA.vcomp incl).vcomp H) =
      yoneda.map i₁ ≫ φ)
    (htκhom : homOfStrongTrans tκ = yoneda.map fromSpec ≫ jB) :
    Rc.toSource ≫ yoneda.map f₁ =
      (Rc.toBase ≫ τ ≫ R.toBase) ≫ yoneda.map fromSpec := by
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
  apply (cancel_mono jB).mp
  ext b c
  have hx : (Rc.objOf c).fst = schemePt (Rc.toSource.app b c) := Rc.objOf_fst c
  have ht : (Rc.objOf c).snd = schemePt (Rc.toBase.app b c) := Rc.objOf_snd c
  have hsqapp : φ.app b (Rc.toSource.app b c ≫ i₁) =
      jB.app b (Rc.toSource.app b c ≫ f₁) := by
    have h := congrArg (fun m : yoneda.obj X₁ ⟶ Dp => m.app b
      (Rc.toSource.app b c)) hsq.w
    simp only [NatTrans.comp_app] at h
    change φ.app b (Rc.toSource.app b c ≫ i₁) =
      jB.app b (Rc.toSource.app b c ≫ f₁) at h
    exact h
  have hLHS : ((Rc.toSource ≫ yoneda.map f₁ ≫ jB).app b c) =
      HodgeAtoms.Stack.pt Dp
        ((((CA.vcomp incl).vcomp H).app ⟨b⟩).toFunctor.obj
          (schemePt (Rc.toSource.app b c))) := by
    have hptCA := hptD ((CA.vcomp incl).vcomp H) b (Rc.toSource.app b c)
    rw [hsymm] at hptCA
    have hptCA2 : ((yoneda.map i₁ ≫ φ).app b (Rc.toSource.app b c)) =
        HodgeAtoms.Stack.pt Dp
          ((((CA.vcomp incl).vcomp H).app ⟨b⟩).toFunctor.obj
            (schemePt (Rc.toSource.app b c))) := by
      rw [← hCAinclH]
      exact hptCA
    exact hsqapp.symm.trans hptCA2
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
          ((τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ)).app ⟨b⟩).toFunctor.obj
            (schemePt (Rc.toBase.app b c)) :=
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
      (((Rc.toBase ≫ τ ≫ R.toBase) ≫ yoneda.map fromSpec ≫ jB).app b c) := by
    rw [hsndτ]
    have h1 : (homOfStrongTrans tκ).app b
          (R.toBase.app b (τ.app b (Rc.toBase.app b c))) =
        HodgeAtoms.Stack.pt Dp
          ((tκ.app ⟨b⟩).toFunctor.obj
            (schemePt (R.toBase.app b (τ.app b (Rc.toBase.app b c))))) := by
      have h2 := hptD tκ b (R.toBase.app b (τ.app b (Rc.toBase.app b c)))
      rwa [hsymm] at h2
    rw [← h1, htκhom]
    rfl
  calc ((Rc.toSource ≫ yoneda.map f₁ ≫ jB).app b c)
      = HodgeAtoms.Stack.pt Dp
          ((((CA.vcomp incl).vcomp H).app ⟨b⟩).toFunctor.obj
            (schemePt (Rc.toSource.app b c))) := hLHS
    _ = HodgeAtoms.Stack.pt Dp
          (((incl.vcomp H).app ⟨b⟩).toFunctor.obj
            ((α.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c)))) := hmid
    _ = HodgeAtoms.Stack.pt Dp
          ((H.app ⟨b⟩).toFunctor.obj
            ((τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))).fst) := hmid2
    _ = HodgeAtoms.Stack.pt Dp
          ((tκ.app ⟨b⟩).toFunctor.obj
            ((τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))).snd) := hmid3
    _ = (((Rc.toBase ≫ τ ≫ R.toBase) ≫ yoneda.map fromSpec ≫ jB).app b c) := hRHS

/-- The atlas-map compatibility for the restricted representation: in the abstract
setting of two space representations `Rc` and `R` over a discrete presheaf target,
with the lift `Ψ` of a scheme `Fib` to their 2-fibre product, its two projection
identifications, and a map `G` to the functor of points of `Fib` with prescribed
projections, the composite of `G` with the atlas map to `R` equals the second
projection of `Rc` followed by the test map to `R`, because the two objects of the
2-fibre product over `R` attached to a point of `G` are isomorphic: their first
components are isomorphic by the first projection identification and the
representation isomorphism of `Rc` mapped along the inclusion, and their second
components are isomorphic by the second projection identification, with
compatibility automatic in the discrete target. -/
private theorem atlasPullbackCompPEq {X₁ U T Sspec Fib : Scheme.{u}}
    (ιF : Fib ⟶ X₁) (toSpec : Fib ⟶ Sspec)
    {W S : SchPseudofunctor.{u}} {Dp : Scheme.{u}ᵒᵖ ⥤ Type u}
    {i₁ : X₁ ⟶ U}
    {CA : (schemeStack X₁).toSchPseudofunctor.StrongTrans W}
    {α : (schemeStack T).toSchPseudofunctor.StrongTrans W}
    (Rc : SpaceRep CA α)
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans W}
    (hCApt : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ X₁),
      ((CA.app ⟨b⟩).toFunctor.obj (schemePt w)) =
        ((a.app ⟨b⟩).toFunctor.obj (schemePt (w ≫ i₁))))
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
      τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ))
    {Ψ : (schemeStack Fib).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} H tκ)}
    (eFst : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ ≅
      (HodgeAtoms.schemeStackMap (ιF ≫ i₁)).vcomp (a.vcomp incl)))
    (eSnd : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} H tκ ≅
      HodgeAtoms.schemeStackMap toSpec))
    {p : yoneda.obj Fib ⟶ R.space}
    (hp : p = homOfStrongTrans (Ψ.vcomp R.bicategoricalEquivalence.inv))
    {G : Rc.space ⟶ yoneda.obj Fib}
    (hGfst : G ≫ yoneda.map ιF = Rc.toSource)
    (hGsnd : G ≫ yoneda.map toSpec = Rc.toBase ≫ τ ≫ R.toBase) :
    G ≫ p = Rc.toBase ≫ τ := by
  classical
  have homD_eq : ∀ {S : Scheme.{u}}
      {x y : (Pseudofunctor.ofPresheaf.{u + 1} Dp).obj ⟨op S⟩} (m n : x ⟶ y),
      m = n := by
    intro S x y m n
    cases m; cases n; rfl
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
  obtain ⟨eFstIso⟩ := eFst
  obtain ⟨eSndIso⟩ := eSnd
  have eFstObj : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (schemeStack Fib).toSchPseudofunctor.obj ⟨b⟩),
      (((Ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ).app ⟨b⟩).toFunctor.obj x) ≅
        ((((HodgeAtoms.schemeStackMap (ιF ≫ i₁)).vcomp
          (a.vcomp incl)).app ⟨b⟩).toFunctor.obj x) := by
    intro b x
    have h := Pseudofunctor.StrongTrans.isoApp eFstIso ⟨b⟩
    refine ⟨h.hom.toNatTrans.app x, h.inv.toNatTrans.app x, ?_, ?_⟩
    · have hh := CategoryTheory.NatTrans.congr_app
        (congrArg CategoryTheory.Cat.Hom₂.toNatTrans h.hom_inv_id) x
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at hh
      exact hh
    · have hh := CategoryTheory.NatTrans.congr_app
        (congrArg CategoryTheory.Cat.Hom₂.toNatTrans h.inv_hom_id) x
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at hh
      exact hh
  have eSndObj : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : (schemeStack Fib).toSchPseudofunctor.obj ⟨b⟩),
      (((Ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} H tκ).app ⟨b⟩).toFunctor.obj x) ≅
        (((HodgeAtoms.schemeStackMap
          toSpec).app ⟨b⟩).toFunctor.obj x) := by
    intro b x
    have h := Pseudofunctor.StrongTrans.isoApp eSndIso ⟨b⟩
    refine ⟨h.hom.toNatTrans.app x, h.inv.toNatTrans.app x, ?_, ?_⟩
    · have hh := CategoryTheory.NatTrans.congr_app
        (congrArg CategoryTheory.Cat.Hom₂.toNatTrans h.hom_inv_id) x
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at hh
      exact hh
    · have hh := CategoryTheory.NatTrans.congr_app
        (congrArg CategoryTheory.Cat.Hom₂.toNatTrans h.inv_hom_id) x
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at hh
      exact hh
  have hx : (Rc.objOf c).fst = schemePt (Rc.toSource.app b c) := Rc.objOf_fst c
  have ht : (Rc.objOf c).snd = schemePt (Rc.toBase.app b c) := Rc.objOf_snd c
  have hGptι : G.app b c ≫ ιF =
      Rc.toSource.app b c :=
    congrArg (fun m => m.app b c) hGfst
  have hGptTo : G.app b c ≫ toSpec =
      R.toBase.app b (τ.app b (Rc.toBase.app b c)) :=
    congrArg (fun m => m.app b c) hGsnd
  have hisoCA : (((CA).app ⟨b⟩).toFunctor.obj (schemePt (Rc.toSource.app b c))) ≅
      ((α.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))) :=
    (eqToIso (congrArg (((CA).app ⟨b⟩).toFunctor.obj) hx)).symm ≪≫ (Rc.objOf c).iso ≪≫
      eqToIso (congrArg ((α.app ⟨b⟩).toFunctor.obj) ht)
  have hofτobj : ((HodgeAtoms.Stack.ofPresheafHom τ).app ⟨b⟩).toFunctor.obj
        (schemePt (Rc.toBase.app b c)) =
      ⟨⟨τ.app b (Rc.toBase.app b c)⟩⟩ := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := R.space) b).injective
    rw [hpt_eq]
    have hofτ : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom τ) = τ := by
      ext S y
      rfl
    have h2 := homOfStrongTrans_app (HodgeAtoms.Stack.ofPresheafHom τ) b
      (Rc.toBase.app b c)
    rw [hofτ] at h2
    exact h2.symm
  have hτobj : (τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c)) =
      R.objOf (τ.app b (Rc.toBase.app b c)) := by
    have h1 : (τStr.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c)) =
        (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj
          ⟨⟨τ.app b (Rc.toBase.app b c)⟩⟩ := by
      rw [hτStr]
      exact congrArg ((R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj) hofτobj
    rw [h1]
    have hbicat := HodgeAtoms.Stack.SpaceRep.bicategoricalEquivalence_hom_app_obj R b
      ⟨⟨τ.app b (Rc.toBase.app b c)⟩⟩
    rw [hbicat]
    exact (R.objOf_eq _).symm
  have hinclα : (incl.app ⟨b⟩).toFunctor.obj
        ((α.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))) =
      (R.objOf (τ.app b (Rc.toBase.app b c))).fst := by
    have h1 : ((α.vcomp incl).app ⟨b⟩).toFunctor.obj
          (schemePt (Rc.toBase.app b c)) =
        ((τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ)).app ⟨b⟩).toFunctor.obj
          (schemePt (Rc.toBase.app b c)) :=
      congrArg (fun η => (η.app ⟨b⟩).toFunctor.obj (schemePt (Rc.toBase.app b c))) hαIncl
    exact h1.trans (congrArg (fun o => o.fst) hτobj)
  have hsmFst : ((HodgeAtoms.schemeStackMap (ιF ≫ i₁)).app ⟨b⟩).toFunctor.obj
        (schemePt (G.app b c)) =
      schemePt (G.app b c ≫ (ιF ≫ i₁)) := by
    have h := HodgeAtoms.Stack.schemeStackMap_app_obj_point
      (ιF ≫ i₁) (G.app b c)
    simp only [hsymm] at h
    exact h
  have hsmSnd : ((HodgeAtoms.schemeStackMap
        toSpec).app ⟨b⟩).toFunctor.obj
        (schemePt (G.app b c)) =
      schemePt (G.app b c ≫ toSpec) := by
    have h := HodgeAtoms.Stack.schemeStackMap_app_obj_point
      toSpec (G.app b c)
    simp only [hsymm] at h
    exact h
  have heFstObj : ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt (G.app b c))).fst ≅
      (incl.app ⟨b⟩).toFunctor.obj
        (((CA).app ⟨b⟩).toFunctor.obj (schemePt (Rc.toSource.app b c))) := by
    have e1 := eFstObj b (schemePt (G.app b c))
    refine e1.trans (eqToIso ?_)
    calc (((HodgeAtoms.schemeStackMap (ιF ≫ i₁)).vcomp
            (a.vcomp incl)).app ⟨b⟩).toFunctor.obj (schemePt (G.app b c))
        = ((a.vcomp incl).app ⟨b⟩).toFunctor.obj
            (schemePt (G.app b c ≫ (ιF ≫ i₁))) :=
          congrArg (((a.vcomp incl).app ⟨b⟩).toFunctor.obj) hsmFst
      _ = (incl.app ⟨b⟩).toFunctor.obj
            ((a.app ⟨b⟩).toFunctor.obj
              (schemePt (G.app b c ≫ (ιF ≫ i₁)))) := rfl
      _ = (incl.app ⟨b⟩).toFunctor.obj
            ((a.app ⟨b⟩).toFunctor.obj
              (schemePt (Rc.toSource.app b c ≫ i₁))) :=
          congrArg (fun w => (incl.app ⟨b⟩).toFunctor.obj
            ((a.app ⟨b⟩).toFunctor.obj (schemePt w)))
            (by rw [← Category.assoc, hGptι])
      _ = (incl.app ⟨b⟩).toFunctor.obj
            (((CA).app ⟨b⟩).toFunctor.obj (schemePt (Rc.toSource.app b c))) := congrArg ((incl.app ⟨b⟩).toFunctor.obj) (hCApt (Rc.toSource.app b c)).symm
  have heSndObj : ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt (G.app b c))).snd ≅
      schemePt (R.toBase.app b (τ.app b (Rc.toBase.app b c))) := by
    have e1 := eSndObj b (schemePt (G.app b c))
    refine e1.trans (eqToIso ?_)
    calc ((HodgeAtoms.schemeStackMap
            toSpec).app ⟨b⟩).toFunctor.obj
          (schemePt (G.app b c))
        = schemePt (G.app b c ≫ toSpec) := hsmSnd
      _ = schemePt (R.toBase.app b (τ.app b (Rc.toBase.app b c))) :=
          congrArg schemePt hGptTo
  have fstIso : ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt (G.app b c))).fst ≅
      (R.objOf (τ.app b (Rc.toBase.app b c))).fst :=
    heFstObj.trans (((incl.app ⟨b⟩).toFunctor.mapIso hisoCA) ≪≫ eqToIso hinclα)
  have sndIso : ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt (G.app b c))).snd ≅
      (R.objOf (τ.app b (Rc.toBase.app b c))).snd :=
    heSndObj.trans (eqToIso (R.objOf_snd _).symm)
  have hisoR : ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt (G.app b c))) ≅
      R.objOf (τ.app b (Rc.toBase.app b c)) :=
    CategoryTheory.Limits.CategoricalPullback.mkIso fstIso sndIso (homD_eq _ _)
  have hpoint : R.pointOf ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt (G.app b c))) =
      τ.app b (Rc.toBase.app b c) := by
    have h := (R.pointOf_eq_iff).mpr ⟨hisoR⟩
    rw [R.pointOf_objOf] at h
    exact h
  exact calc ((G ≫ p).app b c) = p.app b (G.app b c) := rfl
    _ = R.pointOf ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt (G.app b c))) := by
        rw [hp]
        have h := spaceRep_homOfStrongTrans_inv_app R Ψ b (G.app b c)
        rw [hsymm] at h
        exact h
    _ = τ.app b (Rc.toBase.app b c) := hpoint
    _ = (Rc.toBase ≫ τ).app b c := rfl

/-- Points of the restricted representation are determined by their two projections: in
the abstract setting of a space representation `Rc` over a stack `W` whose second leg
`α`, followed by a fully faithful inclusion `incl` into a stack `S` with groupoid fibres,
is the first projection of a map `τStr` to a 2-fibre product represented by an algebraic
space `R` over a discrete presheaf target, two points of `Rc` with the same source and
base projections are equal, because morphisms in `W` into an object in the image of `α`
are unique (they are detected in `S`, where `R` forces uniqueness). -/
private theorem atlasPullbackPointExt {X₁ T Sspec : Scheme.{u}}
    {W S : SchPseudofunctor.{u}} {Dp : Scheme.{u}ᵒᵖ ⥤ Type u}
    {CA : (schemeStack X₁).toSchPseudofunctor.StrongTrans W}
    {α : (schemeStack T).toSchPseudofunctor.StrongTrans W}
    (Rc : SpaceRep CA α)
    {incl : W.StrongTrans S}
    (hff : ∀ b : Scheme.{u}ᵒᵖ, (incl.app ⟨b⟩).toFunctor.FullyFaithful)
    (hS : IsGroupoidValued S)
    {H : S.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} Dp)}
    {tκ : (schemeStack Sspec).toSchPseudofunctor.StrongTrans
      (Pseudofunctor.ofPresheaf.{u + 1} Dp)}
    (R : SpaceRep H tκ)
    {τStr : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} H tκ)}
    (hαIncl : α.vcomp incl =
      τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ))
    {b : Scheme.{u}ᵒᵖ} {c c' : Rc.space.obj b}
    (hsrc : Rc.toSource.app b c = Rc.toSource.app b c')
    (hbase : Rc.toBase.app b c = Rc.toBase.app b c') :
    c = c' := by
  classical
  have homD_eq : ∀ {x y : (Pseudofunctor.ofPresheaf.{u + 1} Dp).obj ⟨b⟩} (m n : x ⟶ y),
      m = n := by
    intro x y m n
    cases m; cases n; rfl
  have thin : ∀ {y : W.obj ⟨b⟩} (t₀ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
      (m m' : y ⟶ (α.app ⟨b⟩).toFunctor.obj t₀), m = m' := by
    intro y t₀ m m'
    apply (hff b).map_injective
    have E : (incl.app ⟨b⟩).toFunctor.obj ((α.app ⟨b⟩).toFunctor.obj t₀) =
        ((τStr.app ⟨b⟩).toFunctor.obj t₀).fst :=
      congrArg (fun η => (η.app ⟨b⟩).toFunctor.obj t₀) hαIncl
    have h := R.map_injective_of_groupoid hS ((τStr.app ⟨b⟩).toFunctor.obj t₀)
      ((incl.app ⟨b⟩).toFunctor.map m ≫ eqToHom E)
      ((incl.app ⟨b⟩).toFunctor.map m' ≫ eqToHom E) (homD_eq _ _)
    exact (cancel_mono (eqToHom E)).mp h
  have hfst : (Rc.objOf c).fst = (Rc.objOf c').fst := by
    rw [Rc.objOf_fst, Rc.objOf_fst, hsrc]
  have hsnd : (Rc.objOf c).snd = (Rc.objOf c').snd := by
    rw [Rc.objOf_snd, Rc.objOf_snd, hbase]
  calc c = Rc.pointOf (Rc.objOf c) := (Rc.pointOf_objOf c).symm
    _ = Rc.pointOf (Rc.objOf c') :=
        Rc.pointOf_eq_iff.mpr
          ⟨CategoryTheory.Limits.CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hsnd)
            (thin _ _ _)⟩
    _ = c' := Rc.pointOf_objOf c'

/-- Every point of the base change is hit: in the abstract setting of the atlas-map
compatibility (two space representations `Rc` and `R` over a discrete presheaf target, the
lift `Ψ` of a scheme `Fib` with its two projection identifications, a fully faithful
inclusion `incl`, and a map `G` to the functor of points of `Fib` with prescribed
projections, where morphisms to `Fib` are determined by their composites with `ιF` and
`toSpec`), for scheme points `g` of `Fib` and `s` of `T` with the same image in
`R.space`, there is a point of `Rc` sent by `G` to `g` and with base projection `s`: it is
the point attached to `g ≫ ιF`, `s` and the isomorphism read off from `Ψ(g)` and the
object of `R` attached to `τ(s)`, lifted through `incl`. -/
private theorem atlasPullbackPointExists {X₁ U T Sspec Fib : Scheme.{u}}
    (ιF : Fib ⟶ X₁) (toSpec : Fib ⟶ Sspec)
    {W S : SchPseudofunctor.{u}} {Dp : Scheme.{u}ᵒᵖ ⥤ Type u}
    {i₁ : X₁ ⟶ U}
    {CA : (schemeStack X₁).toSchPseudofunctor.StrongTrans W}
    {α : (schemeStack T).toSchPseudofunctor.StrongTrans W}
    (Rc : SpaceRep CA α)
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans W}
    (hCApt : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ X₁),
      ((CA.app ⟨b⟩).toFunctor.obj (schemePt w)) =
        ((a.app ⟨b⟩).toFunctor.obj (schemePt (w ≫ i₁))))
    {incl : W.StrongTrans S}
    (hff : ∀ b : Scheme.{u}ᵒᵖ, (incl.app ⟨b⟩).toFunctor.FullyFaithful)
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
      τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ))
    {Ψ : (schemeStack Fib).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} H tκ)}
    (eFst : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ ≅
      (HodgeAtoms.schemeStackMap (ιF ≫ i₁)).vcomp (a.vcomp incl)))
    (eSnd : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} H tκ ≅
      HodgeAtoms.schemeStackMap toSpec))
    {p : yoneda.obj Fib ⟶ R.space}
    (hp : p = homOfStrongTrans (Ψ.vcomp R.bicategoricalEquivalence.inv))
    {G : Rc.space ⟶ yoneda.obj Fib}
    (hGfst : G ≫ yoneda.map ιF = Rc.toSource)
    (hGsnd : G ≫ yoneda.map toSpec = Rc.toBase ≫ τ ≫ R.toBase)
    (hFibExt : ∀ {Z : Scheme.{u}} (g g' : Z ⟶ Fib), g ≫ ιF = g' ≫ ιF →
      g ≫ toSpec = g' ≫ toSpec → g = g')
    {b : Scheme.{u}ᵒᵖ} (g : b.unop ⟶ Fib) (s : b.unop ⟶ T)
    (hgs : p.app b g = τ.app b s) :
    ∃ c : Rc.space.obj b, G.app b c = g ∧ Rc.toBase.app b c = s := by
  classical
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
  obtain ⟨eFstIso⟩ := eFst
  obtain ⟨eSndIso⟩ := eSnd
  have eFstObj : ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt g)).fst ≅
      ((((HodgeAtoms.schemeStackMap (ιF ≫ i₁)).vcomp
          (a.vcomp incl)).app ⟨b⟩).toFunctor.obj (schemePt g)) := by
    have h := Pseudofunctor.StrongTrans.isoApp eFstIso ⟨b⟩
    refine ⟨h.hom.toNatTrans.app (schemePt g), h.inv.toNatTrans.app (schemePt g), ?_, ?_⟩
    · have hh := CategoryTheory.NatTrans.congr_app
        (congrArg CategoryTheory.Cat.Hom₂.toNatTrans h.hom_inv_id) (schemePt g)
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at hh
      exact hh
    · have hh := CategoryTheory.NatTrans.congr_app
        (congrArg CategoryTheory.Cat.Hom₂.toNatTrans h.inv_hom_id) (schemePt g)
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at hh
      exact hh
  have eSndObj : ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt g)).snd ⟶
      (((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj (schemePt g)) :=
    (Pseudofunctor.StrongTrans.isoApp eSndIso ⟨b⟩).hom.toNatTrans.app (schemePt g)
  have hsmFst : ((HodgeAtoms.schemeStackMap (ιF ≫ i₁)).app ⟨b⟩).toFunctor.obj
        (schemePt g) = schemePt (g ≫ (ιF ≫ i₁)) := by
    have h := HodgeAtoms.Stack.schemeStackMap_app_obj_point (ιF ≫ i₁) g
    simp only [hsymm] at h
    exact h
  have hsmSnd : ((HodgeAtoms.schemeStackMap toSpec).app ⟨b⟩).toFunctor.obj
        (schemePt g) = schemePt (g ≫ toSpec) := by
    have h := HodgeAtoms.Stack.schemeStackMap_app_obj_point toSpec g
    simp only [hsymm] at h
    exact h
  have hfstObj : (((HodgeAtoms.schemeStackMap (ιF ≫ i₁)).vcomp
        (a.vcomp incl)).app ⟨b⟩).toFunctor.obj (schemePt g) =
      (incl.app ⟨b⟩).toFunctor.obj ((CA.app ⟨b⟩).toFunctor.obj (schemePt (g ≫ ιF))) := by
    calc (((HodgeAtoms.schemeStackMap (ιF ≫ i₁)).vcomp
            (a.vcomp incl)).app ⟨b⟩).toFunctor.obj (schemePt g)
        = ((a.vcomp incl).app ⟨b⟩).toFunctor.obj (schemePt (g ≫ (ιF ≫ i₁))) :=
          congrArg (((a.vcomp incl).app ⟨b⟩).toFunctor.obj) hsmFst
      _ = (incl.app ⟨b⟩).toFunctor.obj
            ((a.app ⟨b⟩).toFunctor.obj (schemePt ((g ≫ ιF) ≫ i₁))) := by
          rw [Category.assoc]
          rfl
      _ = (incl.app ⟨b⟩).toFunctor.obj ((CA.app ⟨b⟩).toFunctor.obj (schemePt (g ≫ ιF))) :=
          congrArg ((incl.app ⟨b⟩).toFunctor.obj) (hCApt (g ≫ ιF)).symm
  have hpg : p.app b g = R.pointOf ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt g)) := by
    rw [hp]
    have h := spaceRep_homOfStrongTrans_inv_app R Ψ b g
    rw [hsymm] at h
    exact h
  have hbaseP : R.toBase.app b (p.app b g) = g ≫ toSpec := by
    rw [hpg]
    refine (R.toBase_pointOf ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt g))).trans ?_
    exact (congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Sspec) b)
      ((eq_of_hom_schemeFibre eSndObj).trans hsmSnd)).trans (objEquiv_schemePt _)
  obtain ⟨eΨ⟩ : Nonempty ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt g) ≅ R.objOf (τ.app b s)) := by
    apply R.pointOf_eq_iff.mp
    rw [R.pointOf_objOf, ← hgs, hpg]
  have hofτobj : ((HodgeAtoms.Stack.ofPresheafHom τ).app ⟨b⟩).toFunctor.obj
        (schemePt s) = ⟨⟨τ.app b s⟩⟩ := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := R.space) b).injective
    rw [hpt_eq]
    have hofτ : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom τ) = τ := by
      ext S y
      rfl
    have h2 := homOfStrongTrans_app (HodgeAtoms.Stack.ofPresheafHom τ) b s
    rw [hofτ] at h2
    exact h2.symm
  have hτobj : (τStr.app ⟨b⟩).toFunctor.obj (schemePt s) = R.objOf (τ.app b s) := by
    have h1 : (τStr.app ⟨b⟩).toFunctor.obj (schemePt s) =
        (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj ⟨⟨τ.app b s⟩⟩ := by
      rw [hτStr]
      exact congrArg ((R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.obj) hofτobj
    rw [h1]
    have hbicat := HodgeAtoms.Stack.SpaceRep.bicategoricalEquivalence_hom_app_obj R b
      ⟨⟨τ.app b s⟩⟩
    rw [hbicat]
    exact (R.objOf_eq _).symm
  have hinclα : (incl.app ⟨b⟩).toFunctor.obj ((α.app ⟨b⟩).toFunctor.obj (schemePt s)) =
      (R.objOf (τ.app b s)).fst := by
    have h1 : ((α.vcomp incl).app ⟨b⟩).toFunctor.obj (schemePt s) =
        ((τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ)).app ⟨b⟩).toFunctor.obj
          (schemePt s) :=
      congrArg (fun η => (η.app ⟨b⟩).toFunctor.obj (schemePt s)) hαIncl
    exact h1.trans (congrArg (fun o => o.fst) hτobj)
  let eΨfst : ((Ψ.app ⟨b⟩).toFunctor.obj (schemePt g)).fst ≅ (R.objOf (τ.app b s)).fst :=
    (CategoryTheory.Limits.CategoricalPullback.π₁ _ _).mapIso eΨ
  let eS : (incl.app ⟨b⟩).toFunctor.obj ((CA.app ⟨b⟩).toFunctor.obj (schemePt (g ≫ ιF))) ≅
      (incl.app ⟨b⟩).toFunctor.obj ((α.app ⟨b⟩).toFunctor.obj (schemePt s)) :=
    eqToIso hfstObj.symm ≪≫ eFstObj.symm ≪≫ eΨfst ≪≫ eqToIso hinclα.symm
  let cP : CategoryTheory.Limits.CategoricalPullback (CA.app ⟨b⟩).toFunctor
      (α.app ⟨b⟩).toFunctor :=
    ⟨schemePt (g ≫ ιF), schemePt s, (hff b).preimageIso eS⟩
  have hbc : Rc.toBase.app b (Rc.pointOf cP) = s := by
    rw [Rc.toBase_pointOf]
    exact objEquiv_schemePt s
  have hsc : Rc.toSource.app b (Rc.pointOf cP) = g ≫ ιF := by
    rw [Rc.toSource_pointOf]
    exact objEquiv_schemePt (g ≫ ιF)
  refine ⟨Rc.pointOf cP, ?_, hbc⟩
  apply hFibExt
  · have h1 : G.app b (Rc.pointOf cP) ≫ ιF = Rc.toSource.app b (Rc.pointOf cP) :=
      congrArg (fun m => m.app b (Rc.pointOf cP)) hGfst
    exact h1.trans hsc
  · have h2 : G.app b (Rc.pointOf cP) ≫ toSpec =
        R.toBase.app b (τ.app b (Rc.toBase.app b (Rc.pointOf cP))) :=
      congrArg (fun m => m.app b (Rc.pointOf cP)) hGsnd
    rw [h2, hbc, ← hgs, hbaseP]

/-- The generic comparison: in the abstract setting of two space representations `Rc` and
`R` over a discrete presheaf target, with a fully faithful inclusion `incl` into a stack `S`
with groupoid fibres, the lift `Ψ` of a scheme `Fib` to the 2-fibre product of `R` with its
two projection identifications, the induced map `p` to `R.space` (relatively representable),
and a map `G` from `Rc.space` to the functor of points of `Fib` with prescribed projections,
where morphisms to `Fib` are determined by their composites with `ιF` and `toSpec`: the
representing space of `Rc` is isomorphic, over `T`, to the functor of points of the scheme
representing the base change of `p` along `τ`. The comparison map is induced by `G` and the
second projection of `Rc`; it is injective on points since points of `Rc` are determined by
their two projections, and surjective since every point of the base change is hit. -/
theorem atlasPullbackIsoOfLift {X₁ U T Sspec Fib : Scheme.{u}}
    (ιF : Fib ⟶ X₁) (toSpec : Fib ⟶ Sspec)
    {W S : SchPseudofunctor.{u}} {Dp : Scheme.{u}ᵒᵖ ⥤ Type u}
    {i₁ : X₁ ⟶ U}
    {CA : (schemeStack X₁).toSchPseudofunctor.StrongTrans W}
    {α : (schemeStack T).toSchPseudofunctor.StrongTrans W}
    (Rc : SpaceRep CA α)
    {a : (schemeStack U).toSchPseudofunctor.StrongTrans W}
    (hCApt : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ X₁),
      ((CA.app ⟨b⟩).toFunctor.obj (schemePt w)) =
        ((a.app ⟨b⟩).toFunctor.obj (schemePt (w ≫ i₁))))
    {incl : W.StrongTrans S}
    (hff : ∀ b : Scheme.{u}ᵒᵖ, (incl.app ⟨b⟩).toFunctor.FullyFaithful)
    (hS : IsGroupoidValued S)
    {H : S.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} Dp)}
    {tκ : (schemeStack Sspec).toSchPseudofunctor.StrongTrans
      (Pseudofunctor.ofPresheaf.{u + 1} Dp)}
    (R : SpaceRep H tκ)
    {τ : yoneda.obj T ⟶ R.space}
    {τStr : (schemeStack T).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} H tκ)}
    (hτStr : τStr = (HodgeAtoms.Stack.ofPresheafHom τ).vcomp
      R.bicategoricalEquivalence.hom)
    (hαIncl : α.vcomp incl =
      τStr.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ))
    {Ψ : (schemeStack Fib).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} H tκ)}
    (eFst : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} H tκ ≅
      (HodgeAtoms.schemeStackMap (ιF ≫ i₁)).vcomp (a.vcomp incl)))
    (eSnd : Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} H tκ ≅
      HodgeAtoms.schemeStackMap toSpec))
    {p : yoneda.obj Fib ⟶ R.space}
    (hp : p = homOfStrongTrans (Ψ.vcomp R.bicategoricalEquivalence.inv))
    (hrp : yoneda.relativelyRepresentable p)
    {G : Rc.space ⟶ yoneda.obj Fib}
    (hGfst : G ≫ yoneda.map ιF = Rc.toSource)
    (hGsnd : G ≫ yoneda.map toSpec = Rc.toBase ≫ τ ≫ R.toBase)
    (hFibExt : ∀ {Z : Scheme.{u}} (g g' : Z ⟶ Fib), g ≫ ιF = g' ≫ ιF →
      g ≫ toSpec = g' ≫ toSpec → g = g') :
    ∃ Φ : Rc.space ≅ yoneda.obj (hrp.pullback τ),
      Φ.hom ≫ yoneda.map (hrp.snd τ) = Rc.toBase := by
  classical
  have hB : G ≫ p = Rc.toBase ≫ τ :=
    atlasPullbackCompPEq ιF toSpec Rc hCApt hτStr hαIncl eFst eSnd hp hGfst hGsnd
  have hpb : IsPullback (yoneda.map (hrp.fst' τ)) (yoneda.map (hrp.snd τ)) p τ :=
    hrp.isPullback' τ
  set Φhom : Rc.space ⟶ yoneda.obj (hrp.pullback τ) :=
    hpb.lift G Rc.toBase hB with hΦhomdef
  have hΦfst : Φhom ≫ yoneda.map (hrp.fst' τ) = G := hpb.lift_fst _ _ _
  have hΦsnd : Φhom ≫ yoneda.map (hrp.snd τ) = Rc.toBase := hpb.lift_snd _ _ _
  have hIso : ∀ b : Scheme.{u}ᵒᵖ, IsIso (Φhom.app b) := by
    intro b
    have hs : ∀ c, Rc.toBase.app b c = Φhom.app b c ≫ hrp.snd τ := fun c => by
      rw [← hΦsnd]
      rfl
    have hg : ∀ c, G.app b c = Φhom.app b c ≫ hrp.fst' τ := fun c => by
      rw [← hΦfst]
      rfl
    have hsrc : ∀ c, Rc.toSource.app b c = G.app b c ≫ ιF :=
      fun c => by
        rw [← hGfst]
        rfl
    rw [isIso_iff_bijective]
    constructor
    · intro c c' hcc
      exact atlasPullbackPointExt Rc hff hS R hαIncl
        ((hsrc c).trans ((congrArg (· ≫ ιF)
          ((hg c).trans ((congrArg (· ≫ hrp.fst' τ) hcc).trans (hg c').symm))).trans
          (hsrc c').symm))
        ((hs c).trans ((congrArg (· ≫ hrp.snd τ) hcc).trans (hs c').symm))
    · intro e
      have hgs : p.app b (e ≫ hrp.fst' τ) = τ.app b (e ≫ hrp.snd τ) :=
        congrArg (fun m => m.app b e) hpb.w
      obtain ⟨c, hc1, hc2⟩ := atlasPullbackPointExists ιF toSpec Rc hCApt hff hτStr hαIncl
        eFst eSnd hp hGfst hGsnd hFibExt (e ≫ hrp.fst' τ) (e ≫ hrp.snd τ) hgs
      refine ⟨c, hrp.hom_ext' ?_ ?_⟩
      · exact (hg c).symm.trans hc1
      · exact (hs c).symm.trans hc2
  have : IsIso Φhom := NatIso.isIso_of_isIso_app Φhom
  exact ⟨asIso Φhom, hΦsnd⟩

/-- The representing algebraic space of the restricted atlas `X₁ →` normalization
source, pulled back along the first projection of a test map `τ` to `R.space`, is
isomorphic (over the test scheme) to the scheme representing the base change of
the atlas map `p`: a point of the former is a point of `X₁` together with a test
point and an isomorphism in the source stack; the isomorphism makes the two
composites to `M₂` agree; the Cartesian square gives the composite of the
`X₁` point to `M₂` through `B`, and since `jB` is a monomorphism the
`B`-coordinate of the `X₁` point equals the prescribed composite through the generic point,
so the `X₁` point lands over the generic point and gives a point of the
generic fibre (the isomorphism is unique because the 2-fibre product is
represented by the algebraic space `R.space`, hence has discrete fibres);
conversely a point of the base-change scheme
gives such an `X₁` point and the isomorphism is read off from the equality of
the two points in `R.space`. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.generic_fibre_atlas.atlas_map.pullback_iso_etale"]
theorem normalizationGenericFibre_atlas_genericFibre_atlas_map_pullback_iso_etale
    {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B] (hjB_mono : Mono jB)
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
    (Rc : SpaceRep ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a) α₁') :
    ∃ Φ : Rc.space ≅ yoneda.obj (hrp.pullback τ),
      Φ.hom ≫ yoneda.map (hrp.snd τ) = Rc.toBase := by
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
  let tκ : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
  let CA : (schemeStack X₁).toSchPseudofunctor.StrongTrans
      νM₁.sourceWhole.W.toStack.toSchPseudofunctor :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a
  have htκhom : homOfStrongTrans tκ =
      yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB := by
    ext S y
    rfl
  have eCA :=
    (CategoryTheory.Pseudofunctor.StrongTrans.associator
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)).vcomp a) incl H).trans
    ((CategoryTheory.Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)) a (incl.vcomp H)).trans
    ((CategoryTheory.Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁))
      (CategoryTheory.Pseudofunctor.StrongTrans.associator a incl H).symm).trans
    (CategoryTheory.Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁))
      (CategoryTheory.Pseudofunctor.StrongTrans.associator (a.vcomp incl)
        (show νM₁.source.X.toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor from iν.left)
        gStack.left).symm)))
  have hCAinclH : homOfStrongTrans ((CA.vcomp incl).vcomp H) =
      yoneda.map i₁ ≫ φ := by
    have h2 := homOfStrongTrans_functorial.2.2 eCA
    have h3 := homOfStrongTrans_functorial.2.1
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁))
      (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left).vcomp
        gStack.left)
    have hofI1 : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i₁)) =
        yoneda.map i₁ := by
      ext S y
      rfl
    rw [hofI1, ← hφ] at h3
    exact h2.trans h3
  have hA : Rc.toSource ≫ yoneda.map f₁ =
      (Rc.toBase ≫ τ ≫ R.toBase) ≫
        yoneda.map (B.fromSpecResidueField (genericPoint B)) :=
    atlasPullbackBCoordEq (B.fromSpecResidueField (genericPoint B)) Rc
      hτStr hα₁' hjB_mono hsq hCAinclH htκhom
  have hfib : IsPullback (yoneda.map (f₁.fiberι (genericPoint B)))
      (yoneda.map (f₁.fiberToSpecResidueField (genericPoint B)))
      (yoneda.map f₁) (yoneda.map (B.fromSpecResidueField (genericPoint B))) :=
    Functor.map_isPullback yoneda
      (IsPullback.of_hasPullback f₁ (B.fromSpecResidueField (genericPoint B)))
  set G : Rc.space ⟶ yoneda.obj (f₁.fiber (genericPoint B)) :=
    hfib.lift Rc.toSource (Rc.toBase ≫ τ ≫ R.toBase) hA with hGdef
  have hGfst : G ≫ yoneda.map (f₁.fiberι (genericPoint B)) = Rc.toSource :=
    hfib.lift_fst _ _ _
  have hGsnd : G ≫ yoneda.map (f₁.fiberToSpecResidueField (genericPoint B)) =
      Rc.toBase ≫ τ ≫ R.toBase :=
    hfib.lift_snd _ _ _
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
  have hCApt : ∀ {b : Scheme.{u}ᵒᵖ} (w : b.unop ⟶ X₁),
      ((CA.app ⟨b⟩).toFunctor.obj (schemePt w)) =
        ((a.app ⟨b⟩).toFunctor.obj (schemePt (w ≫ i₁))) := by
    intro b w
    simp only [hpt_eq]
    rfl
  have hB : G ≫ p = Rc.toBase ≫ τ :=
    atlasPullbackCompPEq (f₁.fiberι (genericPoint B))
      (f₁.fiberToSpecResidueField (genericPoint B)) Rc hCApt hτStr hα₁'
      eFst eSnd hp hGfst hGsnd
  have hpb : IsPullback (yoneda.map (hrp.fst' τ)) (yoneda.map (hrp.snd τ)) p τ :=
    hrp.isPullback' τ
  set Φhom : Rc.space ⟶ yoneda.obj (hrp.pullback τ) :=
    hpb.lift G Rc.toBase hB with hΦhomdef
  have hΦfst : Φhom ≫ yoneda.map (hrp.fst' τ) = G := hpb.lift_fst _ _ _
  have hΦsnd : Φhom ≫ yoneda.map (hrp.snd τ) = Rc.toBase := hpb.lift_snd _ _ _
  have hfibS : IsPullback (f₁.fiberι (genericPoint B))
      (f₁.fiberToSpecResidueField (genericPoint B))
      f₁ (B.fromSpecResidueField (genericPoint B)) :=
    IsPullback.of_hasPullback f₁ (B.fromSpecResidueField (genericPoint B))
  have hS : IsGroupoidValued νM₁.source.X.toSchPseudofunctor :=
    fun T' => νM₁.source.X.isGroupoid T'
  have hff := closedSubstack_inclusionOver_fullyFaithful νM₁.source νM₁.sourceWhole.W
  have hIso : ∀ b : Scheme.{u}ᵒᵖ, IsIso (Φhom.app b) := by
    intro b
    have hs : ∀ c, Rc.toBase.app b c = Φhom.app b c ≫ hrp.snd τ := fun c => by
      rw [← hΦsnd]
      rfl
    have hg : ∀ c, G.app b c = Φhom.app b c ≫ hrp.fst' τ := fun c => by
      rw [← hΦfst]
      rfl
    have hsrc : ∀ c, Rc.toSource.app b c = G.app b c ≫ f₁.fiberι (genericPoint B) :=
      fun c => by
        rw [← hGfst]
        rfl
    rw [isIso_iff_bijective]
    constructor
    · intro c c' hcc
      exact atlasPullbackPointExt Rc hff hS R hα₁'
        ((hsrc c).trans ((congrArg (· ≫ f₁.fiberι (genericPoint B))
          ((hg c).trans ((congrArg (· ≫ hrp.fst' τ) hcc).trans (hg c').symm))).trans
          (hsrc c').symm))
        ((hs c).trans ((congrArg (· ≫ hrp.snd τ) hcc).trans (hs c').symm))
    · intro e
      have hgs : p.app b (e ≫ hrp.fst' τ) = τ.app b (e ≫ hrp.snd τ) :=
        congrArg (fun m => m.app b e) hpb.w
      obtain ⟨c, hc1, hc2⟩ := atlasPullbackPointExists (f₁.fiberι (genericPoint B))
        (f₁.fiberToSpecResidueField (genericPoint B)) Rc hCApt hff hτStr hα₁'
        eFst eSnd hp hGfst hGsnd (fun g g' h1 h2 => hfibS.hom_ext h1 h2)
        (e ≫ hrp.fst' τ) (e ≫ hrp.snd τ) hgs
      refine ⟨c, hrp.hom_ext' ?_ ?_⟩
      · exact (hg c).symm.trans hc1
      · exact (hs c).symm.trans hc2
  have : IsIso Φhom := NatIso.isIso_of_isIso_app Φhom
  exact ⟨asIso Φhom, hΦsnd⟩

end HodgeAtoms.Stack

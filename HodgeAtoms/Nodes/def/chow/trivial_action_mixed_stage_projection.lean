module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientSquare
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.def.stack_layer.coherent_action_restriction_public.restrictGroupHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.prestack_cocone_descend_hom
import HodgeAtoms.Nodes.«def».stack_layer.prestack_cocone_nat_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_of_etale_on_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_localization_stratification_flat_pure_base_change
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_self_pullback_smooth
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import StacksFrontier.AlgebraicGeometry.Variety.AffineSpaceDimension

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] (r : ℕ)

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- For the trivial action of the split torus of rank `r` on an fppf stack `F` over a field,
the projection from the mixed space of an Edidin–Graham stable pair along `[F/T] → BT` to `F`:
the projection of the mixed space to the action quotient `[F/T]`, followed by the projection
`[F/T] → F`. -/
def trivialActionMixedProjection (F : FppfSliceStack (Spec (CommRingCat.of k))) {v d : ℤ}
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    (a : EdidinGrahamStablePair (K := k) r v d) :
    StackOver.Hom (a.mixed (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)))
      (StackOver.ofSlice F.val F.property.1 F.property.2) :=
  CategoryStruct.comp (obj := Over (schemeStack (Spec (CommRingCat.of k))))
    (a.toQuotient (stackActionQuotientForget Tgrp F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)))
    (trivialActionQuotientProjection Tgrp F desc hdesc)

private lemma schemeStackStrongTrans_eq_schemeStackMap {U Z : Scheme.{u}}
    (s : (schemeStack U).toSchPseudofunctor.StrongTrans
      (schemeStack Z).toSchPseudofunctor) :
    s = schemeStackMap (yoneda.preimage (homOfStrongTrans s)) := by
  apply strongTrans_eq_of_pt
  intro T x
  have h : (homOfStrongTrans s).app (op T) x.down.as =
      x.down.as ≫ yoneda.preimage (homOfStrongTrans s) := by
    conv_lhs => rw [← yoneda.map_preimage (homOfStrongTrans s)]
    rfl
  show (homOfStrongTrans s).app (op T) x.down.as =
    x.down.as ≫ yoneda.preimage (homOfStrongTrans s)
  exact h

attribute [local instance] CategoryTheory.uliftCategory

private lemma schemeStackMap_comp_eq_of_comparison {X Y T U : Scheme.{u}}
    {φ : X ⟶ Y} {τ : T ⟶ Y}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap φ) (schemeStackMap τ)))
    (einv : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap φ)
        (schemeStackMap τ)).StrongTrans
      (schemeStack (pullback φ τ)).toSchPseudofunctor)
    (ehom : (schemeStack (pullback φ τ)).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap φ) (schemeStackMap τ)))
    (hcounit : @CategoryTheory.Iso _ Pseudofunctor.StrongTrans.homCategory
      (einv.vcomp ehom) (𝟙 _))
    (eq : @CategoryTheory.Iso (Pseudofunctor.StrongTrans (schemeStack (pullback φ τ)).toSchPseudofunctor (schemeStack T).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      (ehom.vcomp (TauCeti.Stack.twoFiberProduct.snd (schemeStackMap φ) (schemeStackMap τ)))
      (schemeStackMap (pullback.snd φ τ))) :
    yoneda.preimage (homOfStrongTrans (p.vcomp
      (TauCeti.Stack.twoFiberProduct.snd (schemeStackMap φ) (schemeStackMap τ)))) =
    yoneda.preimage (homOfStrongTrans (p.vcomp einv)) ≫ pullback.snd φ τ := by
  apply yoneda.map_injective
  rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage]
  letI : Category ((schemeStack (pullback φ τ)).toSchPseudofunctor.StrongTrans
      (schemeStack T).toSchPseudofunctor) :=
    Bicategory.homCategory (schemeStack (pullback φ τ)).toSchPseudofunctor
      (schemeStack T).toSchPseudofunctor
  letI : Category ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap φ)
        (schemeStackMap τ)).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap φ) (schemeStackMap τ))) :=
    Bicategory.homCategory
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap φ) (schemeStackMap τ))
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (schemeStackMap φ) (schemeStackMap τ))
  ext b β
  set y := (p.app ⟨b⟩).toFunctor.obj ⟨⟨β⟩⟩ with hy
  set z₁ := (einv.app ⟨b⟩).toFunctor.obj y with hz₁
  have e3 : z₁.down.as = (homOfStrongTrans (p.vcomp einv)).app b β := rfl
  have e2 : ((ehom.app ⟨b⟩).toFunctor.obj z₁).snd.down.as =
      z₁.down.as ≫ pullback.snd φ τ :=
    Pseudofunctor.ofPresheaf.eq_of_hom ((CategoryTheory.Pseudofunctor.StrongTrans.Hom.as
      eq.hom).app ⟨b⟩ |>.toNatTrans.app z₁)
  have e1 : (((einv.vcomp ehom).app ⟨b⟩).toFunctor.obj y).snd.down.as = y.snd.down.as :=
    Pseudofunctor.ofPresheaf.eq_of_hom
      ((CategoryTheory.Pseudofunctor.StrongTrans.Hom.as hcounit.hom).app ⟨b⟩ |>.toNatTrans.app
        y).snd
  exact e1.symm.trans (e2.trans (congrArg (· ≫ pullback.snd φ τ) e3))

theorem schemeStackMap_isFlatMorphismDMStacks {X Y : Scheme.{u}} {φ : X ⟶ Y}
    [Flat φ] : IsFlatMorphismDMStacks (schemeStackMap φ) := by
  intro T t U p hpE hpS
  obtain ⟨τ, ht⟩ := (⟨yoneda.preimage (homOfStrongTrans t),
    schemeStackStrongTrans_eq_schemeStackMap t⟩ :
    ∃ τ : T ⟶ Y, t = schemeStackMap τ)
  subst ht
  let Z : Scheme.{u} := pullback φ τ
  obtain ⟨e, _ep, eq, _hcell⟩ := schemeStackCartesianComparison φ τ
    (pullback.snd φ τ) (pullback.fst φ τ) (IsPullback.of_hasPullback φ τ)
  let p₁ : (schemeStack U).toSchPseudofunctor.StrongTrans
      (schemeStack Z).toSchPseudofunctor := p.vcomp e.inv
  let α : U ⟶ Z := yoneda.preimage (homOfStrongTrans p₁)
  have hα : p₁ = schemeStackMap α := schemeStackStrongTrans_eq_schemeStackMap p₁
  have hp₁E : IsRepresentableWith (HoldsViaSome @Etale) p₁ := by
    have hiff := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
      e.symm p).mp hpE
    exact hiff
  have hαE : Etale α := etale_of_isRepresentableWith_etale_schemeStackMap α (hα ▸ hp₁E)
  have hcomp : yoneda.preimage (homOfStrongTrans
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap φ)
          (schemeStackMap τ)))) = α ≫ pullback.snd φ τ :=
    schemeStackMap_comp_eq_of_comparison p e.inv e.hom e.counit eq
  rw [hcomp]
  infer_instance

theorem schemeStackMap_isPureRelativeDimensionDMStacks {X Y : Scheme.{u}}
    {φ : X ⟶ Y} [LocallyOfFiniteType φ] {n : ℕ} [PureRelativeDimension n φ] :
    IsPureRelativeDimensionDMStacks (schemeStackMap φ) n := by
  intro T t
  obtain ⟨τ, ht⟩ := (⟨yoneda.preimage (homOfStrongTrans t),
    schemeStackStrongTrans_eq_schemeStackMap t⟩ :
    ∃ τ : T ⟶ Y, t = schemeStackMap τ)
  subst ht
  let Z : Scheme.{u} := pullback φ τ
  obtain ⟨e, _ep, eq, _hcell⟩ := schemeStackCartesianComparison φ τ
    (pullback.snd φ τ) (pullback.fst φ τ) (IsPullback.of_hasPullback φ τ)
  refine ⟨⟨Z, e.hom, ?_, ?_⟩, ?_⟩
  · exact IsRepresentableWith.of_fiberwiseEquiv e.hom (by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro W
      exact e.isEquivalence_hom_app ⟨op W⟩) _
      (fun S => ⟨⟨S, 𝟙 _, EtaleAtlas.of_isIso _⟩, by
        simpa using (inferInstance : Etale (𝟙 S))⟩)
  · exact IsRepresentableWith.of_fiberwiseEquiv e.hom (by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro W
      exact e.isEquivalence_hom_app ⟨op W⟩) _
      (fun S => ⟨⟨S, 𝟙 _, EtaleAtlas.of_isIso _⟩, by
        simpa using (inferInstance : Surjective (𝟙 S))⟩)
  · intro U p hpE hpS
    let p₁ : (schemeStack U).toSchPseudofunctor.StrongTrans
        (schemeStack Z).toSchPseudofunctor := p.vcomp e.inv
    let α : U ⟶ Z := yoneda.preimage (homOfStrongTrans p₁)
    have hα : p₁ = schemeStackMap α := schemeStackStrongTrans_eq_schemeStackMap p₁
    have hp₁E : IsRepresentableWith (HoldsViaSome @Etale) p₁ := by
      have hiff := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale)
        e.symm p).mp hpE
      exact hiff
    have hαE : Etale α := etale_of_isRepresentableWith_etale_schemeStackMap α (hα ▸ hp₁E)
    have hcomp : yoneda.preimage (homOfStrongTrans
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap φ)
            (schemeStackMap τ)))) = α ≫ pullback.snd φ τ :=
      schemeStackMap_comp_eq_of_comparison p e.inv e.hom e.counit eq
    rw [hcomp]
    exact pureRelativeDimension_comp_of_flat α (pullback.snd φ τ) 0 n
      inferInstance inferInstance inferInstance inferInstance inferInstance

private lemma splitTorusRing_isStandardSmooth : ∀ (n : ℕ),
    Algebra.IsStandardSmoothOfRelativeDimension n k
      (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin n) →₀ ℤ))) := by
  intro n
  induction n with
  | zero =>
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 0
      (MonoidAlgebra.uniqueAlgEquiv (R := k) (A := k) (M := Multiplicative (ULift.{u, 0} (Fin 0) →₀ ℤ))).symm
  | succ n ih =>
    have hL : Algebra.IsStandardSmoothOfRelativeDimension 1 k (LaurentPolynomial k) := by
      have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 k (Polynomial k) := by
        have hp : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card (ULift.{u, 0} (Fin 1))) k
            (MvPolynomial (ULift.{u, 0} (Fin 1)) k) :=
          Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial k _
        rw [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin] at hp
        exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
          (MvPolynomial.uniqueAlgEquiv k (ULift.{u, 0} (Fin 1)))
      let : IsScalarTower k (Polynomial k) (LaurentPolynomial k) :=
        IsScalarTower.of_algebraMap_eq fun x => by
          simp [LaurentPolynomial.algebraMap_apply]
      have h0 : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial k)
          (LaurentPolynomial k) :=
        Algebra.IsStandardSmoothOfRelativeDimension.localization_away Polynomial.X
      haveI := h1
      exact Algebra.IsStandardSmoothOfRelativeDimension.trans 1 0 k (Polynomial k)
        (LaurentPolynomial k)
    haveI := ih
    haveI := hL
    haveI hL' : Algebra.IsStandardSmoothOfRelativeDimension 1 k
        (MonoidAlgebra k (Multiplicative ℤ)) := Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1 (AddMonoidAlgebra.toMultiplicativeAlgEquiv k k ℤ)
    haveI htens : Algebra.IsStandardSmoothOfRelativeDimension (n + 1) k
        (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin n) →₀ ℤ)) ⊗[k]
          MonoidAlgebra k (Multiplicative ℤ)) := by
      have h := Algebra.IsStandardSmoothOfRelativeDimension.trans n 1 k
        (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin n) →₀ ℤ)))
        (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin n) →₀ ℤ)) ⊗[k]
          MonoidAlgebra k (Multiplicative ℤ))
      rwa [Nat.add_comm 1 n] at h
    let eIdx : ULift.{u, 0} (Fin (n + 1)) ≃ ULift.{u, 0} (Fin n) ⊕ PUnit.{u + 1} :=
      (Equiv.ulift.trans (finSuccEquiv n)).trans
        ((Equiv.optionEquivSumPUnit (Fin n)).trans
          (Equiv.sumCongr Equiv.ulift.symm (Equiv.refl _)))
    let eUnit : (PUnit.{u + 1} →₀ ℤ) ≃+ ℤ :=
      { toFun := fun f => f PUnit.unit
        invFun := fun m => Finsupp.single PUnit.unit m
        left_inv := by
          intro f
          ext x
          cases x
          exact Finsupp.single_eq_same
        right_inv := by
          intro m
          simp
        map_add' := by
          intro f g
          simp [Finsupp.add_apply] }
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n + 1)
      (((((MonoidAlgebra.domCongr k k
        (Finsupp.domCongr eIdx).toMultiplicative).trans
      (MonoidAlgebra.domCongr k k
        Finsupp.sumFinsuppAddEquivProdFinsupp.toMultiplicative)).trans
      (MonoidAlgebra.domCongr k k
        (MulEquiv.prodMultiplicative _ _))).trans
      (MonoidAlgebra.domCongr k k
        (MulEquiv.prodCongr (MulEquiv.refl _) eUnit.toMultiplicative))).trans
      ((TauCeti.MonoidAlgebra.prodTensorBialgEquiv k).toAlgEquiv)).symm

private lemma splitTorusGroup_smoothOfRelativeDimension :
    SmoothOfRelativeDimension r (Grp.X Tgrp).hom := by
  have hcoord : Algebra.IsStandardSmoothOfRelativeDimension r k
      (MonoidAlgebra k (Multiplicative (ULift.{u, 0} (Fin r) →₀ ℤ))) :=
    splitTorusRing_isStandardSmooth r
  unfold TauCeti.SplitTorus.groupScheme
  rw [TauCeti.DiagonalizableGroup.groupScheme_def k
    (TauCeti.SplitTorus.characterGroup (ULift.{u, 0} (Fin r)))]
  rw [TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff (P := @SmoothOfRelativeDimension r) k
    (TauCeti.DiagonalizableGroup.coordinateRing k
      (TauCeti.SplitTorus.characterGroup (ULift.{u, 0} (Fin r)))).obj]
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension r)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  rw [CommRingCat.hom_ofHom, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact hcoord

open CartesianMonoidalCategory in
private lemma fppfTorsor_smoothOfRelativeDimension {S : Scheme.{u}} {G T E : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ T) [IsFppfGTorsor (G := G) π] {d : ℕ}
    [SmoothOfRelativeDimension d G.hom] : SmoothOfRelativeDimension d π.left := by
  haveI : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension d) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension d)
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d))
  haveI : MorphismProperty.DescendsAlong (@SmoothOfRelativeDimension d)
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
  have hsm : SmoothOfRelativeDimension d (pullback.snd π.left π.left) := by
    have hπ : γ[G, E] ≫ π = snd G E ≫ π := IsFppfGTorsor.actOver
    haveI : IsIso (fppfTorsorMap π hπ) := IsFppfGTorsor.isTorsorIso
    have h2 := fppfTorsorMap_snd π hπ
    have heq : pullback.snd π.left π.left =
        inv (fppfTorsorMap π hπ) ≫ (snd G E).left := by
      rw [← h2]
      simp
    haveI : SmoothOfRelativeDimension d (pullback.snd G.hom E.hom) := inferInstance
    haveI : SmoothOfRelativeDimension d (snd G E).left := by
      have h : (snd G E).left = pullback.snd G.hom E.hom := rfl
      rw [h]
      infer_instance
    haveI : IsOpenImmersion (inv (fppfTorsorMap π hπ)) := inferInstance
    haveI : SmoothOfRelativeDimension 0 (inv (fppfTorsorMap π hπ)) := inferInstance
    rw [heq]
    simpa using (inferInstance : SmoothOfRelativeDimension (0 + d)
      (inv (fppfTorsorMap π hπ) ≫ (snd G E).left))
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @SmoothOfRelativeDimension d)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := π.left) (g := π.left) ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hsm

private lemma pair_openTorsor_isEmpty_of_dimension_lt {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (h : a.pair.dimension < r) :
    IsEmpty ↥(@QuotientStackObj.E _ _ _ _ _ a.pair.action a.pair.openTorsor).left := by
  letI := a.pair.action
  haveI : SmoothOfRelativeDimension r (Grp.X Tgrp).hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
  have hπsm : SmoothOfRelativeDimension r a.pair.openTorsor.π.left :=
    fppfTorsor_smoothOfRelativeDimension (G := Grp.X Tgrp) (d := r) a.pair.openTorsor.π
  haveI : PureRelativeDimension r a.pair.openTorsor.π.left :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      a.pair.openTorsor.π.left).mp hπsm |>.2
  refine ⟨fun u => ?_⟩
  have hFpure : TauCeti.IsPureDimensional r
      ↥(a.pair.openTorsor.π.left.fiber (a.pair.openTorsor.π.left.base u)) :=
    (a.pair.openTorsor.π.left.fiberHomeo _).isPureDimensional_iff.mpr
      (PureRelativeDimension.isPureDimensional_preimage _)
  have hpt : Nonempty
      ↥(a.pair.openTorsor.π.left.fiber (a.pair.openTorsor.π.left.base u)) :=
    ⟨(a.pair.openTorsor.π.left.fiberHomeo _).symm ⟨u, rfl⟩⟩
  obtain ⟨pt⟩ := hpt
  have hdimC : topologicalKrullDim (irreducibleComponent pt) =
      (r : WithBot ℕ∞) :=
    TauCeti.isPureDimensional_iff.mp hFpure _ (irreducibleComponent_mem_irreducibleComponents pt)
  have hrle : (r : WithBot ℕ∞) ≤
      topologicalKrullDim
        ↥(a.pair.openTorsor.π.left.fiber (a.pair.openTorsor.π.left.base u)) := by
    rw [← hdimC]
    exact topologicalKrullDim_subspace_le _ _
  have hle : topologicalKrullDim
        ↥(a.pair.openTorsor.π.left.fiber (a.pair.openTorsor.π.left.base u)) ≤
      (a.pair.dimension : WithBot ℕ∞) := by
    haveI := a.pair.isOpen
    have hpre : IsPreimmersion
        ((a.pair.openTorsor.π.left.fiberι (a.pair.openTorsor.π.left.base u)) ≫ a.pair.openTorsor.eps.left) :=
      inferInstance
    have h2 := topologicalKrullDim_range_of_isPreimmersion
      ((a.pair.openTorsor.π.left.fiberι (a.pair.openTorsor.π.left.base u)) ≫ a.pair.openTorsor.eps.left)
    have h1 : topologicalKrullDim
          (Set.range ((a.pair.openTorsor.π.left.fiberι (a.pair.openTorsor.π.left.base u)) ≫ a.pair.openTorsor.eps.left)) ≤
        topologicalKrullDim (AffineSpace (ULift.{u} (Fin a.pair.dimension))
          (Spec (CommRingCat.of k))) :=
      topologicalKrullDim_subspace_le _ _
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_affineSpace_fin] at h1
    exact h2.symm.le.trans h1
  exact (Nat.not_le.mpr h) (by exact_mod_cast hrle.trans hle)


private lemma pair_quotient_smoothOfRelativeDimension {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    SmoothOfRelativeDimension (a.pair.dimension - r) a.pair.quotient.hom := by
  letI := a.pair.action
  have hπsm : SmoothOfRelativeDimension r a.pair.openTorsor.π.left := by
    letI := a.pair.action
    haveI : SmoothOfRelativeDimension r (Grp.X Tgrp).hom :=
      splitTorusGroup_smoothOfRelativeDimension (k := k) (r := r)
    exact fppfTorsor_smoothOfRelativeDimension (G := Grp.X Tgrp) (d := r)
      a.pair.openTorsor.π
  have hUsm : SmoothOfRelativeDimension a.pair.dimension
      (a.pair.openTorsor.π.left ≫ a.pair.quotient.hom) := by
    letI := a.pair.action
    haveI := a.pair.isOpen
    haveI : SmoothOfRelativeDimension a.pair.dimension
        (AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of k)) ↘
          Spec (CommRingCat.of k)) :=
      AffineSpace.smoothOfRelativeDimension_fin _
    have h2 : a.pair.openTorsor.π.left ≫ a.pair.quotient.hom =
        a.pair.openTorsor.eps.left ≫
          (AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of k)) ↘
            Spec (CommRingCat.of k)) := by
      exact a.pair.openTorsor.π.w.trans a.pair.openTorsor.eps.w.symm
    haveI : SmoothOfRelativeDimension 0 a.pair.openTorsor.eps.left := inferInstance
    rw [h2]
    have hcomp : SmoothOfRelativeDimension (0 + a.pair.dimension)
        (a.pair.openTorsor.eps.left ≫
          (AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of k)) ↘
            Spec (CommRingCat.of k))) :=
      smoothOfRelativeDimension_comp 0 a.pair.dimension a.pair.openTorsor.eps.left (AffineSpace (ULift.{u} (Fin a.pair.dimension)) (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
    convert hcomp using 2
    exact (Nat.zero_add _).symm
  haveI : LocallyOfFinitePresentation a.pair.quotient.hom := by
    haveI := a.pair.finiteType
    infer_instance
  have hBsm : SmoothOfRelativeDimension (a.pair.dimension - r)
      a.pair.quotient.hom := by
    by_cases hr : r ≤ a.pair.dimension
    · haveI : SmoothOfRelativeDimension (r + (a.pair.dimension - r))
          (a.pair.openTorsor.π.left ≫ a.pair.quotient.hom) :=
        (Nat.add_sub_cancel' hr).symm ▸ hUsm
      exact SmoothOfRelativeDimension.of_comp_surjective (m := r)
        (n := a.pair.dimension - r) a.pair.openTorsor.π.left a.pair.quotient.hom
    · have hlt : a.pair.dimension < r := Nat.lt_of_not_le hr
      have hemptyU := pair_openTorsor_isEmpty_of_dimension_lt (r := r) a hlt
      have hemptyB : IsEmpty ↥a.pair.quotient.left := by
        refine ⟨fun b => ?_⟩
        have hsurj : Surjective a.pair.openTorsor.π.left :=
          a.pair.openTorsor.isTorsor.isSurjective
        obtain ⟨u, _hu⟩ := hsurj.surj b
        exact (hemptyU.false u).elim
      exact ⟨fun x => (hemptyB.false x).elim⟩
  exact hBsm

set_option backward.isDefEq.respectTransparency false in
private lemma mixedSquare_apex (F : FppfSliceStack (Spec (CommRingCat.of k)))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    (stackTwoFibreProductCartesianSquare
      (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left
      a.classifying.left).apex =
    (a.mixed (stackActionQuotientForget Tgrp F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).X.toSchPseudofunctor := rfl

set_option backward.isDefEq.respectTransparency false in
private lemma mixedSquare_fst (F : FppfSliceStack (Spec (CommRingCat.of k)))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    HEq (stackTwoFibreProductCartesianSquare
      (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left
      a.classifying.left).fst
    (a.toQuotient (stackActionQuotientForget Tgrp F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left := HEq.rfl

set_option backward.isDefEq.respectTransparency false in
private lemma mixedSquare_snd (F : FppfSliceStack (Spec (CommRingCat.of k)))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    HEq (stackTwoFibreProductCartesianSquare
      (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left
      a.classifying.left).snd
    (StackOver.twoFibreProductSnd (stackActionQuotientForget Tgrp F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)) a.classifying).left := HEq.rfl

set_option backward.isDefEq.respectTransparency false in
private theorem trivialActionMixedSquare (F : FppfSliceStack (Spec (CommRingCat.of k)))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    IsTwoCartesian (a.toQuotient (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left
      (StackOver.twoFibreProductSnd (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)) a.classifying).left
      (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left
      a.classifying.left := by
  exact ⟨stackTwoFibreProductCartesianSquare
    (stackActionQuotientForget Tgrp F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)).left a.classifying.left,
    mixedSquare_apex (r := r) F a, mixedSquare_fst (r := r) F a,
    mixedSquare_snd (r := r) F a⟩

private theorem trivialActionMixedStageProjection_cartesian
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    IsTwoCartesian (trivialActionMixedProjection r F hdesc a).left
      (StackOver.twoFibreProductSnd (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)) a.classifying).left
      (StackOver.ofSlice F.val F.property.1 F.property.2).toBase
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map
        a.pair.quotient.hom))).toBase := by
  have hcart := trivialActionQuotientSquare Tgrp F hdesc
  have hmix := trivialActionMixedSquare (r := r) F a
  have htop : (trivialActionMixedProjection r F hdesc a).left =
      (a.toQuotient (stackActionQuotientForget Tgrp F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val))).left.vcomp
        (trivialActionQuotientProjection Tgrp F desc hdesc).left :=
    CategoryTheory.Over.comp_left _ _
  have hbot : a.classifying.left.vcomp
      (quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))).toBase =
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map
        a.pair.quotient.hom))).toBase :=
    a.classifying.w
  exact isTwoCartesian_paste_left
    (top' := (trivialActionMixedProjection r F hdesc a).left)
    (bottom' := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map
      a.pair.quotient.hom))).toBase) hcart hmix htop hbot.symm

/-- For the trivial action of the split torus of rank `r` on a separated finite-type
Deligne–Mumford stack `F` over a field, the mixed space `[F/T] ×_{BT} B` of an Edidin–Graham
stable pair along `q : [F/T] → BT`, with quotient scheme `B` of a free open locus in an
`n`-dimensional representation, is the product `F × B`: the projections to `F` and to `B` form a
2-Cartesian square over `Spec k`. The projection to `F` is flat of pure relative dimension `n - r`
(natural subtraction), and the mixed space has no geometric points when `n < r`. -/
@[blueprint "trivial_action_mixed_stage_projection"]
theorem trivialActionMixedStageProjection (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (_hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) desc)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d) :
    let q := stackActionQuotientForget Tgrp F (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)
    let p := trivialActionMixedProjection r F hdesc a
    let b := StackOver.twoFibreProductSnd q a.classifying
    let B := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))
    IsTwoCartesian p.left b.left (StackOver.ofSlice F.val F.property.1 F.property.2).toBase
        B.toBase ∧
      IsFlatMorphismDMStacks p.left ∧
      IsPureRelativeDimensionDMStacks p.left (a.pair.dimension - r) ∧
      (a.pair.dimension < r → IsEmpty (GeometricPoint (a.mixed q).X)) := by
  letI := a.pair.action
  have hBsm := pair_quotient_smoothOfRelativeDimension (r := r) a
  have hBbase : (StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).toBase =
      schemeStackMap a.pair.quotient.hom := rfl
  haveI : Smooth a.pair.quotient.hom :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      a.pair.quotient.hom).mp hBsm |>.1
  haveI := a.pair.finiteType
  have hBflat : IsFlatMorphismDMStacks (schemeStackMap a.pair.quotient.hom) :=
    schemeStackMap_isFlatMorphismDMStacks
  haveI : PureRelativeDimension (a.pair.dimension - r) a.pair.quotient.hom :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension
      a.pair.quotient.hom).mp hBsm |>.2
  have hBpure : IsPureRelativeDimensionDMStacks (schemeStackMap a.pair.quotient.hom)
      (a.pair.dimension - r) :=
    schemeStackMap_isPureRelativeDimensionDMStacks
  have h1 := trivialActionMixedStageProjection_cartesian (r := r) F hdesc a
  obtain ⟨sqT, hapex, _hfst, hsnd⟩ := isTwoCartesian_swap h1
  have hflatpure := twoCartesianSquare_snd_flat_pure sqT
    (show IsFlatMorphismDMStacks (StackOver.ofAlgSpace (Over.mk
      (AlgSpace.ofScheme.map a.pair.quotient.hom))).toBase from hBbase.symm ▸ hBflat)
    (show IsPureRelativeDimensionDMStacks (StackOver.ofAlgSpace (Over.mk
      (AlgSpace.ofScheme.map a.pair.quotient.hom))).toBase (a.pair.dimension - r) from
      hBbase.symm ▸ hBpure)
  obtain ⟨_, _, _, apexV, _fstV, sndV, _commV, _isEquivV⟩ := sqT
  subst hapex
  have heq : sndV = (trivialActionMixedProjection r F hdesc a).left := eq_of_heq hsnd
  refine ⟨h1, heq ▸ hflatpure.1, heq ▸ hflatpure.2, ?_⟩
  intro hlt
  refine ⟨fun gp => ?_⟩
  let β := ((gp.point.vcomp (StackOver.twoFibreProductSnd
    (stackActionQuotientForget Tgrp F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val)) a.classifying).left).app
    ⟨op (Spec (CommRingCat.of gp.K))⟩).toFunctor.obj
    (show (schemeStack (Spec (CommRingCat.of gp.K))).toSchPseudofunctor.obj
      ⟨op (Spec (CommRingCat.of gp.K))⟩ from ⟨⟨𝟙 _⟩⟩)
  have hsurj : Surjective a.pair.openTorsor.π.left :=
    a.pair.openTorsor.isTorsor.isSurjective
  obtain ⟨u, _hu⟩ := hsurj.surj
    (β.down.as.base (show (Spec (CommRingCat.of gp.K)) from ⟨⊥, inferInstance⟩))
  exact (pair_openTorsor_isEmpty_of_dimension_lt (r := r) a hlt).false u |>.elim

end HodgeAtoms.Stack

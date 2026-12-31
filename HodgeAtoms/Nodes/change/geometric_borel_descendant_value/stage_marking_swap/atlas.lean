module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map


import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.identity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.quasi_inverse

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.unit.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.api
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem mixedSwap_quotient_equiv {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (f : A.action ⟶ A.action) [∀ j, (f.app j).toFunctor.IsEquivalence] :
    (stackActionQuotientMap G X X A A f).left.IsFiberwiseEquiv := by
  obtain ⟨g, ⟨e⟩, ⟨e'⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence f
  obtain ⟨a⟩ := stackActionQuotientMap_comp G X X X A A A f g
  obtain ⟨b⟩ := stackActionQuotientMap_congr G X X A A _ _ e
  obtain ⟨d⟩ := stackActionQuotientMap_id_iso G X A
  obtain ⟨a'⟩ := stackActionQuotientMap_comp G X X X A A A g f
  obtain ⟨b'⟩ := stackActionQuotientMap_congr G X X A A _ _ e'
  obtain ⟨d'⟩ := stackActionQuotientMap_id_iso G X A
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro V
  have h := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (a ≪≫ b ≪≫ d) ⟨Opposite.op V⟩)
  have h' := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (a' ≪≫ b' ≪≫ d') ⟨Opposite.op V⟩)
  exact Functor.IsEquivalence.mk'
    (((stackActionQuotientMap G X X A A g).left.app ⟨Opposite.op V⟩).toFunctor) h.symm h'


theorem mixedSwap_atlas_cancel {U M X Q : StackInGroupoids.{0}}
    (l : U.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (z : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (r : M.toSchPseudofunctor ⟶ M.toSchPseudofunctor) (c : M.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (p : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (j : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (f k : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (q : Q.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (hs : IsTwoCartesian j f q j) (ht : IsTwoCartesian r c c q)
    (hq : StackInGroupoids.Hom.IsFiberwiseEquiv (X := Q) (Y := Q) q) (hk : f ≫ k = 𝟙 _) (hl : l ≫ z = z ≫ r)
    (e : z ≫ c ≅ p ≫ j) : Nonempty (z ≫ c ≅ ((l ≫ p) ≫ k) ≫ j) := by
  have hf := isFiberwiseEquiv_of_isTwoCartesian_bottom (isTwoCartesian_swap hs) hq
  have : ∀ i, (f.app i).toFunctor.IsEquivalence :=
    fun i => (StackInGroupoids.Hom.isFiberwiseEquiv_iff f).mp hf i.as.unop
  obtain ⟨g, -, ⟨eg⟩⟩ := existsStrongTransQuasiInverse_of_app_isEquivalence f
  have ek : k ≅ g := (λ_ k).symm ≪≫ Bicategory.whiskerRightIso eg.symm k ≪≫
    (α_ g f k) ≪≫ Bicategory.whiskerLeftIso g (eqToIso hk) ≪≫ (ρ_ g)
  have ekf : k ≫ f ≅ 𝟙 _ := Bicategory.whiskerRightIso ek f ≪≫ eg
  obtain ⟨u, -⟩ := hs.exists_lift_isEquivalence
  obtain ⟨v, -⟩ := ht.exists_lift_isEquivalence
  have b : (k ≫ j) ≫ q ≅ j :=
    (α_ k j q) ≪≫ Bicategory.whiskerLeftIso k u ≪≫ (α_ k f j).symm ≪≫
      Bicategory.whiskerRightIso ekf j ≪≫ (λ_ j)
  refine cancel_fullyFaithful_iso _ _ q (fun i => ?_) ?_
  · have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff q).mp hq i.as.unop
    exact Functor.FullyFaithful.ofFullyFaithful _
  · exact (α_ z c q) ≪≫ Bicategory.whiskerLeftIso z v.symm ≪≫ (α_ z r c).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso hl.symm) c ≪≫ (α_ l z c) ≪≫
      Bicategory.whiskerLeftIso l e ≪≫ (α_ l p j).symm ≪≫
      Bicategory.whiskerLeftIso (l ≫ p) b.symm ≪≫ (α_ (l ≫ p) (k ≫ j) q).symm ≪≫
      Bicategory.whiskerRightIso (α_ (l ≫ p) k j).symm q

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val)
    (α : A.action ⟶ A.action) (K : F.val ⟶ F.val)

theorem mixedSwap_underlying {B : Scheme.{0}} (G : Grp (Over B))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack B) (C : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) (t : C.action ⟶ D.action) :
    (coherentActionUnderlyingMap G X C Y D t).left = sliceExtensionMap
      (Eq.mp (congrArg₂ (fun U V : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1} => U ⟶ V)
        C.restrict D.restrict) ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft t)) := by
  have cast_eq : ∀ {U V W Z : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (h : U = W) (i : V = Z) (u : U ⟶ V), (show W ⟶ Z from h ▸ i ▸ u) =
        Eq.mp (congrArg₂ (fun M N : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0,1} => M ⟶ N) h i) u := by
    intro U V W Z h i u
    subst W Z
    rfl
  unfold coherentActionUnderlyingMap
  dsimp only
  rw [StackOver.ofSliceMap_left]
  exact congrArg sliceExtensionMap (cast_eq C.restrict D.restrict _)

/-- Pullback of an atlas lift under an equivariant equivalence and inverse reindexing. -/
theorem mixedSwap_atlas
    (hα : ∀ i, (α.app i).toFunctor.IsEquivalence)
    (hK : (show F.val ⟶ F.val from Eq.mp
      (congrArg (fun C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) A.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).vcomp K =
        Pseudofunctor.StrongTrans.id F.val) :
  let q := stackActionQuotientForget T F A
  let r := stackActionMixedQuotientMapAlong T F A a.classifying F A α
  let z₀ := (a.principalProjection q).left
  ∀ (l : (a.principalCover q).X.toSchPseudofunctor ⟶ (a.principalCover q).X.toSchPseudofunctor),
    l.vcomp z₀ = z₀.vcomp r.left →
    ∀ (p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension F.val),
    let c := (a.toQuotient q).left
    let j := (stackActionQuotientAtlasMap T F A).left
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (a.principalCover q).X.toSchPseudofunctor)
      (G := (stackActionQuotient T F A).X.toSchPseudofunctor)) (z₀.vcomp c) (p.vcomp j)) →
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (a.principalCover q).X.toSchPseudofunctor)
      (G := (stackActionQuotient T F A).X.toSchPseudofunctor)) (z₀.vcomp c) (((l.vcomp p).vcomp (sliceExtensionMap K)).vcomp j)) := by
  intro q r z l hl p c j he
  obtain ⟨e⟩ := he
  refine mixedSwap_atlas_cancel (U := (a.principalCover q).X) (M := (a.mixed q).X)
    (X := (StackOver.ofSlice F.val F.property.1 F.property.2).X) (Q := (stackActionQuotient T F A).X)
    l z r.left c p j (coherentActionUnderlyingMap T F A F A α).left (sliceExtensionMap K)
    (stackActionQuotientMap T F F A A α).left
    (mixedSwap_unitCartesian T α)
    (stackActionMixedQuotientMapAlong_isTwoCartesian T F A a.classifying F A α)
    (mixedSwap_quotient_equiv T F A α) ?_ hl e
  rw [mixedSwap_underlying]
  exact sliceExtensionMap_comp_eq_id _ K hK

end HodgeAtoms

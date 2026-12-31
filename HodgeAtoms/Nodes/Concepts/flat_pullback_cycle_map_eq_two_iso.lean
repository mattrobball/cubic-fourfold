module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two 2-isomorphic flat morphisms of separated finite-type Deligne–Mumford stacks
over a field induce the same flat pullback on rational cycles in each degree.
The 2-isomorphism identifies the scheme-theoretic inverse images X×_Y V over X, so
their components and generic lengths agree. This is the cycle-level form of
`flatPullbackCycleMap_congr_twoIso` (whose conclusion is the equality of the induced
maps on Chow groups); the proof is its internal component-and-length argument,
concluding with the equality of cycle maps directly, since equality of the induced
quotient maps would only give equality modulo rational equivalence. -/
@[blueprint "flat_pullback_cycle_map_eq_two_iso"]
theorem flatPullbackCycleMap_eq_of_twoIso {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f g : StackOver.Hom X Y)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor)) f.left g.left)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (r : ℕ) (df : IsPureRelativeDimensionDMStacks f.left r)
    (dg : IsPureRelativeDimensionDMStacks g.left r) (n : ℤ) :
    flatPullbackCycleMap hX hY f hf r df
        (flat_pullback_dimension_over_field k hX hY f hf r df) n =
      flatPullbackCycleMap hX hY g hg r dg
        (flat_pullback_dimension_over_field k hX hY g hg r dg) n := by
  have hContained : ∀ (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X),
      IsContainedInInverseImage f.left V.W Z.W ↔
        IsContainedInInverseImage g.left V.W Z.W := by
    intro V Z
    constructor <;> intro h
    · refine (isContainedInInverseImage_iff g.left V.W Z.W).mpr ?_
      intro T x hx
      refine (inverseImage_prop_iff g.left V.W.objects T x).mpr ?_
      have hxV : V.W.objects.prop T ((f.left.app T).toFunctor.obj x) :=
        isContainedInInverseImage_apply h T x hx
      letI := V.W.isClosedUnderIsomorphisms
      haveI : (V.W.objects.prop T).IsClosedUnderIsomorphisms :=
        Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact (ObjectProperty.prop_iff_of_iso (V.W.objects.prop T)
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell T)).app x)).mp hxV
    · refine (isContainedInInverseImage_iff f.left V.W Z.W).mpr ?_
      intro T x hx
      refine (inverseImage_prop_iff f.left V.W.objects T x).mpr ?_
      have hxV : V.W.objects.prop T ((g.left.app T).toFunctor.obj x) :=
        isContainedInInverseImage_apply h T x hx
      letI := V.W.isClosedUnderIsomorphisms
      haveI : (V.W.objects.prop T).IsClosedUnderIsomorphisms :=
        Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
      exact (ObjectProperty.prop_iff_of_iso (V.W.objects.prop T)
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell.symm T)).app x)).mp hxV
  have hComp : ∀ (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X),
      IsInverseImageComponent f V Z ↔ IsInverseImageComponent g V Z := by
    intro V Z
    constructor <;> intro h
    · exact ⟨(hContained V Z).mp h.1,
        fun Z' hZ' hle => h.2 Z' ((hContained V Z').mpr hZ') hle⟩
    · exact ⟨(hContained V Z).mpr h.1,
        fun Z' hZ' hle => h.2 Z' ((hContained V Z').mp hZ') hle⟩
  have hLength : ∀ (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X) (m : ℚ),
      HasFlatPullbackLength f V Z m → HasFlatPullbackLength g V Z m := by
    intro V Z m hm
    obtain ⟨hcompf, A, hA, p, hpE, hpS, a, hagen, hgen, rfl⟩ :=
      (HasFlatPullbackLength_iff f V Z m).mp hm
    have hfcell : (Bicategory.Equivalence.id X.X.toSchPseudofunctor).hom ≫ g.left ≅
        f.left := by
      show (𝟙 X.X.toSchPseudofunctor) ≫ g.left ≅ f.left
      exact (Bicategory.leftUnitor (a := X.X.toSchPseudofunctor)
        (b := Y.X.toSchPseudofunctor) g.left) ≪≫ cell.symm
    obtain ⟨eTrans, fstCompat, -, -⟩ := twoFibreProductLeftEquiv.{u} f.left g.left
      (V.W.inclusionOver Y).left (Bicategory.Equivalence.id X.X.toSchPseudofunctor) hfcell
    have fstCompat' : eTrans.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Y).left ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left := by
      exact fstCompat ≪≫ (ρ_ _)
    have hEquivApp : ∀ b : Scheme.{u}ᵒᵖ, (eTrans.hom.app ⟨b⟩).toFunctor.IsEquivalence := by
      intro b
      let η := Iso.mk (eTrans.unit.hom.as.app ⟨b⟩) (eTrans.unit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) eTrans.unit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) eTrans.unit.inv_hom_id)
      let ε := Iso.mk (eTrans.counit.hom.as.app ⟨b⟩) (eTrans.counit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) eTrans.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) eTrans.counit.inv_hom_id)
      exact Functor.IsEquivalence.mk' (eTrans.inv.app ⟨b⟩).toFunctor
        (by simpa using CategoryTheory.Cat.Hom.toNatIso η)
        (by simpa using CategoryTheory.Cat.Hom.toNatIso ε)
    have hk : ∀ b : Scheme.{u}ᵒᵖ,
        (eTrans.hom.app ⟨b⟩).toFunctor.Full ∧ (eTrans.hom.app ⟨b⟩).toFunctor.Faithful := by
      intro b
      haveI := hEquivApp b
      exact ⟨inferInstance, inferInstance⟩
    have hG' : IsGroupoidValued
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left) := by
      intro T
      infer_instance
    have hptEq : dmFiniteTypeProperStacks.pointOfScheme X.X A
          ((p ≫ eTrans.hom).vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (V.W.inclusionOver Y).left)) a =
        dmFiniteTypeProperStacks.pointOfScheme X.X A
          (p.vcomp
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left (V.W.inclusionOver Y).left)) a := by
      rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme,
        StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
      refine coarseGenericPoint_eq_of_iso _ _ ⟨?_, ?_, ?_, ?_⟩ a
      · exact (fstCompat'.hom.as.app (.mk (op A))).toNatTrans.app _
      · exact (fstCompat'.inv.as.app (.mk (op A))).toNatTrans.app _
      · have h := congrArg (fun z => (z.as.app (.mk (op A))).toNatTrans.app
          ((p.app (.mk (op A))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩))) fstCompat'.hom_inv_id
        exact h
      · have h := congrArg (fun z => (z.as.app (.mk (op A))).toNatTrans.app
          ((p.app (.mk (op A))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩))) fstCompat'.inv_hom_id
        exact h
    refine (HasFlatPullbackLength_iff g V Z _).mpr ⟨(hComp V Z).mp hcompf, A, hA,
      p ≫ eTrans.hom,
      isRepresentableWith_comp_of_section (HoldsViaSome @Etale) p eTrans.hom eTrans.inv hk
        eTrans.counit hG' hpE,
      isRepresentableWith_comp_of_section (HoldsViaSome @Surjective) p eTrans.hom eTrans.inv hk
        eTrans.counit hG' hpS,
      a, hagen, ?_, rfl⟩
    rw [hptEq]
    exact hgen
  have hBasis : ∀ (k' : ℤ) (V : IntegralClosedSubstack Y)
      (hV : V.dimension = WithBot.some (Int.toNat k' : ℕ∞)) (hk0 : 0 ≤ k')
      (hDimf : ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent f V Z →
        Z.dimension = WithBot.some (Int.toNat (k' + (r : ℤ)) : ℕ∞))
      (hDimg : ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent g V Z →
        Z.dimension = WithBot.some (Int.toNat (k' + (r : ℤ)) : ℕ∞)),
      flatPullbackBasisCycle hX hY f hf r df k' V hV hk0 hDimf =
        flatPullbackBasisCycle hX hY g hg r dg k' V hV hk0 hDimg := by
    intro k' V hV hk0 hDimf hDimg
    classical
    haveI : Finite {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z} :=
      inverse_image_components_finite hX hY f hf V
    haveI : Finite {Z : IntegralClosedSubstack X // IsInverseImageComponent g V Z} :=
      inverse_image_components_finite hX hY g hg V
    haveI : Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z} :=
      Fintype.ofFinite _
    haveI : Fintype {Z : IntegralClosedSubstack X // IsInverseImageComponent g V Z} :=
      Fintype.ofFinite _
    unfold flatPullbackBasisCycle
    refine Finset.sum_bij (fun Z _ => ⟨Z.1, (hComp V Z.1).mp Z.2⟩) ?_ ?_ ?_ ?_
    · intro Z _
      simp
    · intro Z₁ _ Z₂ _ h
      exact Subtype.ext (congrArg
        (Subtype.val : {Z : IntegralClosedSubstack X // IsInverseImageComponent g V Z} →
          IntegralClosedSubstack X) h)
    · intro W _
      exact ⟨⟨W.1, (hComp V W.1).mpr W.2⟩, by simp, Subtype.ext rfl⟩
    · intro Z _
      have hcoef : Classical.choose (inverse_image_length_exists hX hY f V Z.1 Z.2) =
          Classical.choose (inverse_image_length_exists hX hY g V Z.1 ((hComp V Z.1).mp Z.2)) :=
        inverse_image_length_unique g V Z.1
          (hLength V Z.1 _ (Classical.choose_spec
            (inverse_image_length_exists hX hY f V Z.1 Z.2)))
          (Classical.choose_spec
            (inverse_image_length_exists hX hY g V Z.1 ((hComp V Z.1).mp Z.2)))
      rw [hcoef]
  have hCycleMap : flatPullbackCycleMap hX hY f hf r df
        (flat_pullback_dimension_over_field k hX hY f hf r df) n =
      flatPullbackCycleMap hX hY g hg r dg
        (flat_pullback_dimension_over_field k hX hY g hg r dg) n := by
    apply LinearMap.ext
    intro c
    rw [flatPullbackCycleMap_apply, flatPullbackCycleMap_apply]
    have hfun : (fun V : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat n : ℕ∞) ∧ 0 ≤ n} =>
        flatPullbackBasisCycle hX hY f hf r df n V.1 V.2.1 V.2.2
        ((flat_pullback_dimension_over_field k hX hY f hf r df) n V.1 V.2.1 V.2.2)) =
      (fun V : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat n : ℕ∞) ∧ 0 ≤ n} =>
        flatPullbackBasisCycle hX hY g hg r dg n V.1 V.2.1 V.2.2
        ((flat_pullback_dimension_over_field k hX hY g hg r dg) n V.1 V.2.1 V.2.2)) := by
      funext V
      exact hBasis n V.1 V.2.1 V.2.2 _ _
    rw [hfun]
  exact hCycleMap

end HodgeAtoms.Stack


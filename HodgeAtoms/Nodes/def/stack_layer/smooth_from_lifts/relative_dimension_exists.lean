module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_from_lifts.relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.pure_relative_dimension_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth

/-! # The relative dimension of a smooth map is a natural number -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A smooth map of locally noetherian schemes does not lower the local dimension. -/
theorem krullDimAt_le_of_smooth {V W : Scheme.{u}} [IsLocallyNoetherian V] [IsLocallyNoetherian W]
    (β : V ⟶ W) [Smooth β] (v : V) {a a' : ℕ}
    (ha : TauCeti.topologicalKrullDimAt W (β v) = ((a : ℕ∞) : WithBot ℕ∞))
    (ha' : TauCeti.topologicalKrullDimAt V v = ((a' : ℕ∞) : WithBot ℕ∞)) : a ≤ a' := by
  obtain ⟨O, d, hO, hd⟩ := β.exists_smoothOfRelativeDimension_ι_comp_of_smooth v
  have : IsLocallyNoetherian (O : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian O.ι
  have h0 : SmoothOfRelativeDimension 0 O.ι := inferInstance
  have hp0 := ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp h0).2
  obtain ⟨hs1, hp1⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd
  have e0 := krullDimAt_eq_add_of_smooth_of_pureRelativeDimension O.ι 0 ⟨v, hO⟩
  have e1 := krullDimAt_eq_add_of_smooth_of_pureRelativeDimension (O.ι ≫ β) d ⟨v, hO⟩
  have hv : O.ι ⟨v, hO⟩ = v := rfl
  have hv' : (O.ι ≫ β) ⟨v, hO⟩ = β v := rfl
  rw [hv, ha'] at e0
  rw [hv', ha, e0] at e1
  have e2 : a' + 0 = a + d := by exact_mod_cast e1
  omega

/-- A smooth representable map from a nonempty Deligne-Mumford stack to a smooth algebraic stack over
a field does not lower the dimension. -/
theorem dimension_le_of_smooth {k : Type u} [Field k]
    {Y Z : StackOver (Spec (CommRingCat.of k))} (hY : IsDeligneMumford Y.X) {s m : ℤ}
    (dY : ∀ y : GeometricPoint Y.X, HasDimensionAt Y y s) (dZ : SmoothAlgebraicStackOfDimension Z m)
    (f : StackOver.Hom Y Z) (hf : IsRepresentableWith (HoldsViaSome @Smooth) f.left)
    (y : GeometricPoint Y.X) : m ≤ s := by
  have hover : f.left.vcomp Z.toBase = Y.toBase := Over.w f
  obtain ⟨A, hA⟩ := dZ.2.1
  have hA' : LocallyOfFiniteType (Z.atlasStr A) := by
    have := hA
    infer_instance
  obtain ⟨V, p, hpe, hps⟩ :=
    (twoFibreProductStack_isDeligneMumford_smoothAtlas hY f.left A).exists_etale_atlas
  have hcompS : ∀ {X₁ X₂ X₃ : Scheme.{u}} (k : X₁ ⟶ X₂) (l : X₂ ⟶ X₃),
      Surjective k → Surjective l → Surjective (k ≫ l) := fun k l _ _ => inferInstance
  let B : SmoothAtlas Y.X.toSchPseudofunctor :=
    ⟨V, p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left A.map),
      compositionRepresentableEtaleSmooth p _ hpe
        (twoFibreProductFst_isRepresentableWith f.left A.map A.isSmooth),
      compositionRepresentable_of_comp hcompS p _ hps
        (twoFibreProductFst_isRepresentableWith f.left A.map A.isSurjective)⟩
  obtain ⟨w, -⟩ := B.lift_geometricPoint y.K
    ((y.point.app ⟨op (Spec (.of y.K))⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩)
  let v : V := w (IsLocalRing.closedPoint y.K)
  let β : V ⟶ A.U := yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
    (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left A.map)))
  have hβ : Smooth β := smooth_preimage_homOfStrongTrans _ (compositionRepresentableEtaleSmooth p _ hpe
    (twoFibreProductSnd_isRepresentableWith f.left A.map hf))
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian (Z.atlasStr A)
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian β
  obtain ⟨a, a', ha, ha', h⟩ := krullDimAt_sub_of_smooth_atlas hY.isAlgebraicStack dZ.1 dY dZ.2.2
    f.left ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hover⟩ A hA' p hpe hps β rfl v
  have := krullDimAt_le_of_smooth β v ha ha'
  omega

/-- **The relative dimension of a smooth map.** Let `f : Y ⟶ Z` be a smooth representable map over a
field from a smooth Deligne-Mumford stack of dimension `s` to a smooth algebraic stack of dimension `m`,
and let `N` be a smooth stack of dimension `s - r` with a map to `Y`. Then `s` may be chosen such that `f`
has pure relative dimension the natural number `s - m`. (If `Y` has a point this is so for the given `s`;
if not, every number is the dimension of `Y` and `N`.) -/
theorem exists_relativeDimension_of_smooth {k : Type u} [Field k]
    {Y Z N : StackOver (Spec (CommRingCat.of k))} (hY : IsDeligneMumford Y.X) {s m r : ℤ}
    (dY : SmoothAlgebraicStackOfDimension Y s) (dN : SmoothAlgebraicStackOfDimension N (s - r))
    (i : StackOver.Hom N Y) (dZ : SmoothAlgebraicStackOfDimension Z m)
    (f : StackOver.Hom Y Z) (hf : IsRepresentableWith (HoldsViaSome @Smooth) f.left) :
    ∃ (s' : ℤ) (l : ℕ), SmoothAlgebraicStackOfDimension Y s' ∧
      SmoothAlgebraicStackOfDimension N (s' - r) ∧ m + l = s' ∧
        IsPureRelativeDimensionDMStacks f.left l := by
  have hover : f.left.vcomp Z.toBase = Y.toBase := Over.w f
  by_cases hp : Nonempty (GeometricPoint Y.X)
  · obtain ⟨y⟩ := hp
    have hle := dimension_le_of_smooth hY dY.2.2 dZ f hf y
    have hl : m + ((s - m).toNat : ℤ) = s := by omega
    exact ⟨s, (s - m).toNat, dY, dN, hl,
      isPureRelativeDimensionDMStacks_of_smooth hY dY.2.2 dZ f.left ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hover⟩ hf _ hl⟩
  · have hY' : ∀ (y : GeometricPoint Y.X) (P : Prop), P := fun y _ => (hp ⟨y⟩).elim
    have hN' : ∀ (y : GeometricPoint N.X) (P : Prop), P := fun y _ =>
      (hp ⟨⟨y.K, y.point.vcomp i.left⟩⟩).elim
    exact ⟨m, 0, ⟨dY.1, dY.2.1, fun y => hY' y _⟩, ⟨dN.1, dN.2.1, fun y => hN' y _⟩,
      Int.add_zero m,
      isPureRelativeDimensionDMStacks_of_smooth hY (fun y => hY' y _) dZ f.left ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hover⟩ hf 0
        (Int.add_zero m)⟩

end HodgeAtoms.Stack

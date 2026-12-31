module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_descent
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.pure_relative_dimension_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.fibre_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.yoneda_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeAssassin.ClosureRelativeDimension

/-! # The relative dimension of a smooth map between smooth stacks -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Maps of pseudofunctors form a category: the category of maps in the bicategory of
pseudofunctors. -/
local instance relativeDimensionStrongTransCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- A representable map of stacks that is smooth and surjective is locally liftable: every object of
the target lifts after a flat surjective base change that is locally of finite presentation. -/
theorem locallyLiftable_of_smooth_surjective
    {Y B : StackInGroupoids.{u}} (t : StackInGroupoids.Hom Y B)
    (hE : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (hS : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    ∀ (T : Scheme.{u}) (b : B.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
        ∃ y : Y.toSchPseudofunctor.obj ⟨op W⟩,
          Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
            (((StackInGroupoids.toSchPseudofunctor B).map
              (Quiver.Hom.toLoc (Quiver.Hom.op g))).toFunctor.obj b)) := by
  intro T b
  let s : (schemeStack T).toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T B).inverse.obj b
  obtain ⟨R, hRE⟩ := hE.2.2 T s
  obtain ⟨R', hRS'⟩ := hS.2.2 T s
  have hRS : HoldsViaSome @Surjective R.toBase :=
    holdsViaSome_toBase_of_spaceRep_iso (R := R') (R' := R) hRS'
  obtain ⟨π, hπEt⟩ := (holdsViaSome_iff_exists R.toBase).mp hRE
  have hEvery : HoldsViaEvery @Surjective R.toBase :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R.isAlgebraicSpace R.toBase).mp hRS
  let g : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hgEt : Smooth g := hπEt
  have hgSurj : Surjective g := hEvery π
  let z : R.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U)
  let c : CategoricalPullback (t.app ⟨op π.U⟩).toFunctor (s.app ⟨op π.U⟩).toFunctor := R.objOf z
  have hcsnd : c.snd = (show (schemeStack T).toSchPseudofunctor.obj ⟨op π.U⟩ from ⟨⟨g⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op π.U)).injective
    refine (R.toBase_app (op π.U) z).symm.trans ?_
    have h3 : (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U) = g := by
      have hpre : yoneda.map g = π.a ≫ R.toBase := yoneda.map_preimage _
      rw [← hpre]
      simp
    exact h3
  refine ⟨π.U, g, inferInstance, inferInstance, hgSurj, c.fst, ⟨c.iso ≪≫ eqToIso ?_⟩⟩
  rw [hcsnd]
  rfl

/-- A smooth map of locally noetherian schemes whose source has local dimension `l` more than its
target at every point is smooth of relative dimension `l`. -/
theorem smoothOfRelativeDimension_of_krullDimAt {V W : Scheme.{u}} [IsLocallyNoetherian V]
    [IsLocallyNoetherian W] (β : V ⟶ W) [Smooth β] (l : ℕ)
    (h : ∀ v : V, ∃ a : ℕ, TauCeti.topologicalKrullDimAt W (β v) = ((a : ℕ∞) : WithBot ℕ∞) ∧
      TauCeti.topologicalKrullDimAt V v = (((a + l : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    SmoothOfRelativeDimension l β := by
  choose O d hO hd using fun v => β.exists_smoothOfRelativeDimension_ι_comp_of_smooth v
  have hsup : ⨆ v, O v = ⊤ :=
    top_le_iff.mp fun v _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨v, hO v⟩
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension l) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension l) O hsup]
  intro v
  obtain ⟨a, ha, hb⟩ := h v
  have : IsLocallyNoetherian (O v : Scheme.{u}) := LocallyOfFiniteType.isLocallyNoetherian (O v).ι
  have h0 : SmoothOfRelativeDimension 0 (O v).ι := inferInstance
  have hp0 := ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp h0).2
  obtain ⟨hs1, hp1⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp (hd v)
  have e0 := krullDimAt_eq_add_of_smooth_of_pureRelativeDimension (O v).ι 0 ⟨v, hO v⟩
  have e1 := krullDimAt_eq_add_of_smooth_of_pureRelativeDimension ((O v).ι ≫ β) (d v) ⟨v, hO v⟩
  have hv : (O v).ι ⟨v, hO v⟩ = v := rfl
  have hv' : ((O v).ι ≫ β) ⟨v, hO v⟩ = β v := rfl
  rw [hv, hb] at e0
  rw [hv', ha, e0] at e1
  have e2 : a + l + 0 = a + d v := by exact_mod_cast e1
  have e3 : d v = l := by omega
  exact e3 ▸ hd v

/-- Every point of a scheme is the image of a point over an algebraically closed field. -/
theorem exists_geometricPoint_of_point {V : Scheme.{u}} (v : V) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (w : Spec (CommRingCat.of K) ⟶ V),
      w (IsLocalRing.closedPoint K) = v := by
  refine ⟨AlgebraicClosure (V.residueField v), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (V.residueField v)
      (AlgebraicClosure (V.residueField v)))) ≫ V.fromSpecResidueField v, ?_⟩
  exact (Scheme.Hom.comp_apply _ _ _).trans (V.fromSpecResidueField_apply v _)

/-- Over a field, a smooth fibre of a chart has a dimension at each of its geometric points. -/
theorem exists_hasSpaceDimensionAt_of_smooth {K' : Type u} [Field K'] [IsAlgClosed K']
    {F H : SchPseudofunctor.{u}} {f : F.StrongTrans H}
    {t : (schemeStack (Spec (CommRingCat.of K'))).toSchPseudofunctor.StrongTrans H}
    (RV : SpaceRep f t) (hRV : HoldsViaSome @Smooth RV.toBase)
    (ξV : RV.space.obj (op (Spec (CommRingCat.of K')))) :
    ∃ n : ℕ, HasSpaceDimensionAt RV.space (Points.mk ⟨Spec (CommRingCat.of K'),
      IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), ξV⟩) n := by
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists RV.toBase).mp hRV
  have : Smooth (yoneda.preimage (π.a ≫ RV.toBase)) := hπ
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint K' π ξV
  obtain ⟨b, hb⟩ := Stacks.RelativeAssassin.exists_nat_eq_topologicalKrullDimAt π.U K'
    (yoneda.preimage (π.a ≫ RV.toBase)) (w.base (IsLocalRing.closedPoint K'))
  rw [stacksKrullDimAt_eq_tauCeti] at hb
  refine ⟨b, π, w.base (IsLocalRing.closedPoint K'), ?_, hb⟩
  have hpt : schemePoint (Spec (CommRingCat.of K')) (IsLocalRing.closedPoint K') =
      Points.mk ⟨Spec (CommRingCat.of K'),
        IsSpecOfField.ofSpec (CommRingCat.of K') (Field.toIsField K'), 𝟙 _⟩ :=
    (points_mk_spec_eq_schemePoint (𝟙 (Spec (CommRingCat.of K')))).symm
  have hw2 : (yoneda.map w).app (op (Spec (CommRingCat.of K')))
      (𝟙 (Spec (CommRingCat.of K'))) = w := by simp
  rw [← schemePoint_map w (IsLocalRing.closedPoint K'), hpt, Points.map_mk, Points.map_mk, hw2, hw]

/-- Let `f : Y ⟶ Z` be a map of algebraic stacks of constant dimensions `s` and `m` over a field,
`A` a smooth atlas of `Z` and `V` a scheme étale and surjective over the base change of `f` to `A`.
Then the local dimension of `V` at each point exceeds that of `A` at its image by `s - m`. -/
theorem krullDimAt_sub_of_smooth_atlas {k : Type u} [Field k]
    {Y Z : StackOver (Spec (CommRingCat.of k))}
    (hY : IsAlgebraicStack Y.X) (hZ : IsAlgebraicStack Z.X) {s m : ℤ}
    (dY : ∀ y : GeometricPoint Y.X, HasDimensionAt Y y s)
    (dZ : ∀ z : GeometricPoint Z.X, HasDimensionAt Z z m)
    (f : StackInGroupoids.Hom Y.X Z.X) (hover : Nonempty (f.vcomp Z.toBase ≅ Y.toBase))
    (A : SmoothAtlas Z.X.toSchPseudofunctor) (hA : LocallyOfFiniteType (Z.atlasStr A))
    {V : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f A.map))
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hps : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (β : V ⟶ A.U) (hβ : β = yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
      (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map))))
    [LocallyOfFiniteType β] (v : V) :
    ∃ a a' : ℕ, TauCeti.topologicalKrullDimAt A.U (β v) = ((a : ℕ∞) : WithBot ℕ∞) ∧
      TauCeti.topologicalKrullDimAt V v = ((a' : ℕ∞) : WithBot ℕ∞) ∧ (a' : ℤ) - a = s - m := by
  classical
  have hcompS : ∀ {X₁ X₂ X₃ : Scheme.{u}} (k : X₁ ⟶ X₂) (l : X₂ ⟶ X₃),
      Surjective k → Surjective l → Surjective (k ≫ l) := fun k l _ _ => inferInstance
  let B : SmoothAtlas Y.X.toSchPseudofunctor :=
    ⟨V, p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.map),
      compositionRepresentableEtaleSmooth p _ hpe
        (twoFibreProductFst_isRepresentableWith f A.map A.isSmooth),
      compositionRepresentable_of_comp hcompS p _ hps
        (twoFibreProductFst_isRepresentableWith f A.map A.isSurjective)⟩
  have hB : LocallyOfFiniteType (Y.atlasStr B) := by
    have h1 : Y.atlasStr B = β ≫ Z.atlasStr A := by
      rw [hβ]
      exact atlasStr_of_baseChange f hover A V p
    rw [h1]
    infer_instance
  obtain ⟨K, _, _, w, hw⟩ := exists_geometricPoint_of_point v
  let κ : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op (Spec (CommRingCat.of K))⟩
  let one : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj κ :=
    show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K))) from ⟨⟨𝟙 _⟩⟩
  let uu' : (schemeStack V).toSchPseudofunctor.obj κ :=
    show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ V)) from ⟨⟨w⟩⟩
  let y : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) Y.X :=
    (schemeStackMap w).vcomp B.map
  have hone : ((schemeStackMap w).app κ).toFunctor.obj one = uu' := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op (Spec (CommRingCat.of K)))).injective
    change 𝟙 _ ≫ w = w
    exact Category.id_comp w
  let c : CategoricalPullback (f.app κ).toFunctor (A.map.app κ).toFunctor :=
    (p.app κ).toFunctor.obj uu'
  let j : c.fst ≅ (y.app κ).toFunctor.obj one := (B.map.app κ).toFunctor.mapIso (eqToIso hone.symm)
  let u : Spec (CommRingCat.of K) ⟶ A.U := pt (yoneda.obj A.U) c.snd
  have hu : w ≫ β = u := by
    rw [hβ]
    exact comp_preimage_homOfStrongTrans _ w
  let φ : (A.map.app κ).toFunctor.obj c.snd ≅ ((y.vcomp f).app κ).toFunctor.obj one :=
    c.iso.symm ≪≫ (f.app κ).toFunctor.mapIso j
  obtain ⟨Q, -⟩ := B.isSmooth.2.2 _ y
  obtain ⟨R, hR⟩ := A.isSmooth.2.2 _ (y.vcomp f)
  let d : CategoricalPullback (B.map.app κ).toFunctor (y.app κ).toFunctor := ⟨uu', one, j⟩
  let d' : CategoricalPullback (A.map.app κ).toFunctor ((y.vcomp f).app κ).toFunctor :=
    ⟨c.snd, one, φ⟩
  obtain ⟨b, hb⟩ := exists_hasSpaceDimensionAt_of_smooth R hR (R.pointOf d')
  have hbQ := hasSpaceDimensionAt_fibre_of_etale f A.map A.isSmooth p hpe y Q R d c rfl j
    HEq.rfl (R.pointOf d') (R.objOf_pointOf_iso d') hb
  obtain ⟨a, ha⟩ := Stacks.RelativeAssassin.exists_nat_eq_topologicalKrullDimAt A.U k
    (Z.atlasStr A) (u (IsLocalRing.closedPoint K))
  obtain ⟨a', ha'⟩ := Stacks.RelativeAssassin.exists_nat_eq_topologicalKrullDimAt V k
    (Y.atlasStr B) (w (IsLocalRing.closedPoint K))
  rw [stacksKrullDimAt_eq_tauCeti] at ha ha'
  have hz : HasDimensionAt Z ⟨K, y.vcomp f⟩ ((a : ℤ) - b) := by
    rw [hasDimensionAt_def]
    exact ⟨A, hA, u, φ, R, R.pointOf d', R.objOf_pointOf_iso d', a, b, ha, hb, rfl⟩
  have hy : HasDimensionAt Y ⟨K, y⟩ ((a' : ℤ) - b) := by
    rw [hasDimensionAt_def]
    exact ⟨B, hB, w, j, Q, Q.pointOf d, Q.objOf_pointOf_iso d, a', b, ha', hbQ, rfl⟩
  have e1 := hasDimensionAt_unique hZ hz (dZ _)
  have e2 := hasDimensionAt_unique hY hy (dY _)
  refine ⟨a, a', ?_, ?_, by omega⟩
  · have hv : β v = u (IsLocalRing.closedPoint K) := by
      rw [← hw, ← hu]
      exact (Scheme.Hom.comp_apply w β _).symm
    rw [hv]
    exact ha
  · rw [← hw]
    exact ha'

/-- **Smooth maps of smooth stacks have constant relative dimension.** Let `f : Y ⟶ Z` be a smooth
representable map over a field from a Deligne-Mumford stack of dimension `m + l` to a smooth
algebraic stack of dimension `m`. Then `f` has pure relative dimension `l`. -/
theorem isPureRelativeDimensionDMStacks_of_smooth {k : Type u} [Field k]
    {Y Z : StackOver (Spec (CommRingCat.of k))} (hY : IsDeligneMumford Y.X) {s m : ℤ}
    (dY : ∀ y : GeometricPoint Y.X, HasDimensionAt Y y s)
    (dZ : SmoothAlgebraicStackOfDimension Z m)
    (f : StackInGroupoids.Hom Y.X Z.X) (hover : Nonempty (f.vcomp Z.toBase ≅ Y.toBase))
    (hf : IsRepresentableWith (HoldsViaSome @Smooth) f) (l : ℕ) (hl : m + l = s) :
    IsPureRelativeDimensionDMStacks f l := by
  obtain ⟨A, hA⟩ := dZ.2.1
  have hA' : LocallyOfFiniteType (Z.atlasStr A) := by
    have := hA
    infer_instance
  obtain ⟨V, p, hpe, hps⟩ :=
    (twoFibreProductStack_isDeligneMumford_smoothAtlas hY f A).exists_etale_atlas
  let β : V ⟶ A.U := yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
    (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map)))
  have hβ : Smooth β := smooth_preimage_homOfStrongTrans _ (compositionRepresentableEtaleSmooth p _ hpe
    (twoFibreProductSnd_isRepresentableWith f A.map hf))
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian (Z.atlasStr A)
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian β
  have hβl : SmoothOfRelativeDimension l β := by
    refine smoothOfRelativeDimension_of_krullDimAt β l fun v => ?_
    obtain ⟨a, a', ha, ha', h⟩ := krullDimAt_sub_of_smooth_atlas hY.isAlgebraicStack dZ.1 dY dZ.2.2
      f hover A hA' p hpe hps β rfl v
    obtain rfl : a' = a + l := by omega
    exact ⟨a, ha, ha'⟩
  have hsnd : IsPureRelativeDimensionDMStacks
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map) l :=
    isPureRelativeDimensionDMStacks_of_atlas (F := twoFibreProductStack f A.map)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map) p hpe hps l
      ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hβl).2 inferInstance
  have hsq : IsTwoCartesian (A := twoFibreProductStack f A.map)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.map)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map) f A.map :=
    ⟨stackTwoFibreProductCartesianSquare f A.map, rfl, HEq.rfl, HEq.rfl⟩
  have ht := locallyLiftable_of_smooth_surjective A.map A.isSmooth A.isSurjective
  intro T t
  exact ⟨exists_etale_atlas_of_isTwoCartesian_of_locallyLiftable hsq ht
      (fun W y => (hsnd W y).1) T t,
    fun U q hqE hqS => pureRelativeDimension_atlas_of_isTwoCartesian_of_locallyLiftable hsq ht l hsnd
      T t U q hqE hqS⟩

end HodgeAtoms.Stack

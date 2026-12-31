module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.pure_relative_dimension_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.fibre_dimension

/-! # Dimension of a stack over a stack along a smooth map of pure relative dimension -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Morphisms of stacks over schemes form a category: the category of morphisms of the bicategory
of pseudofunctors. -/
local instance dimensionStepStrongTransCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- The structure map of the atlas `h_V ⟶ Y ×_Z h_U ⟶ Y` built from an atlas `h_U ⟶ Z` is the
composite of the scheme map `V ⟶ U` with the structure map of the atlas of `Z`. -/
theorem atlasStr_of_baseChange {S : Scheme.{u}} {Y Z : StackOver S}
    (f : StackInGroupoids.Hom Y.X Z.X)
    (hover : Nonempty (f.vcomp Z.toBase ≅ Y.toBase))
    (A : SmoothAtlas Z.X.toSchPseudofunctor) (V : Scheme.{u})
    (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f A.map)) :
    Y.str (((p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.map)).app
        ⟨op V⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map))) ≫ Z.atlasStr A := by
  obtain ⟨hover⟩ := hover
  let v : (schemeStack V).toSchPseudofunctor.obj ⟨op V⟩ :=
    show ULift.{u + 1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩
  let c : CategoricalPullback (f.app ⟨op V⟩).toFunctor (A.map.app ⟨op V⟩).toFunctor :=
    (p.app ⟨op V⟩).toFunctor.obj v
  have h1 : Y.str c.fst = Z.str ((f.app ⟨op V⟩).toFunctor.obj c.fst) :=
    hom_eq (yoneda.obj S) ((hover.inv.as.app ⟨op V⟩).toNatTrans.app c.fst)
  have h2 : Z.str ((f.app ⟨op V⟩).toFunctor.obj c.fst) =
      Z.str ((A.map.app ⟨op V⟩).toFunctor.obj c.snd) :=
    StacksBridge.str_eq_of_hom Z c.iso.hom
  have h3 : Z.str ((A.map.app ⟨op V⟩).toFunctor.obj c.snd) =
      pt (yoneda.obj A.U) c.snd ≫ Z.atlasStr A :=
    StacksBridge.str_atlasMap Z A V (pt (yoneda.obj A.U) c.snd)
  have h4 := comp_preimage_homOfStrongTrans
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map)) (𝟙 V)
  rw [Category.id_comp] at h4
  exact (h1.trans (h2.trans h3)).trans (congrArg (· ≫ Z.atlasStr A) h4.symm)

/-- Let `f : Y ⟶ Z` be a map of stacks over a locally Noetherian scheme such that the base change of
`f` to every smooth atlas `U` of `Z` has an étale atlas by a scheme that is smooth of relative
dimension `r` over `U`. If `Z` has dimension `m` at the image of a geometric point `y`, then `Y` has
dimension `m + r` at `y`. -/
theorem hasDimensionAt_add_of_smooth_charts {S : Scheme.{u}}
    [IsLocallyNoetherian S] {Y Z : StackOver S}
    (f : StackInGroupoids.Hom Y.X Z.X) (r : ℕ)
    (hchart : ∀ A : SmoothAtlas Z.X.toSchPseudofunctor, ∃ (V : Scheme.{u})
      (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f A.map)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      SmoothOfRelativeDimension r (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
        (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map)))))
    (hover : Nonempty (f.vcomp Z.toBase ≅ Y.toBase))
    {m : ℤ} (y : GeometricPoint Y.X) (hz : HasDimensionAt Z ⟨y.K, y.point.vcomp f⟩ m) :
    HasDimensionAt Y y (m + (r : ℤ)) := by
  classical
  obtain ⟨A, hA, u, φ, R, ξ, ⟨iξ⟩, a, b, ha, hb, hab⟩ :=
    (hasDimensionAt_def Z ⟨y.K, y.point.vcomp f⟩ m).mp hz
  obtain ⟨V, p, hpe, hps, hβr⟩ := hchart A
  let β : V ⟶ A.U := yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
    (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map)))
  obtain ⟨hβ, hβpure⟩ : Smooth β ∧ PureRelativeDimension r β :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hβr
  have hpsm : IsRepresentableWith (HoldsViaSome @Smooth) p :=
    ⟨hpe.1, hpe.2.1, fun T t => by
      obtain ⟨R', π, hπ⟩ := hpe.2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
      exact ⟨R', π, inferInstance⟩⟩
  have hstr := atlasStr_of_baseChange f hover A V p
  have hcompS : ∀ {X₁ X₂ X₃ : Scheme.{u}} (k : X₁ ⟶ X₂) (l : X₂ ⟶ X₃),
      Surjective k → Surjective l → Surjective (k ≫ l) := fun k l _ _ => inferInstance
  let B : SmoothAtlas Y.X.toSchPseudofunctor :=
    ⟨V, p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.map),
      compositionRepresentableEtaleSmooth p _ hpe
        (twoFibreProductFst_isRepresentableWith f A.map A.isSmooth),
      compositionRepresentable_of_comp hcompS p _ hps
        (twoFibreProductFst_isRepresentableWith f A.map A.isSurjective)⟩
  have hB : LocallyOfFiniteType (Y.atlasStr B) := by
    have h1 : Y.atlasStr B = β ≫ Z.atlasStr A := hstr
    rw [h1]
    infer_instance
  -- the lift of the geometric point
  let κ : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op (Spec (CommRingCat.of y.K))⟩
  let one : (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor.obj κ :=
    show ULift.{u + 1} (Discrete (Spec (CommRingCat.of y.K) ⟶ Spec (CommRingCat.of y.K))) from
      ⟨⟨𝟙 _⟩⟩
  let uu : (schemeStack A.U).toSchPseudofunctor.obj κ :=
    show ULift.{u + 1} (Discrete (Spec (CommRingCat.of y.K) ⟶ A.U)) from ⟨⟨u⟩⟩
  let c₀ : CategoricalPullback (f.app κ).toFunctor (A.map.app κ).toFunctor :=
    ⟨(y.point.app κ).toFunctor.obj one, uu, φ.symm⟩
  obtain ⟨u', ⟨e⟩⟩ := exists_point_lift_of_smooth_surjective p hpsm hps y.K c₀
  let uu' : (schemeStack V).toSchPseudofunctor.obj κ :=
    show ULift.{u + 1} (Discrete (Spec (CommRingCat.of y.K) ⟶ V)) from ⟨⟨u'⟩⟩
  let c : CategoricalPullback (f.app κ).toFunctor (A.map.app κ).toFunctor :=
    (p.app κ).toFunctor.obj uu'
  let e' : c ≅ c₀ := e
  let j : c.fst ≅ (y.point.app κ).toFunctor.obj one :=
    (CategoricalPullback.π₁ (f.app κ).toFunctor (A.map.app κ).toFunctor).mapIso e'
  let s : c.snd ≅ uu :=
    (CategoricalPullback.π₂ (f.app κ).toFunctor (A.map.app κ).toFunctor).mapIso e'
  have hw : (f.app κ).toFunctor.map j.hom ≫ φ.inv = c.iso.hom ≫ (A.map.app κ).toFunctor.map s.hom :=
    e'.hom.w
  obtain ⟨Q, -⟩ := B.isSmooth.2.2 _ y.point
  let d : CategoricalPullback (B.map.app κ).toFunctor (y.point.app κ).toFunctor := ⟨uu', one, j⟩
  have hξ' : Nonempty (R.objOf ξ ≅ ⟨c.snd, one, c.iso.symm ≪≫ (f.app κ).toFunctor.mapIso j⟩) := by
    refine ⟨iξ ≪≫ CategoricalPullback.mkIso s.symm (Iso.refl _) ?_⟩
    have aux : ∀ {x x' z z' : Z.X.toSchPseudofunctor.obj κ} (ψ : x ≅ z) (I : z' ≅ x')
        (T : x' ≅ x) (J : z' ⟶ z), J ≫ ψ.inv = I.hom ≫ T.hom →
        T.inv ≫ I.inv ≫ J = ψ.hom := by
      intro x x' z z' ψ I T J h
      have hJ : J = I.hom ≫ T.hom ≫ ψ.hom := by
        rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hJ, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    have h1 : (A.map.app κ).toFunctor.map s.inv ≫ c.iso.inv ≫ (f.app κ).toFunctor.map j.hom =
        φ.hom := aux φ c.iso ((A.map.app κ).toFunctor.mapIso s) _ hw
    refine h1.trans ?_
    exact ((congrArg (φ.hom ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _)).symm
  have hdimQ := hasSpaceDimensionAt_fibre_of_etale f A.map A.isSmooth p hpe y.point Q R d c rfl j
    HEq.rfl ξ hξ' hb
  have hu' : u' ≫ β = u :=
    (comp_preimage_homOfStrongTrans _ u').trans (hom_eq (yoneda.obj A.U) s.hom)
  have hpt : β (u' (IsLocalRing.closedPoint y.K)) = u (IsLocalRing.closedPoint y.K) :=
    congrArg (fun ψ : Spec (CommRingCat.of y.K) ⟶ A.U => ψ (IsLocalRing.closedPoint y.K)) hu'
  have : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian (Z.atlasStr A)
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian β
  have hdimV := krullDimAt_eq_add_of_smooth_of_pureRelativeDimension β r
    (u' (IsLocalRing.closedPoint y.K))
  rw [hpt] at hdimV
  rw [hasDimensionAt_def]
  refine ⟨B, hB, u', j, Q, Q.pointOf d, Q.objOf_pointOf_iso d, a + r, b, ?_, hdimQ, ?_⟩
  · refine hdimV.trans ?_
    refine (congrArg (· + ((r : ℕ∞) : WithBot ℕ∞)) ha).trans ?_
    push_cast
    rfl
  · push_cast
    omega

/-- Let `f : Y ⟶ Z` be a map of stacks over a locally Noetherian scheme that is representable,
smooth and of pure relative dimension `r`. If `Z` has dimension `m` at the image of a geometric
point `y`, then `Y` has dimension `m + r` at `y`. -/
theorem hasDimensionAt_add_of_smooth_of_pureRelativeDimension {S : Scheme.{u}}
    [IsLocallyNoetherian S] {Y Z : StackOver S}
    (f : StackInGroupoids.Hom Y.X Z.X)
    (hfsm : IsRepresentableWith (HoldsViaSome @Smooth) f)
    (r : ℕ) (hpure : IsPureRelativeDimensionDMStacks f r)
    (hover : Nonempty (f.vcomp Z.toBase ≅ Y.toBase))
    {m : ℤ} (y : GeometricPoint Y.X) (hz : HasDimensionAt Z ⟨y.K, y.point.vcomp f⟩ m) :
    HasDimensionAt Y y (m + (r : ℤ)) := by
  refine hasDimensionAt_add_of_smooth_charts f r (fun A => ?_) hover y hz
  obtain ⟨⟨V, p, hpe, hps⟩, hpure'⟩ := hpure A.U A.map
  exact ⟨V, p, hpe, hps, (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mpr
    ⟨smooth_preimage_homOfStrongTrans _ (compositionRepresentableEtaleSmooth p _ hpe
      (twoFibreProductSnd_isRepresentableWith f A.map hfsm)), hpure' V p hpe hps⟩⟩

end HodgeAtoms.Stack

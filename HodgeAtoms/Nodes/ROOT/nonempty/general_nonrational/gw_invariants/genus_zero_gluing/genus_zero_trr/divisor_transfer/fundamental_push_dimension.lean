module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.fibre_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.pure_relative_dimension_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_pure_dimension_formula
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

local instance flatDimensionStrongTransCategory {X Y : SchPseudofunctor.{0}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- Let `f : Y ⟶ Z` be a map of stacks over the complex numbers such that the base change of
`f` to every smooth atlas `U` of `Z` has an étale atlas by a scheme that is flat of pure
relative dimension `r` over `U`. If `Z` has dimension `m` at the image of a geometric
point `y`, then `Y` has dimension `m + r` at `y`. -/
theorem hasDimensionAt_add_of_flat_charts
    {Y Z : StackOver (Spec (CommRingCat.of ℂ))}
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackInGroupoids.Hom Y.X Z.X) (r : ℕ)
    (hchart : ∀ A : SmoothAtlas Z.X.toSchPseudofunctor, ∃ (V : Scheme.{0})
      (p : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack f A.map)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
        (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f A.map)))) ∧
      PureRelativeDimension r (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
        (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f A.map)))))
    (hover : Nonempty (f.vcomp Z.toBase ≅ Y.toBase))
    {m : ℤ} (y : GeometricPoint Y.X) (hz : HasDimensionAt Z ⟨y.K, y.point.vcomp f⟩ m) :
    HasDimensionAt Y y (m + (r : ℤ)) := by
  classical
  obtain ⟨A, hA, u, φ, R, ξ, ⟨iξ⟩, a, b, ha, hb, hab⟩ :=
    (hasDimensionAt_def Z ⟨y.K, y.point.vcomp f⟩ m).mp hz
  obtain ⟨V, p, hpe, hps, hβflat, hβpure⟩ := hchart A
  let β : V ⟶ A.U := yoneda.preimage (homOfStrongTrans (X := yoneda.obj V)
    (Y := yoneda.obj A.U) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} f A.map)))
  haveI : Flat β := hβflat
  haveI : PureRelativeDimension r β := hβpure
  haveI : LocallyOfFiniteType (Z.atlasStr A) := hA
  have hpsm : IsRepresentableWith (HoldsViaSome @Smooth) p :=
    ⟨hpe.1, hpe.2.1, fun T t => by
      obtain ⟨R', π, hπ⟩ := hpe.2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
      exact ⟨R', π, inferInstance⟩⟩
  have hstr := atlasStr_of_baseChange f hover A V p
  have hcompS : ∀ {X₁ X₂ X₃ : Scheme.{0}} (k : X₁ ⟶ X₂) (l : X₂ ⟶ X₃),
      Surjective k → Surjective l → Surjective (k ≫ l) := fun k l _ _ => inferInstance
  let B : SmoothAtlas Y.X.toSchPseudofunctor :=
    ⟨V, p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f A.map),
      compositionRepresentableEtaleSmooth p _ hpe
        (twoFibreProductFst_isRepresentableWith f A.map A.isSmooth),
      compositionRepresentable_of_comp hcompS p _ hps
        (twoFibreProductFst_isRepresentableWith f A.map A.isSurjective)⟩
  have hB : LocallyOfFiniteType (Y.atlasStr B) :=
    atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hY.2.2 B
  haveI : LocallyOfFiniteType β := by
    have hβlft : LocallyOfFiniteType (β ≫ Z.atlasStr A) := by
      rw [← hstr]
      exact atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hY.2.2 B
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp β (Z.atlasStr A)
  -- the lift of the geometric point
  let κ : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (CommRingCat.of y.K))⟩
  let one : (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor.obj κ :=
    show ULift.{1} (Discrete (Spec (CommRingCat.of y.K) ⟶ Spec (CommRingCat.of y.K))) from
      ⟨⟨𝟙 _⟩⟩
  let uu : (schemeStack A.U).toSchPseudofunctor.obj κ :=
    show ULift.{1} (Discrete (Spec (CommRingCat.of y.K) ⟶ A.U)) from ⟨⟨u⟩⟩
  let c₀ : CategoricalPullback (f.app κ).toFunctor (A.map.app κ).toFunctor :=
    ⟨(y.point.app κ).toFunctor.obj one, uu, φ.symm⟩
  obtain ⟨u', ⟨e⟩⟩ := exists_point_lift_of_smooth_surjective p hpsm hps y.K c₀
  let uu' : (schemeStack V).toSchPseudofunctor.obj κ :=
    show ULift.{1} (Discrete (Spec (CommRingCat.of y.K) ⟶ V)) from ⟨⟨u'⟩⟩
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
  have hdimV : TauCeti.topologicalKrullDimAt V (u' (IsLocalRing.closedPoint y.K)) =
      TauCeti.topologicalKrullDimAt A.U (u (IsLocalRing.closedPoint y.K)) +
        ((r : ℕ∞) : WithBot ℕ∞) := by
    have h1 := topologicalKrullDimAt_eq_add_of_flat_pure (s := r) β (Z.atlasStr A)
      (u' (IsLocalRing.closedPoint y.K))
    simp only [stacksKrullDimAt_eq_tauCeti] at h1
    rw [hpt] at h1
    exact h1
  rw [hasDimensionAt_def]
  refine ⟨B, hB, u', j, Q, Q.pointOf d, Q.objOf_pointOf_iso d, a + r, b, ?_, hdimQ, ?_⟩
  · refine hdimV.trans ?_
    refine (congrArg (· + ((r : ℕ∞) : WithBot ℕ∞)) ha).trans ?_
    push_cast
    rfl
  · push_cast
    omega

end HodgeAtoms.Stack

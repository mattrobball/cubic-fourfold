module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.def.chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.Concepts.vector_bundle_smooth_of_dimension.pullback_equiv

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The Stacks and TauCeti encodings of local Krull dimension agree. -/
private lemma topologicalKrullDimAt_eq_TauCeti_local {X : Type u} [TopologicalSpace X] (x : X) :
    Stacks.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt X x := by
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun ⟨U, hUo, hxU⟩ => ?_
    exact iInf_le_of_le ⟨U, hxU, hUo⟩ le_rfl
  · refine le_iInf fun ⟨U, hxU, hUo⟩ => ?_
    exact iInf_le_of_le ⟨U, hUo, hxU⟩ le_rfl


/-- The smooth dimension formula at a point, in TauCeti's local Krull dimension. -/
private lemma dimAt_smooth_eq_fibre_add_bundle {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Smooth f] (x : X) :
    TauCeti.topologicalKrullDimAt X x =
      TauCeti.topologicalKrullDimAt Y (f x) +
        TauCeti.topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) := by
  simp only [← topologicalKrullDimAt_eq_TauCeti_local]
  exact Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_add_topologicalKrullDimAt_fiber_of_smooth f x

/-- The total space of a rank-`r` algebraic vector bundle over a smooth Deligne–Mumford stack of
pure dimension `d` over a field is smooth of pure dimension `d + r`. -/
@[blueprint "vector_bundle_smooth_of_dimension"]
theorem vectorBundle_smoothAlgebraicStackOfDimension
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))} {d : ℤ} {r : ℕ}
    (hX : IsDeligneMumford X.X)
    (smooth : SmoothAlgebraicStackOfDimension X d)
    (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M) :
    SmoothAlgebraicStackOfDimension (bundleTotalSpace hX V) (d + (r : ℤ)) := by
  refine ⟨V.total_is_dm.isAlgebraicStack, ?_, ?_⟩
  · -- smoothness over the base, through the bundle atlas over a smooth atlas of `X`
    obtain ⟨A0, hA0⟩ := smooth.2.1
    obtain ⟨B, π, RB, hSpace, hto, hBmap, hπ, hatlas, eB, hecompB⟩ :=
      bundleSmoothAtlas hX M V A0
    refine ⟨B, ?_⟩
    haveI : SmoothOfRelativeDimension r π := hπ
    haveI : Smooth π := SmoothOfRelativeDimension.smooth r π
    haveI : Smooth (X.atlasStr A0) := hA0
    show Smooth ((bundleTotalSpace hX V).atlasStr B)
    rw [hatlas]
    exact inferInstance
  · intro y
    -- the geometric point of `X` below `y`, and its dimension data
    let xpt : (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor := y.point ≫ V.proj
    let x : GeometricPoint X.X := { K := y.K, point := xpt }
    have hXx := smooth.2.2 x
    rw [hasDimensionAt_def] at hXx
    obtain ⟨A, hAfin, u, φ, R, ξ, hξ, a, b, ha, hb, hab⟩ := hXx
    obtain ⟨B, π, RB, hSpace, hto, hBmap, hπ, hatlas, eB, hecompB⟩ :=
      bundleSmoothAtlas hX M V A
    let E := fun bb => bundlePullbackEquiv hX M V A B π RB hSpace hto hBmap eB hecompB y bb
    haveI : SmoothOfRelativeDimension r π := hπ
    haveI : Smooth π := SmoothOfRelativeDimension.smooth r π
    haveI : LocallyOfFiniteType π := inferInstance
    haveI : LocallyOfFiniteType (X.atlasStr A) := hAfin
    have hBfin : LocallyOfFiniteType ((bundleTotalSpace hX V).atlasStr B) := by
      rw [hatlas]
      exact locallyOfFiniteType_comp π (X.atlasStr A)
    haveI : LocallyOfFiniteType ((bundleTotalSpace hX V).atlasStr B) := hBfin
    haveI : IsLocallyNoetherian B.U :=
      LocallyOfFiniteType.isLocallyNoetherian ((bundleTotalSpace hX V).atlasStr B)
    haveI : IsLocallyNoetherian A.U :=
      LocallyOfFiniteType.isLocallyNoetherian (X.atlasStr A)
    -- the lift of `y` to the bundle atlas, from the inverse pullback functor at the
    -- `A`-fibre triple `(u, id, φ)`
    let Sb : Scheme.{u}ᵒᵖ := Opposite.op (Spec (CommRingCat.of y.K))
    let tripleA : Limits.CategoricalPullback (A.map.app ⟨Sb⟩).toFunctor
        (xpt.app ⟨Sb⟩).toFunctor :=
      ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) Sb).symm u,
        (Pseudofunctor.ofPresheaf.objEquiv
          (P := yoneda.obj (Spec (CommRingCat.of y.K))) Sb).symm (𝟙 _), φ⟩
    let eobj := ((E Sb).inverse).obj tripleA
    let emor : Spec (CommRingCat.of y.K) ⟶ B.U := eobj.fst.down.as
    have hπe : emor ≫ π = u := by
      have hc := (E Sb).counitIso.app
        tripleA
      have hfst : ((E Sb).functor.obj eobj).fst =
          tripleA.fst := eq_of_hom_schemeFibre hc.hom.fst
      have hfst2 := bundlePullbackEquiv_functor_obj_fst hX M V A B π RB hSpace hto hBmap eB
        hecompB y Sb eobj
      exact congrArg (fun z => z.down.as) (hfst2.symm.trans hfst)
    have hnatJ : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} B.map y.point v ⋙ (E b').functor ≅
          (E b).functor ⋙
            TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map xpt v := by
      intro b b' v
      exact bundlePullbackNat hX M V A B π RB hSpace hto hBmap eB hecompB y v
    let natInv : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map xpt v ⋙ (E b').inverse ≅
          (E b).inverse ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} B.map y.point v :=
      fun {b b'} v =>
        (Functor.leftUnitor _).symm ≪≫
          Functor.isoWhiskerRight (E b).counitIso.symm _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (E b).inverse
            ((Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (hnatJ v).symm (E b').inverse ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft _ (E b').unitIso.symm ≪≫
              Functor.rightUnitor _)
    -- the transported representation of the `B`-fibre, with the same space `R.space`
    let R'' : SpaceRep B.map y.point :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun bb => R.equiv bb ⋙ (E bb).inverse
        isEquivalence := fun bb => by
          haveI h1 : (R.equiv bb).IsEquivalence := R.isEquivalence bb
          haveI h2 : ((E bb).inverse).IsEquivalence := inferInstance
          exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
        naturality := fun {b b'} v =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality v) (E b').inverse ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (natInv v) ≪≫
            (Functor.associator _ _ _).symm }
    have hfstEq : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B.U) Sb).symm emor =
        eobj.fst := by
      apply ULift.ext
      apply Discrete.ext
      exact rfl
    have hsndEq : eobj.snd =
        (Pseudofunctor.ofPresheaf.objEquiv
          (P := yoneda.obj (Spec (CommRingCat.of y.K))) Sb).symm (𝟙 _) := by
      have hc := (E Sb).counitIso.app
        tripleA
      apply ULift.ext
      apply Discrete.ext
      exact congrArg (fun z => z.down.as)
        ((bundlePullbackEquiv_functor_obj_snd hX M V A B π RB hSpace hto hBmap eB hecompB y Sb eobj).symm.trans
          (eq_of_hom_schemeFibre hc.hom.snd))
    let φ' : (B.map.app ⟨Sb⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B.U) Sb).symm emor) ≅
        (y.point.app ⟨Sb⟩).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (Spec (CommRingCat.of y.K))) Sb).symm (𝟙 _)) :=
      eqToIso (congrArg (B.map.app ⟨Sb⟩).toFunctor.obj hfstEq) ≪≫ eobj.iso ≪≫
        eqToIso (congrArg (y.point.app ⟨Sb⟩).toFunctor.obj hsndEq)
    obtain ⟨hξiso⟩ := hξ
    rw [hasDimensionAt_def]
    refine ⟨B, hBfin, emor, φ', R'', ξ, ⟨?_⟩, a + r, b, ?_, hb, ?_⟩
    · have hcancel : eqToHom (congrArg (B.map.app ⟨Sb⟩).toFunctor.obj hfstEq.symm) ≫
          eqToHom (congrArg (B.map.app ⟨Sb⟩).toFunctor.obj hfstEq) = 𝟙 _ := by
        rw [eqToHom_trans]
        exact eqToHom_refl _ _
      have hφ'hom : φ'.hom =
          eqToHom (congrArg (B.map.app ⟨Sb⟩).toFunctor.obj hfstEq) ≫ eobj.iso.hom ≫
            eqToHom (congrArg (y.point.app ⟨Sb⟩).toFunctor.obj hsndEq) := rfl
      have hcXi : ∀ {Z} (t : (B.map.app ⟨Sb⟩).toFunctor.obj eobj.fst ⟶ Z),
          eqToHom (congrArg (B.map.app ⟨Sb⟩).toFunctor.obj hfstEq.symm) ≫
            eqToHom (congrArg (B.map.app ⟨Sb⟩).toFunctor.obj hfstEq) ≫ t = t := by
        intro Z t
        rw [← Category.assoc, hcancel, Category.id_comp]
      exact ((E Sb).inverse).mapIso hξiso ≪≫
        Limits.CategoricalPullback.mkIso
          (eqToIso hfstEq.symm : eobj.fst ≅
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B.U) Sb).symm emor)
          (eqToIso ((bundlePullbackEquiv_functor_obj_snd hX M V A B π RB hSpace hto hBmap eB hecompB y Sb
                (((E Sb).inverse).obj
                  tripleA)).symm.trans
              (eq_of_hom_schemeFibre
                ((E Sb).counitIso.app
                  tripleA).hom.snd)) :
            (((E Sb).inverse).obj tripleA).snd ≅
              (Pseudofunctor.ofPresheaf.objEquiv
                (P := yoneda.obj (Spec (CommRingCat.of y.K))) Sb).symm (𝟙 _))
          (by
            rw [hφ'hom]
            erw [eqToHom_map, ← Category.assoc, hcancel, Category.id_comp, eqToHom_map]
            all_goals first
              | exact rfl
              | exact (bundlePullbackEquiv_functor_obj_snd hX M V A B π RB hSpace hto hBmap eB hecompB y Sb _).symm.trans
                  (eq_of_hom_schemeFibre
                    ((E Sb).counitIso.app
                      tripleA).hom.snd))
    · -- local dimension at the lift: dimension formula for `π` of relative dimension `r`
      have hpt : π (emor.base (IsLocalRing.closedPoint y.K)) =
          u.base (IsLocalRing.closedPoint y.K) := by
        have h : (emor ≫ π).base (IsLocalRing.closedPoint y.K) =
            u.base (IsLocalRing.closedPoint y.K) :=
          congrArg (fun f : Spec (CommRingCat.of y.K) ⟶ A.U =>
            f.base (IsLocalRing.closedPoint y.K)) hπe
        rw [Scheme.Hom.comp_base] at h
        exact h
      have h1 := dimAt_smooth_eq_fibre_add_bundle π (emor.base (IsLocalRing.closedPoint y.K))
      have h2 : TauCeti.topologicalKrullDimAt
          (π.fiber (π (emor.base (IsLocalRing.closedPoint y.K))))
          (π.asFiber (emor.base (IsLocalRing.closedPoint y.K))) =
          ((r : ℕ∞) : WithBot ℕ∞) := by
        rw [← topologicalKrullDimAt_eq_TauCeti_local]
        exact Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_smoothOfRelativeDimension
          π r _ _
      rw [h1, h2, hpt, ha]
      simp
    · have : ((a + r : ℕ) : ℤ) - (b : ℤ) = (a : ℤ) - b + r := by push_cast; ring
      rw [this, hab]


end HodgeAtoms.Stack

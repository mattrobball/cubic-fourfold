module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.smooth_charts_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local instance strongTransCategory {X Y : SchPseudofunctor.{0}} : Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- Lemma A of `smoothArtinIntrinsicConeDimension`: for a smooth representable morphism
`f : h_P ⟶ B.X` into a smooth algebraic stack of dimension `b`, a geometric point `x` of
`B.X` lifted to a point `u` of the scheme `P` with fibre `R` over `x` of dimension `e` at `ξ`,
the local dimension of `P` at `u` is `b + e`. -/
theorem dimAt_scheme_of_representable_smooth
    {k : Type} [Field k] {B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hB : SmoothAlgebraicStackOfDimension B b)
    {P : Scheme.{0}} (f : StackInGroupoids.Hom (schemeStack P) B.X)
    (hf : IsRepresentableWith (HoldsViaSome @Smooth) f)
    (x : GeometricPoint B.X)
    (u : Spec (CommRingCat.of x.K) ⟶ P)
    (φ : (f.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P)
          (op (Spec (CommRingCat.of x.K)))).symm u) ≅
        (x.point.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
            (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _)))
    (R : SpaceRep f x.point)
    (ξ : R.space.obj (op (Spec (CommRingCat.of x.K))))
    (hξ : Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := R.space)
          (op (Spec (CommRingCat.of x.K)))).symm ξ) ≅
      { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P)
          (op (Spec (CommRingCat.of x.K)))).symm u,
        snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
          (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _), iso := φ }))
    (e : ℕ)
    (he : HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of x.K),
      IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K), ξ⟩) e) :
    ∃ a : ℕ, TauCeti.topologicalKrullDimAt P (u.base (IsLocalRing.closedPoint x.K)) =
      ((a : ℕ∞) : WithBot ℕ∞) ∧ (a : ℤ) - (e : ℤ) = b := by
  classical
  -- The dimension of `B` at `x` is `b`, read on some atlas `A1`.
  have hBx : HasDimensionAt B x b := hB.2.2 x
  rw [hasDimensionAt_def] at hBx
  obtain ⟨A1, -⟩ := hBx
  -- The charts `A1` (index `true`) and `f` (index `false`).
  let U : Bool → Scheme.{0} := fun i => match i with | true => A1.U | false => P
  let q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans B.X.toSchPseudofunctor :=
    fun i => match i with | true => A1.map | false => f
  have hqSmooth : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (q i) := by
    intro i; cases i with
    | true => exact A1.isSmooth
    | false => exact hf
  have hqSurj : ∀ (K : Type 0) [Field K] [IsAlgClosed K]
      (x' : B.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      ∃ (i : Bool) (a : Spec (CommRingCat.of K) ⟶ U i),
        Nonempty (((q i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ U i)) from ⟨⟨a⟩⟩) ≅ x') := by
    intro K _ _ x'
    obtain ⟨a, ha⟩ :=
      exists_point_lift_of_smooth_surjective A1.map A1.isSmooth A1.isSurjective K x'
    exact ⟨true, a, ha⟩
  -- `B` is smooth over `Spec k`, hence every atlas of `B` has finite type over `k`.
  have hLFT : ∀ A : SmoothAtlas B.X.toSchPseudofunctor, LocallyOfFiniteType (B.atlasStr A) := by
    intro A
    have : Smooth (B.atlasStr A) := ((isSmoothOver_iff_forall_atlas B hB.1).mp hB.2.1) A
    infer_instance
  obtain ⟨a, ha, hdim⟩ := hasDimensionAt_of_smooth_charts B U q hqSmooth hqSurj (Or.inr hLFT)
    x false u φ R ξ hξ e he
  exact ⟨a, ha, hasDimensionAt_unique hB.1 hdim (hB.2.2 x)⟩

end HodgeAtoms.Stack

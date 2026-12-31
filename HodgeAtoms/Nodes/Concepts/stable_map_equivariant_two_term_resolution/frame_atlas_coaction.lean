module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_equivariant_family.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinates
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_assembly
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_dense
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_object_quasi_compact_of_compact_points
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by an invariant element commutes with a coaction on a commutative algebra. -/
theorem frameCoactionBaseLinear
    {K H A : Type} [Field K] [CommRing H] [Algebra K H] [CommRing A] [Algebra K A]
    (θ : A →ₐ[K] H ⊗[K] A) (c : A) (hc : θ c = 1 ⊗ₜ[K] c) (x : A) :
    θ (c * x) = (LinearMap.mulLeft K c).lTensor H (θ x) := by
  rw [map_mul,hc]
  generalize θ x = t
  induction t using TensorProduct.inductionOn with
  | tmul h y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => rw [mul_add,map_add,hx,hy]

set_option backward.isDefEq.respectTransparency false in
/-- A family containing every affine étale scheme chart induces a cover-dense functor on the small étale site. -/
theorem frameAffineCoverDense
    {M : StackInGroupoids.{0}} {I : Type*} (V : I → AlgebraicSpaceEtaleObject M.toSchPseudofunctor)
    (hcov : ∀ (U : Scheme.{0}) [IsAffine U] (w : StackInGroupoids.Hom (schemeStack U) M)
      (hw : IsRepresentableWith (HoldsViaSome @Etale) w),
        ∃ i, V i = ⟨AlgSpace.ofScheme.obj U, w, hw⟩) :
    (inducedFunctor V).IsCoverDense (etaleTopology M.toSchPseudofunctor) := by
  let P : ObjectProperty (AlgebraicSpaceEtaleObject M.toSchPseudofunctor) :=
    fun Z => ∃ i, V i = Z
  have : P.ι.IsCoverDense (etaleTopology M.toSchPseudofunctor) :=
    coverDense_affine_scheme_charts P hcov
  constructor
  intro Z
  refine (etaleTopology _).superset_covering ?_ (P.ι.is_cover_of_isCoverDense _ Z)
  rintro T f ⟨⟨⟨Z', ⟨i, rfl⟩⟩, a, b, he⟩⟩
  exact ⟨⟨i, a, b, he⟩⟩

/-- Coordinate algebras for an indexed family of charts, including their restriction maps, scalar action and invariant base functions. -/
structure FrameChartAlgebraData (K : Type) [Field K]
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} (V : I → C) (X : SheafOfModules.{1} R) where
  H : CommHopfAlgCat.{0} K
  B : I → Type
  [cr : ∀ i, CommRing (B i)]
  [alg : ∀ i, Algebra K (B i)]
  θ : ∀ i, B i →ₐ[K] H ⊗[K] B i
  E : ∀ i, X.val.obj (op (V i)) ≃+ B i
  scalar : ∀ i, R.obj.obj (op (V i)) → B i
  smul : ∀ i c x, E i (c • x) = scalar i c * E i x
  invariant : ∀ i c, θ i (scalar i c) = 1 ⊗ₜ[K] scalar i c
  change : ∀ i j (f : V i ⟶ V j), ∃ g : B j →ₐ[K] B i,
    (∀ x, E i (X.val.map f.op x) = g (E j x)) ∧
    ∀ x, θ i (g x) = Algebra.TensorProduct.map (AlgHom.id K H) g (θ j x)

attribute [local instance] FrameChartAlgebraData.cr FrameChartAlgebraData.alg

set_option backward.isDefEq.respectTransparency false in
/-- A covering family of quasi-compact objects with coordinate algebra data gives natural tensor and coaction maps of sheaves with their section formulas. -/
theorem frameTensorFromAlgebras {K : Type} [Field K]
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} (V : I → C) [(inducedFunctor V).IsCoverDense J]
    [HasCoproducts.{0} (SheafOfModules.{1} R)]
    (hu : ∀ i, Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject J (V i))
    {X : SheafOfModules.{1} R} (D : FrameChartAlgebraData K V X) :
    ∃ (N : ModuleCat.{0} K ⥤ SheafOfModules.{1} R)
      (e : ∀ Z i, (N.obj Z).val.obj (op (V i)) ≃+ (Z ⊗[K] D.B i)),
      (∀ Z W (f : Z ⟶ W) i x, e W i ((N.map f).val.app (op (V i)) x) =
        f.hom.rTensor (D.B i) (e Z i x)) ∧
      (∀ i j (f : V i ⟶ V j) (g : D.B j →ₗ[K] D.B i),
        (∀ x, D.E i (X.val.map f.op x) = g (D.E j x)) →
        ∀ Z x, e Z i ((N.obj Z).val.map f.op x) = g.lTensor Z (e Z j x)) ∧
      (∀ i (c : R.obj.obj (op (V i))) (g : D.B i →ₗ[K] D.B i),
        (∀ x, D.E i (c • x) = g (D.E i x)) →
        ∀ Z x, e Z i (c • x) = g.lTensor Z (e Z i x)) ∧
      ∃ (ι : X ⟶ N.obj (ModuleCat.of K D.H)) (δ : N ⟶ tensorRight (ModuleCat.of K D.H) ⋙ N),
        (∀ i x, e (ModuleCat.of K D.H) i (ι.val.app (op (V i)) x) = D.θ i (D.E i x)) ∧
        ∀ Z i x, e ((tensorRight (ModuleCat.of K D.H)).obj Z) i ((δ.app Z).val.app (op (V i)) x) =
          (TensorProduct.assoc K Z D.H (D.B i)).symm ((D.θ i).toLinearMap.lTensor Z (e Z i x)) := by
  apply frameTensorFromCoactions (K := K) (H := D.H) V hu D.B X D.E (fun i => (D.θ i).toLinearMap)
  · intro i j f
    obtain ⟨g,hg,hθ⟩ := D.change i j f
    exact ⟨g.toLinearMap,hg,hθ⟩
  · intro i c
    exact ⟨LinearMap.mulLeft K (D.scalar i c),D.smul i c,
      frameCoactionBaseLinear (D.θ i) _ (D.invariant i c)⟩

end HodgeAtoms

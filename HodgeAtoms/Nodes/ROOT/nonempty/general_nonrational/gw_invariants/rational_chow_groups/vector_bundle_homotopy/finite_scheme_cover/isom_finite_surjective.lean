module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.coarse_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_isom_space_of_separated_dm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.StacksBridge
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The presheaf of isomorphisms between two objects of a separated Deligne-Mumford stack over a
scheme `W` with the same image in the coarse space is a scheme, finite and surjective over `W`. -/
theorem isomPointwise_finite_surjective {B : Scheme.{u}} (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (M : Over (AlgSpace.ofScheme.obj B)) (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : IsGeometricPointBijection X.X M.left π.left)
    (W : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack W) X.X)
    (hab : pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj
        ((a.app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W)))) =
      pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj
        ((b.app ⟨op W⟩).toFunctor.obj (mapObj (𝟙 W))))) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ W) (iso : yoneda.obj Z ≅ isomPointwise a b),
      IsFinite g ∧ Surjective g ∧ iso.hom ≫ isomPointwiseToBase a b = yoneda.map g := by
  obtain ⟨R, -⟩ := (hDM.isAlgebraicStack.diagonal W a).2.2 W b
  have hstr := (str_eq_coarsePt π _).trans ((congrArg (M.hom.hom.app (op W)) hab).trans (str_eq_coarsePt π _).symm)
  rw [mapObj_eq] at hstr
  obtain ⟨Z, g, i₁, hg, h₁⟩ := finite_isomSpace_of_separated_dm X hDM hSep W a b hstr R
  obtain ⟨i₂, h₂, -⟩ := isomSpace_iso_isomPointwise R
  have hbase : (i₁ ≪≫ i₂).hom ≫ isomPointwiseToBase a b = yoneda.map g := by
    rw [← h₁]
    ext T k
    obtain ⟨j, hj⟩ := h₂ T (i₁.hom.app T k)
    change (isomPointwiseToBase a b).app T (i₂.hom.app T (i₁.hom.app T k)) =
      R.isomToBase.app T (i₁.hom.app T k)
    rw [hj, isomPointwiseToBase_app]
  refine ⟨Z, g, i₁ ≪≫ i₂, hg, ⟨fun w => ?_⟩, hbase⟩
  let K := AlgebraicClosure (W.residueField w)
  let v : Spec (.of K) ⟶ W := Spec.map (CommRingCat.ofHom
    (algebraMap (W.residueField w) K)) ≫ W.fromSpecResidueField w
  obtain ⟨e⟩ := hπ.nonempty_iso_obj K (x₁ := (a.app _).toFunctor.obj (mapObj v))
    (x₂ := (b.app _).toFunctor.obj (mapObj v))
    ((coarsePt_app π.left v a).trans
      ((congrArg (M.left.obj.map v.op) hab).trans (coarsePt_app π.left v b).symm))
  let k : Spec (.of K) ⟶ Z := (i₁ ≪≫ i₂).inv.app (op (Spec (.of K))) ⟨v, e⟩
  have hk : k ≫ g = v := by
    have h := congrArg (fun q => q.app (op (Spec (.of K))) k) hbase
    have h' : (i₁ ≪≫ i₂).hom.app (op (Spec (.of K))) k = ⟨v, e⟩ :=
      ConcreteCategory.congr_hom ((i₁ ≪≫ i₂).inv_hom_id_app (op (Spec (.of K)))) _
    have h'' := (congrArg (fun z => (isomPointwiseToBase a b).app (op (Spec (.of K))) z) h').trans
      (isomPointwiseToBase_app a b (op (Spec (.of K))) ⟨v, e⟩)
    exact h.symm.trans h''
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  refine ⟨k p, ?_⟩
  have h : v p = w := by
    have : v p ∈ Set.range (W.fromSpecResidueField w) := by
      rw [Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at this
  rw [← Scheme.Hom.comp_apply, hk, h]

/-- Two objects of a separated Deligne-Mumford stack with the same image in the coarse space
become isomorphic after a finite surjective cover. -/
theorem isom_finite_surjective_of_coarse {B : Scheme.{u}} (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (M : Over (AlgSpace.ofScheme.obj B)) (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : IsGeometricPointBijection X.X M.left π.left)
    (W : Scheme.{u}) (x y : X.X.toSchPseudofunctor.obj (.mk (op W)))
    (hxy : pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj x) =
      pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj y)) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ W), IsFinite g ∧ Surjective g ∧
      Nonempty ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x ≅
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) := by
  have hval : ∀ z : X.X.toSchPseudofunctor.obj (.mk (op W)),
      pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj
        ((((StackInGroupoids.yonedaEquiv W X.X).inverse.obj z).app ⟨op W⟩).toFunctor.obj
          (mapObj (𝟙 W)))) = pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj z) := by
    intro z
    rw [mapObj_eq]
    refine (coarsePt_map π.left (𝟙 W) z).trans ?_
    rw [op_id, M.left.obj.map_id]
    rfl
  obtain ⟨Z, g, iso, hg, hgs, hbase⟩ := isomPointwise_finite_surjective X hDM hSep M π hπ W
    ((StackInGroupoids.yonedaEquiv W X.X).inverse.obj x)
    ((StackInGroupoids.yonedaEquiv W X.X).inverse.obj y)
    ((hval x).trans (hxy.trans (hval y).symm))
  refine ⟨Z, g, hg, hgs, ?_⟩
  have h' := congrArg (fun r => r.app (op Z) (𝟙 Z)) hbase
  change (isomPointwiseToBase _ _).app _ (iso.hom.app (op Z) (𝟙 Z)) = 𝟙 Z ≫ g at h'
  generalize iso.hom.app (op Z) (𝟙 Z) = z at h'
  obtain ⟨q, i⟩ := z
  obtain rfl : q = g := (isomPointwiseToBase_app _ _ (op Z) ⟨q, i⟩).symm.trans
    (h'.trans (Category.id_comp g))
  rw [mapObj_eq] at i
  exact ⟨i⟩

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
public import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_family_reindex
import all HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
import all HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
import all HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.def.stack_layer.marked_curve_family_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

/-- On an affine test family of the marked-curve stack, renumbering by `σ` sends the underlying
marked curve family to the family reindexed by `σ`. -/
theorem familyOf_markedCurveStackReindex_obj {n : ℕ} (σ : Equiv.Perm (Fin n)) {T : Scheme.{u}}
    (x : MarkedCurveSections.Family n T) :
    familyOf (((markedCurveStackReindex.{u} n σ).app ⟨op T⟩).toFunctor.obj x) =
      (familyOf x).reindex σ := by
  rw [markedCurveStackReindex_app_obj n σ ⟨op T⟩ x, markedCurveFamiliesReindex_app n σ ⟨op T⟩,
    show (MarkedCurveSections.reindexFibreFunctor σ T).toCatHom.toFunctor =
      MarkedCurveSections.reindexFibreFunctor σ T from rfl,
    MarkedCurveSections.reindexFibreFunctor_obj σ T ((ShrinkHoms.inverse _).obj x)]
  rfl

/-- The total space of the reindexed family is the total space of the original family. -/
theorem familyOf_markedCurveStackReindex_space {n : ℕ} (σ : Equiv.Perm (Fin n)) {T : Scheme.{u}}
    (x : MarkedCurveSections.Family n T) :
    (familyOf (((markedCurveStackReindex.{u} n σ).app ⟨op T⟩).toFunctor.obj x)).space =
      (familyOf x).space := by
  rfl

/-- The `j`-th marking of the reindexed family is the `σ j`-th marking of the original family. -/
theorem familyOf_markedCurveStackReindex_marking {n : ℕ} (σ : Equiv.Perm (Fin n)) {T : Scheme.{u}}
    (x : MarkedCurveSections.Family n T) (j : Fin n) :
    HEq ((familyOf (((markedCurveStackReindex.{u} n σ).app ⟨op T⟩).toFunctor.obj x)).marking j)
      ((familyOf x).marking (σ j)) := by
  rfl

/-- For an arrow `t` between affine test families of the marked-curve stack, the total-space map
of the reindexed fibre morphism, composed with the first projection of the base change of the
renumbered target, equals that of the original fibre morphism. -/
theorem markedCurveStackReindex_fiberHom_fst {n : ℕ} (σ : Equiv.Perm (Fin n))
    {T₁ T₀ : Scheme.{u}} (x : MarkedCurveSections.Family n T₁) (y : MarkedCurveSections.Family n T₀)
    (t : (⟨T₁, x⟩ : (markedCurveStack.{u} n).CoGrothendieck) ⟶ ⟨T₀, y⟩) :
    let R := markedCurveStackReindex.{u} n σ
    let t' := (Pseudofunctor.CoGrothendieck.map R).map t
    HEq
      ((familyHom t'.fiber).left.hom ≫
        pullback.fst (familyOf ((R.app ⟨op T₀⟩).toFunctor.obj y)).space.hom.hom
          (AlgSpace.ofScheme.map t'.base).hom)
      ((familyHom t.fiber).left.hom ≫
        pullback.fst (familyOf y).space.hom.hom
          (AlgSpace.ofScheme.map t.base).hom) := by
  apply heq_of_eq
  change (familyHom (((markedCurveStackReindex.{u} n σ).app ⟨op T₁⟩).toFunctor.map t.fiber ≫
      ((markedCurveStackReindex.{u} n σ).naturality (t.base.op.toLoc)).hom.toNatTrans.app y)).left.hom ≫
      pullback.fst ((familyOf y).reindex σ).space.hom.hom
        (AlgSpace.ofScheme.map t.base).hom = _
  rw [familyHom_comp_left_hom_aux]
  rw [Category.assoc]
  congr 1
  · change (familyHom ((MarkedCurveSections.reindexFamilyFunctor σ T₁).map t.fiber)).left.hom =
      (familyHom t.fiber).left.hom
    unfold familyHom MarkedCurveSections.reindexFamilyFunctor
    simp only [Functor.comp_map]
    rw [shrinkHoms_inverse_map_functor_map]
    rw [MarkedCurveSections.reindexFibreFunctor_map_left_hom]
    rw [show congrArg (fun Z : (markedCurveFamilies.{u} n).obj ⟨op T₁⟩ => Z.obj.of.space.left.obj)
          (MarkedCurveSections.reindexFibreFunctor_obj σ T₁ x) = rfl from Subsingleton.elim _ _]
    rw [show congrArg (fun Z : (markedCurveFamilies.{u} n).obj ⟨op T₁⟩ => Z.obj.of.space.left.obj)
          (MarkedCurveSections.reindexFibreFunctor_obj σ T₁
            (((markedCurveStack.{u} n).map t.base.op.toLoc).toFunctor.obj y)) = rfl from
        Subsingleton.elim _ _]
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  · unfold familyHom
    rw [markedCurveStackReindex_naturality_hom_app]
    rw [shrinkHoms_inverse_map_functor_map]
    rw [Cat.Hom.toNatIso_hom]
    change (((markedCurveFamiliesReindexNatIso n σ (t.base.op.toLoc)).hom.app y).hom.iso.hom.1.left.hom) ≫
        pullback.fst ((familyOf y).reindex σ).space.hom.hom
          (AlgSpace.ofScheme.map t.base).hom =
      pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    rw [markedCurveFamiliesReindexNatIso_hom_app]
    rw [eqToIso.hom]
    rw [markedCurveFamilies_eqToHom_left_hom]
    rw [show congrArg (fun Z : (markedCurveFamilies.{u} n).obj ⟨op T₁⟩ => Z.obj.of.space.left.obj)
          (reindexFibrePullObjEq n σ (t.base.op.toLoc) y) = rfl from Subsingleton.elim _ _]
    simp only [eqToHom_refl, Category.id_comp]

/-- The lifts of the reindexed family at the `j`-th marking are the lifts of the original
family at the `σ j`-th marking, on the nose. -/
def lifts_markedCurveStackReindex_equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n)
    {R : CommRingCat.{u}} (x : MarkedCurveSections.Family n (Spec R)) (N : ModuleCat.{u} R) :
    markedCurveInfinitesimalLifts
        (familyOf (((markedCurveStackReindex.{u} n σ).app ⟨op (Spec R)⟩).toFunctor.obj x)) j N ≃
      markedCurveInfinitesimalLifts (familyOf x) (σ j) N where
  toFun v := ⟨v.1, v.2⟩
  invFun v := ⟨v.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pulling a family of bijections from sections to infinitesimal lifts along the reindexing by
`σ` gives a family of bijections for the pullback module, natural in the affine test family and
in square-zero extensions. -/
theorem reindex_lifts_exists
    {n : ℕ} (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)
    (σ : Equiv.Perm (Fin n)) (j : Fin n)
    (C : StackFiniteLocallyFreeModule (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids))
    (hC : IsPrestableMarkedCotangentRepresentation j hG hS C) :
    let C' := stackFiniteLocallyFree_pullback (Z := ⟨markedCurveStack n, hG, hS⟩)
      (Y := ⟨markedCurveStack n, hG, hS⟩) (markedCurveStackReindex.{u} n σ) C
    let obj {R : CommRingCat.{u}} (x : MarkedCurveSections.Family n (Spec R)) : (markedCurveStack n).CoGrothendieck :=
      ⟨Spec R, x⟩
    let sections {R : CommRingCat.{u}} (x : MarkedCurveSections.Family n (Spec R)) : ModuleCat.{u} R :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (C'.carrier.val.obj (op (obj x)))
    letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    ∃ e : ∀ (R : CommRingCat.{u}) (x : MarkedCurveSections.Family n (Spec R)) (N : ModuleCat.{u} R),
        (sections x ⟶ N) ≃ markedCurveInfinitesimalLifts (familyOf x) (σ j) N,
      ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : MarkedCurveSections.Family n (Spec A)) (y : MarkedCurveSections.Family n (Spec R))
        (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
        (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
        (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
        (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
        ∀ (ω : sections y ⟶ N) (ω' : sections x ⟶ P),
          (∀ a, ω' (C'.carrier.val.map t.op a) = (g (TrivSqZeroExt.inr (ω a))).snd) →
          let arrow := (familyHom t.fiber).left.hom ≫
            pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
          arrow.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) (e A x P ω').val =
            (familyOf y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op (e R y N ω).val := by
  dsimp only
  obtain ⟨_, e, hnat⟩ := (isPrestableMarkedCotangentRepresentation_iff j hG hS).mp hC
  let Rstack := markedCurveStackReindex.{u} n σ
  let e' : ∀ (R : CommRingCat.{u}) (x : MarkedCurveSections.Family n (Spec R)) (N : ModuleCat.{u} R),
      ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
          ((stackFiniteLocallyFree_pullback (Z := ⟨markedCurveStack n, hG, hS⟩)
            (Y := ⟨markedCurveStack n, hG, hS⟩) Rstack C).carrier.val.obj
            (op (⟨Spec R, x⟩ : (markedCurveStack n).CoGrothendieck))) ⟶ N) ≃
        markedCurveInfinitesimalLifts (familyOf x) (σ j) N :=
    fun R x N =>
      (e R ((Rstack.app ⟨op (Spec R)⟩).toFunctor.obj x) N).trans
        (lifts_markedCurveStackReindex_equiv σ j x N)
  refine ⟨e', ?_⟩
  intro R A f x y t ht N P g hg1 hg2 ω ω' h
  let x' : MarkedCurveSections.Family n (Spec A) := (Rstack.app ⟨op (Spec A)⟩).toFunctor.obj x
  let y' : MarkedCurveSections.Family n (Spec R) := (Rstack.app ⟨op (Spec R)⟩).toFunctor.obj y
  let t' : (⟨Spec A, x'⟩ : (markedCurveStack.{u} n).CoGrothendieck) ⟶ ⟨Spec R, y'⟩ :=
    (Pseudofunctor.CoGrothendieck.map Rstack).map t
  have ht' : t'.base = Spec.map f := ht
  have h' : ∀ a, ω' (C.carrier.val.map t'.op a) =
      (g (TrivSqZeroExt.inr (ω a))).snd := h
  have hCnat := hnat f x' y' t' ht' N P g hg1 hg2 ω ω' h'
  have hstep : (familyHom t'.fiber).left.hom ≫
        pullback.fst (familyOf y').space.hom.hom (AlgSpace.ofScheme.map t'.base).hom =
      (familyHom t.fiber).left.hom ≫
        pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom :=
    eq_of_heq (markedCurveStackReindex_fiberHom_fst σ x y t)
  dsimp only at hCnat
  rw [hstep] at hCnat
  dsimp only [e'] at hCnat ⊢
  exact hCnat

end HodgeAtoms.Stack

end

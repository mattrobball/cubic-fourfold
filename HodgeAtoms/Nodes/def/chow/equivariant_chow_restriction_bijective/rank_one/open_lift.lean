module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.equiv_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.open_complement
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.open_complement
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_cover
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A map `v` to a stack `Q` that factors through a separated Deligne–Mumford stack of finite type
lifts through an open immersion `j` into `Q` if its points lie in the image of `j`. -/
theorem exists_lift_through_open {B : Scheme.{u}} {U V : StackOver B}
    (hV : IsSeparatedDMFiniteType V) (v : StackOver.Hom U V) {A Q : StackInGroupoids.{u}}
    (m : StackInGroupoids.Hom V.X Q) (j : StackInGroupoids.Hom A Q)
    (hj : representableOpenImmersion Q.toSchPseudofunctor A.toSchPseudofunctor j)
    (hp : ∀ x, stackPointsMap m (stackPointsMap v.left x) ∈ Set.range (stackPointsMap j)) :
    ∃ a : StackInGroupoids.Hom U.X A,
      Nonempty (@Iso (U.X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (a.vcomp j) (v.left.vcomp m)) := by
  let W : StackInGroupoids.{u} := twoFibreProductStack m j
  let p : StackInGroupoids.Hom W V.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m j
  let r : StackInGroupoids.Hom W A := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m j
  have hsq : IsTwoCartesian p r m j := stackTwoFibreProductCartesianCell_isTwoCartesian m j
  let W' : StackOver B := ⟨W, p.vcomp V.toBase⟩
  let p' : StackOver.Hom W' V := Over.homMk p rfl
  obtain ⟨Z, e, he, ⟨c₁⟩, -⟩ := torsorOpenBundle_openComplement_exists hV p'
    (representableOpenImmersion_of_twoCartesian hsq hj)
  obtain ⟨e', -, ⟨c₂⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  let i := (Z.openComplement V).2.left
  have hlift : ∀ x, stackPointsMap v.left x ∉
      Set.range (stackPointsMap (Z.inclusionOver V).left) := by
    intro x
    have h1 : stackPointsMap v.left x ∈ Set.range (stackPointsMap p) := by
      obtain ⟨b, hb⟩ := hp x
      exact mem_range_stackPointsMap_of_isTwoCartesian (isTwoCartesian_swap hsq) b _ hb
    obtain ⟨w, hw⟩ := h1
    have h2 : stackPointsMap v.left x ∈ Set.range (stackPointsMap i) := by
      refine ⟨stackPointsMap e.left w, ?_⟩
      exact (stackPointsMap_vcomp_apply e.left i w).symm.trans
        ((congrFun (stackPointsMap_eq_of_nonempty_iso ⟨c₁⟩) w).trans hw)
    rw [range_openComplement_eq V Z] at h2
    exact h2
  obtain ⟨u, hu⟩ := liftOpenComplement_of_points Z v hlift
  obtain ⟨cell⟩ := hsq.twoCell
  let u₀ : StackInGroupoids.Hom U.X (Z.openComplement V).1.X := u.left
  let e₀ : StackInGroupoids.Hom (Z.openComplement V).1.X W := e'.left
  let e₁ : StackInGroupoids.Hom W (Z.openComplement V).1.X := e.left
  have c₃ : @Iso ((Z.openComplement V).1.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e₀.vcomp p) i :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e₀ c₁.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) e₀ e₁ i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c₂ i ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) i
  have c₄ : @Iso (U.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (u₀.vcomp i) v.left := eqToIso hu
  refine ⟨(u₀.vcomp e₀).vcomp r, ⟨?_⟩⟩
  exact Bicategory.associator (B := SchPseudofunctor.{u}) (u₀.vcomp e₀) r j ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (u₀.vcomp e₀) cell.symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) (u₀.vcomp e₀) p m).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (Bicategory.associator (B := SchPseudofunctor.{u}) u₀ e₀ p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u₀ c₃ ≪≫ c₄) m

/-- In a 2-Cartesian square, objects with isomorphic images come from an object of the apex. -/
theorem IsTwoCartesian.exists_obj_of_iso {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom) {W : Scheme.{u}}
    (b : B.toSchPseudofunctor.obj ⟨op W⟩) (c : C.toSchPseudofunctor.obj ⟨op W⟩)
    (e : (right.app ⟨op W⟩).toFunctor.obj b ≅ (bottom.app ⟨op W⟩).toFunctor.obj c) :
    ∃ a : A.toSchPseudofunctor.obj ⟨op W⟩,
      Nonempty ((top.app ⟨op W⟩).toFunctor.obj a ≅ b) ∧
      Nonempty ((left.app ⟨op W⟩).toFunctor.obj a ≅ c) := by
  let y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} right bottom).obj ⟨op W⟩ :=
    Limits.CategoricalPullback.mk b c e
  obtain ⟨cell, hE⟩ := hsq.exists_lift_isEquivalence
  have := hE (op W)
  let l := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left cell).app
    ⟨op W⟩).toFunctor
  exact ⟨l.objPreimage y,
    ⟨((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} right bottom).app ⟨op W⟩).toFunctor.mapIso
      (l.objObjPreimageIso y)⟩,
    ⟨((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} right bottom).app ⟨op W⟩).toFunctor.mapIso
      (l.objObjPreimageIso y)⟩⟩

/-- If the closed image of `s` is the base change of the closed image of `z` along `m`, then the
open complements form a 2-Cartesian square over `m`. -/
theorem exists_openComplement_square {B : Scheme.{u}} {M V P Q : StackOver B}
    (s : StackOver.Hom M V) (z : StackOver.Hom P Q) (m : StackOver.Hom V Q)
    (a : StackInGroupoids.Hom M.X P.X) (hsq : IsTwoCartesian a s.left z.left m.left)
    (Z : ClosedSubstack Q.X) (Z₀ : ClosedSubstack V.X)
    (hZ : ∀ (W : Scheme.{u}) (x : Q.X.toSchPseudofunctor.obj ⟨op W⟩),
      Z.objects.prop ⟨op W⟩ x ↔ ∃ y : P.X.toSchPseudofunctor.obj ⟨op W⟩,
        Nonempty ((z.left.app ⟨op W⟩).toFunctor.obj y ≅ x))
    (hZ₀ : ∀ (W : Scheme.{u}) (x : V.X.toSchPseudofunctor.obj ⟨op W⟩),
      Z₀.objects.prop ⟨op W⟩ x ↔ ∃ y : M.X.toSchPseudofunctor.obj ⟨op W⟩,
        Nonempty ((s.left.app ⟨op W⟩).toFunctor.obj y ≅ x)) :
    ∃ mU : StackOver.Hom (Z₀.openComplement V).1 (Z.openComplement Q).1,
      IsTwoCartesian mU.left (Z₀.openComplement V).2.left (Z.openComplement Q).2.left m.left := by
  refine exists_openComplement_isTwoCartesian V Q m Z Z₀ fun W x => ?_
  refine (hZ₀ W x).trans (Iff.trans ?_ (hZ W ((m.left.app ⟨op W⟩).toFunctor.obj x)).symm)
  constructor
  · rintro ⟨y, ⟨i⟩⟩
    obtain ⟨cell⟩ := hsq.twoCell
    have c := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op W⟩)).app y
    exact ⟨(a.app ⟨op W⟩).toFunctor.obj y, ⟨c ≪≫ (m.left.app ⟨op W⟩).toFunctor.mapIso i⟩⟩
  · rintro ⟨y, ⟨i⟩⟩
    obtain ⟨w, -, hw⟩ := hsq.exists_obj_of_iso y x i
    exact ⟨w, hw⟩

end HodgeAtoms.Stack

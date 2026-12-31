module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.curve_reindex.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_families.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- Base change of a reindexed curve family and reindexing of a base-changed family agree
definitionally once the sealed definitions are unfolded. -/
lemma curveRestrictReindexObjEq_aux (n : ℕ) (σ : Equiv.Perm (Fin n)) {a b : Scheme.{u}ᵒᵖ}
    (f : a ⟶ b) (X : Curve n a.unop) :
    (restrictCurve f n ⋙ reindexCurveFunctor σ b.unop).obj X =
      (reindexCurveFunctor σ a.unop ⋙ restrictCurve f n).obj X := by
  rfl

/-- Unfolding equation for the total-space comparison of a reindexed family and the original
family. -/
lemma reindexFamilyFunctor_map_familyHom_left_hom_aux (n : ℕ) (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) {X Y : Family n T} (ψ : X ⟶ Y) :
    (familyHom ((reindexFamilyFunctor σ T).map ψ)).left.hom =
      eqToHom (congrArg (fun S => S.left.obj)
        (reindexFamilyFunctor_obj_space σ T X)) ≫
      (familyHom ψ).left.hom ≫
      eqToHom (congrArg (fun S => S.left.obj)
        (reindexFamilyFunctor_obj_space σ T Y)).symm := by
  unfold familyHom reindexFamilyFunctor
  simp only [Functor.comp_map]
  rw [shrinkHoms_inverse_map_functor_map]
  rw [MarkedCurveSections.reindexFibreFunctor_map_left_hom]

/-- Unfolding of the underlying functor of `curvePseudofunctor n` at a base morphism. -/
lemma curvePseudofunctor_map_toFunctor (n : ℕ)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) :
    ((curvePseudofunctor.{u} n).map f).toFunctor = restrictCurve f.as n :=
  rfl

/-- On a morphism of curves, base change acts by the base-change functor of the underlying
marked curve stack on the family component. -/
lemma restrictCurve_map_hom (n : ℕ) {a b : Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    {X Y : Curve n a.unop} (φ : X ⟶ Y) :
    ((restrictCurve f n).map φ).hom =
      (((markedCurveStack n).map f.toLoc).toFunctor.map φ.hom) :=
  rfl

/-- On underlying marked curve families, reindexing a curve element's family is reindexing the
underlying family element. -/
lemma familyOf_reindexCurveFunctor_obj (n : ℕ) (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) (X : Curve n T) :
    familyOf ((reindexCurveFunctor σ T).obj X).obj =
      familyOf ((reindexFamilyFunctor σ T).obj X.obj) := by
  rw [MarkedCurveSections.reindexCurveFunctor_obj_obj]

/-- Unfolding of the family underlying a shrunk family after reindexing: it is the unshrunk
reindexing of the underlying family. -/
lemma familyOf_reindexFamilyFunctor_obj (n : ℕ) (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) (X : Family n T) :
    familyOf ((reindexFamilyFunctor σ T).obj X) =
      ((reindexFibreFunctor σ T).obj
        ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩)).obj X)).obj.of := by
  unfold familyOf reindexFamilyFunctor
  simp only [Functor.comp_obj, ShrinkHoms.inverse_obj, ShrinkHoms.functor_obj,
    ShrinkHoms.to_from, ShrinkHoms.from_to]

/-- The underlying total-space map of the identity of a shrunk marked curve family. -/
lemma familyHom_id_left_hom_aux {n : ℕ} {T : Scheme.{u}} (X : Family n T) :
    (familyHom (𝟙 X)).left.hom = 𝟙 _ := by
  unfold familyHom
  erw [CategoryTheory.Functor.map_id]
  rfl

/-- The underlying total-space map of a shrunk family morphism, unfolded to the inverse
shrink transport. -/
lemma familyHom_left_hom_aux {n : ℕ} {T : Scheme.{u}} {X Y : Family n T} (f : X ⟶ Y) :
    (familyHom f).left.hom =
      (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩)).map f).hom.iso.hom.1.left.hom) :=
  rfl

/-- On large marked curve families, inverse shrinking of a reindexed family is reindexing of
the inverse-shrunk family. -/
lemma inverse_obj_reindexFamilyFunctor_obj (n : ℕ) (σ : Equiv.Perm (Fin n))
    (T : Scheme.{u}) (X : Family n T) :
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩)).obj
        ((reindexFamilyFunctor σ T).obj X)) =
      (reindexFibreFunctor σ T).obj
        ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩)).obj X) := by
  unfold reindexFamilyFunctor
  simp only [Functor.comp_obj, ShrinkHoms.inverse_obj, ShrinkHoms.functor_obj,
    ShrinkHoms.to_from, ShrinkHoms.from_to]

/-- On large marked curve families, inverse shrinking of base change on the marked curve stack
is base change of the inverse-shrunk family. -/
lemma inverse_obj_markedCurveStack_map (n : ℕ)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (X : (markedCurveStack n).obj a) :
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj b)).obj
        (((markedCurveStack n).map f).toFunctor.obj X)) =
      ((markedCurveFamilies n).map f).toFunctor.obj
        ((ShrinkHoms.inverse ((markedCurveFamilies n).obj a)).obj X) := by
  unfold markedCurveStack Pseudofunctor.shrinkHoms
  simp only [Functor.toCatHom_toFunctor, CategoryTheory.Cat.Hom.comp_toFunctor,
    Functor.comp_obj, ShrinkHoms.inverse_obj, ShrinkHoms.functor_obj,
    ShrinkHoms.to_from, ShrinkHoms.from_to]

/-- Applying base change to a locally discrete morphism does not depend on whether we read
its underlying morphism before or after converting it to a locally discrete morphism. -/
lemma algSpaceMap_toLoc_as {a b : Scheme.{u}ᵒᵖ} (f : a ⟶ b) :
    InducedCategory.Hom.hom (AlgSpace.ofScheme.map (f.toLoc.as).unop) =
      InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.unop) := by
  rw [Quiver.Hom.toLoc_as]

/-- Equal proofs of an object equality induce the same `eqToHom`. -/
lemma eqToHom_proof_irrel {C : Type*} [Category C] {X Y : C} (h₁ h₂ : X = Y) :
    eqToHom h₁ = eqToHom h₂ := by
  rw [Subsingleton.elim h₁ h₂]

/-- Equality of morphisms between shrunk marked curve families follows from equality of
their underlying total-space maps. -/
lemma family_morphism_ext_left_aux {n : ℕ} {T : Scheme.{u}} {X Y : Family n T} {f g : X ⟶ Y}
    (h : (familyHom f).left.hom = (familyHom g).left.hom) : f = g := by
  apply (ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩)).map_injective
  apply markedCurveFamilies_hom_ext
  exact h

/-- The underlying total-space map of a composite of shrunk marked curve family morphisms is
the composite of the total-space maps. -/
lemma familyHom_comp_left_hom_aux {n : ℕ} {T : Scheme.{u}} {X Y Z : Family n T}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (familyHom (f ≫ g)).left.hom = (familyHom f).left.hom ≫ (familyHom g).left.hom := by
  unfold familyHom
  rw [Functor.map_comp]
  exact markedCurveFamilies_comp_left_hom _ _

/-- The underlying total-space map of an equality of marked curve families is the induced
`eqToHom` on total spaces. -/
lemma familyHom_eqToHom_aux {n : ℕ} {T : Scheme.{u}} {X Y : Family n T} (h : X = Y) :
    (familyHom (eqToHom h)).left.hom =
      eqToHom (congrArg (fun Z : Family n T => (familyOf Z).space.left.obj) h) := by
  subst h
  simp only [eqToHom_refl]
  unfold familyHom
  erw [CategoryTheory.Functor.map_id]
  rfl

/-- The underlying total-space map of base change on the marked curve stack is the pullback
map of the underlying spaces. -/
lemma markedCurveStack_map_familyHom_left_hom_aux (n : ℕ)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    {X Y : (markedCurveStack n).obj a} (ψ : X ⟶ Y) :
    (familyHom (((markedCurveStack n).map f).toFunctor.map ψ)).left.hom =
      pullback.map (familyOf X).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.as.unop))
        (familyOf Y).space.hom.hom
        (InducedCategory.Hom.hom (AlgSpace.ofScheme.map f.as.unop))
        (familyHom ψ).left.hom (𝟙 _) (𝟙 _)
        (by
          rw [Category.comp_id]
          exact (congrArg (·.hom) (Over.w (familyHom ψ))).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  let F := markedCurveFamilies.{u} n
  change ((((ShrinkHoms.inverse (F.obj b)).map ((ShrinkHoms.functor (F.obj b)).map
    ((F.map f).toFunctor.map ((ShrinkHoms.inverse (F.obj a)).map ψ)))).hom.iso.hom.1).left).hom = _
  rw [shrinkHoms_inverse_map_functor_map]
  rfl

/-- Naturality of the object-level comparison for the reindexing of the universal curve. -/
lemma curveRestrictReindexNatIso_naturality_aux (n : ℕ) (σ : Equiv.Perm (Fin n))
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b)
    {X Y : (curvePseudofunctor.{u} n).obj a} (φ : X ⟶ Y) :
    ((curvePseudofunctor.{u} n).map f ≫
        (reindexCurveFunctor σ b.as.unop).toCatHom).toFunctor.map φ ≫
      (eqToIso (curveRestrictReindexObjEq_aux n σ f.as Y)).hom =
    (eqToIso (curveRestrictReindexObjEq_aux n σ f.as X)).hom ≫
      ((reindexCurveFunctor σ a.as.unop).toCatHom ≫
        (curvePseudofunctor.{u} n).map f).toFunctor.map φ := by
  cases curveRestrictReindexObjEq_aux n σ f.as Y
  cases curveRestrictReindexObjEq_aux n σ f.as X
  simp only [CategoryTheory.eqToIso.hom, eqToHom_refl, Category.id_comp, Category.comp_id]
  apply Functor.Elements.hom_ext
  rw [Functor.Elements.comp_hom]
  rw [Functor.Elements.id_hom]
  apply family_morphism_ext_left_aux
  cases familyOf_reindexCurveFunctor_obj n σ (unop a.as) X
  cases familyOf_reindexCurveFunctor_obj n σ (unop a.as) Y
  cases familyOf_reindexFamilyFunctor_obj n σ (unop a.as) X.obj
  cases familyOf_reindexFamilyFunctor_obj n σ (unop a.as) Y.obj
  cases MarkedCurveSections.reindexCurveFunctor_obj_obj σ (unop a.as) X
  cases MarkedCurveSections.reindexCurveFunctor_obj_obj σ (unop a.as) Y
  cases MarkedCurveSections.reindexCurveFunctor_obj_obj σ (unop b.as) ((restrictCurve f.as n).obj X)
  cases MarkedCurveSections.reindexCurveFunctor_obj_obj σ (unop b.as) ((restrictCurve f.as n).obj Y)
  cases inverse_obj_reindexFamilyFunctor_obj n σ (unop a.as) X.obj
  cases inverse_obj_reindexFamilyFunctor_obj n σ (unop a.as) Y.obj
  cases algSpaceMap_toLoc_as f.as
  have hlarge := congrArg (fun ψ => ψ.hom.iso.hom.1.left.hom)
    (markedCurveFamiliesReindex_naturality n σ f
      (X := (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj a)).obj X.obj)
      (Y := (ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj a)).obj Y.obj)
      ((ShrinkHoms.inverse ((markedCurveFamilies.{u} n).obj a)).map φ.hom))
  simp only [Quiver.Hom.toLoc_as, algSpaceMap_toLoc_as,
    CategoryTheory.LocallyDiscrete.mk_as, Opposite.op_unop,
    Functor.Elements.comp_hom, Functor.Elements.id_hom,
    CategoryTheory.Cat.Hom.comp_toFunctor,
    CategoryTheory.Functor.comp_map, Functor.toCatHom_toFunctor,
    curvePseudofunctor_map_toFunctor,
    restrictCurve_map_hom, MarkedCurveSections.familyOf,
    MarkedCurveSections.reindexCurveFunctor_map_hom,
    MarkedCurveSections.reindexCurveFunctor_obj_obj,
    familyOf_reindexCurveFunctor_obj, familyOf_reindexFamilyFunctor_obj,
    inverse_obj_reindexFamilyFunctor_obj,
    familyHom_comp_left_hom_aux, familyHom_eqToHom_aux,
    familyHom_id_left_hom_aux,
    reindexFamilyFunctor_map_familyHom_left_hom_aux,
    markedCurveStack_map_familyHom_left_hom_aux,
    MarkedCurveSections.reindexFibreFunctor_map_left_hom,
    markedCurveFamiliesPullbackMapLeftHom,
    markedCurveFamilies_comp_left_hom,
    markedCurveFamilies_eqToHom_left_hom,
    markedCurveFamilies_id_left_hom,
    CategoryTheory.eqToIso.hom,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id, eqToHom_proof_irrel] at hlarge ⊢
  simp only [familyHom_left_hom_aux] at hlarge ⊢
  exact hlarge

end HodgeAtoms.Stack

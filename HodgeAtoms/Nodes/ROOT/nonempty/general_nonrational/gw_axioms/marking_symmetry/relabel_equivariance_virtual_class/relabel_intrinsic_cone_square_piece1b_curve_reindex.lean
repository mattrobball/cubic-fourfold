module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.identity_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.composition_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.relabel_space

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- The strong self-transformation of the universal marked curve over `markedCurveStack n`
given by renumbering the markings by `σ`: on each fibre it is `reindexCurveFunctor σ`,
keeping the underlying curve and the extra section. -/
noncomputable def curvePseudofunctorReindex (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MarkedCurveSections.curvePseudofunctor.{u} n ⟶
      MarkedCurveSections.curvePseudofunctor.{u} n :=
  { app := fun b => (MarkedCurveSections.reindexCurveFunctor σ b.as.unop).toCatHom
    naturality := fun {a b} f => curvePseudofunctorReindexNatIso n σ f
    naturality_naturality := fun {a b} {f g} η => by
      obtain rfl := LocallyDiscrete.eq_of_hom η
      obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
      rw [PrelaxFunctor.map₂_id, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
        Category.id_comp, Category.comp_id]
    naturality_id := fun a => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext X
      change MarkedCurveSections.Curve n (unop a.as) at X
      apply Functor.Elements.hom_ext
      apply family_morphism_ext_left_aux
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
        Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, eqToIso.hom, eqToHom_refl,
        Category.comp_id, Category.id_comp]
      rw [curvePseudofunctorReindexNatIso_hom_app]
      rw [Functor.Elements.comp_hom]
      simp only [eqToIso.hom, Functor.Elements.eqToHom_hom]
      rw [familyHom_comp_left_hom_aux, familyHom_eqToHom_aux]
      rw [curvePseudofunctor_mapId_hom_app]
      rw [curveId_hom_app_familyHom_left_hom n a
        ((reindexCurveFunctor σ (unop a.as)).obj X)]
      rw [reindexCurveFunctor_map_familyHom_left_hom n σ (unop a.as)
        (((curvePseudofunctor n).mapId a).hom.toNatTrans.app X)]
      rw [curvePseudofunctor_mapId_hom_app]
      rw [curveId_hom_app_familyHom_left_hom n a X]
      apply eq_of_heq
      simp only [eqToHom_comp_heq_iff, heq_comp_eqToHom_iff, heq_eqToHom_comp_iff]
      have hspace : (familyOf ((reindexCurveFunctor σ (unop a.as)).obj X).obj).space =
          (familyOf X.obj).space :=
        (congrArg (fun Z : MarkedCurveFamily (unop a.as) n => Z.space)
          (familyOf_reindexCurveFunctor_obj n σ (unop a.as) X)).trans
          (reindexFamilyFunctor_obj_space σ (unop a.as) X.obj)
      have aux {A B : SchemePresheaf.{u}} {p : A ⟶ (AlgSpace.ofScheme.obj a.as.unop).obj} {q : B ⟶ (AlgSpace.ofScheme.obj a.as.unop).obj}
          (h : A = B) (hp : HEq p q) :
          HEq (pullback.fst p (AlgSpace.ofScheme.map (𝟙 a.as.unop)).hom)
            (pullback.fst q (AlgSpace.ofScheme.map (𝟙 a.as.unop)).hom) := by
        subst h
        cases hp
        rfl
      exact aux (congrArg (fun S => S.left.obj) hspace)
        (by exact (show ∀ {X Y : Over (AlgSpace.ofScheme.obj a.as.unop)},
          X = Y → HEq X.hom.hom Y.hom.hom from by rintro X Y rfl; rfl) hspace)
    naturality_comp := fun {a b c} f g => by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext X
      apply Functor.Elements.hom_ext
      apply family_morphism_ext_left_aux
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor,
        eqToIso.hom, eqToHom_refl, Category.comp_id, Category.id_comp]
      rw [curvePseudofunctorReindexNatIso_hom_app]
      simp only [curvePseudofunctorReindexNatIso_hom_app]
      simp only [eqToIso.hom, eqToHom_map, eqToHom_trans]
      rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom]
      simp only [Functor.Elements.eqToHom_hom]
      rw [familyHom_comp_left_hom_aux, familyHom_comp_left_hom_aux,
        familyHom_eqToHom_aux, Functor.Elements.eqToHom_hom, familyHom_eqToHom_aux]
      rw [curvePseudofunctor_mapComp_hom_app, curveComp_hom_app_familyHom_left_hom n f g
        ((reindexCurveFunctor σ (unop a.as)).obj X)]
      rw [reindexCurveFunctor_map_familyHom_left_hom n σ (unop c.as)
        (((curvePseudofunctor n).mapComp f g).hom.toNatTrans.app X)]
      rw [curvePseudofunctor_mapComp_hom_app, curveComp_hom_app_familyHom_left_hom n f g X]
      have hspace : (familyOf ((reindexCurveFunctor σ (unop a.as)).obj X).obj).space =
          (familyOf X.obj).space :=
        (congrArg (fun Z : MarkedCurveFamily (unop a.as) n => Z.space)
          (familyOf_reindexCurveFunctor_obj n σ (unop a.as) X)).trans
          (reindexFamilyFunctor_obj_space σ (unop a.as) X.obj)
      have hh := heq_of_eq (pullback_comp_conj_eqToHom f.as.unop g.as.unop
        (familyOf X.obj) (familyOf ((reindexCurveFunctor σ (unop a.as)).obj X).obj) hspace.symm)
      apply eq_of_heq
      simp only [Category.assoc, eqToHom_trans, eqToHom_comp_heq_iff,
        heq_comp_eqToHom_iff, heq_eqToHom_comp_iff, comp_eqToHom_heq_iff] at hh ⊢
      exact hh }

end HodgeAtoms.Stack

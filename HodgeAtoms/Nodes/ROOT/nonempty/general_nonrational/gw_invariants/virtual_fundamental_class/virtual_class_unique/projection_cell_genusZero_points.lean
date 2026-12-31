module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.existsSchemeModelSquare_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.genusZero_rational_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projectiveLine_cell_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lifted_cell
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_chartwise.common_chart

public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- For a morphism from a DM stack to a separated finite type complex DM stack with scheme fibres that are prestable of genus zero at every geometric point, a cell between two composites to an algebraic stack is natural over every arrow between the projected geometric points, even when the arrow has no chosen lift. -/
theorem projection_cell_genusZero_points
    {M : StackOver (Spec (.of ℂ))} {U B : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M.X)
    (p p' : St M.X ⟶ St B)
    (δ : (π ≫ p : St U ⟶ St B) ≅ π ≫ p')
    (hM : IsSeparatedDMFiniteType M) (hU : IsDeligneMumford U) (hB : IsAlgebraicStack B)
    (hf : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (t : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π t) (D : Scheme.{0}) (d : D ⟶ Spec (.of k)) (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ PrestableFamily d ∧ GenusZero d) :
    ∀ (k : Type) [Field k] [IsAlgClosed k],
      let T : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (.of k))⟩
      ∀ (x y : (St U).obj T)
        (a : (π.app T).toFunctor.obj x ⟶ (π.app T).toFunctor.obj y),
        (p.app T).toFunctor.map a ≫ (δ.hom.as.app T).toNatTrans.app y =
          (δ.hom.as.app T).toNatTrans.app x ≫ (p'.app T).toFunctor.map a := by
  intro K hk ha T x y a
  let S := Spec (.of K)
  let z := (π.app T).toFunctor.obj y
  let t : StackInGroupoids.Hom (schemeStack S) M.X :=
    Pseudofunctor.yonedaPullbackObj.{1} (St M.X) S z
  let o := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op S)).symm (𝟙 S)
  have e : z ≅ (t.app T).toFunctor.obj o :=
    ((Pseudofunctor.yonedaCounitIso.{1} (St M.X) S).app z).symm
  obtain ⟨R, D, d, i, hi, hd, hg⟩ := hf K t
  obtain ⟨k, ⟨sq⟩⟩ := existsSchemeModelSquare_over π t R d i hi
  obtain ⟨c, hc⟩ := projection_cell_transfer sq.comm p p' δ
  refine projection_cell_lifted sq p p' δ T ?_ x y (asIso a) o e
  intro m n l
  apply (hc T m n l).mp
  let b : St (schemeStack S) ⟶ St B := t ≫ p
  let b' : St (schemeStack S) ⟶ St B := t ≫ p'
  obtain ⟨Q, _⟩ := (hB.diagonal S b).2.2 S b'
  let w := TauCeti.Stack.twoFiberProduct.lift b b' (schemeStackMap d) (schemeStackMap d) c
  let F : (S ⟶ D) → Q.space.obj (op S) :=
    fun r => Q.pointOf (b := op S) ((w.app T).toFunctor.obj (schemePt r))
  have hF : ∀ (r s : S ⟶ D), r ≫ d = s ≫ d → F r = F s := by
    refine genusZero_rational_chain d hg F ?_
    intro j r hj u v hu hv
    have h : ((schemeStackMap d).app T).toFunctor.obj (schemePt (u ≫ j)) =
        ((schemeStackMap d).app T).toFunctor.obj (schemePt (v ≫ j)) := by
      erw [schemeStackMap_obj_schemePt, schemeStackMap_obj_schemePt,
        Category.assoc, Category.assoc, hj, ← Category.assoc, hu, ← Category.assoc, hv]
    apply Q.pointOf_eq_iff.mpr
    exact ⟨Limits.CategoricalPullback.mkIso (eqToIso h) (eqToIso h)
      (projectiveLine_cell_constant d hB b b' c j r hj u v hu hv (eqToHom h))⟩
  let r := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) (op S) m
  let s := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) (op S) n
  have hr : m = schemePt r := eq_schemePt_objEquiv (V := D) (op S) m
  have hs : n = schemePt s := eq_schemePt_objEquiv (V := D) (op S) n
  revert l
  rw [hr, hs]
  intro l
  have hrs : r ≫ d = s ≫ d := by
    rw [schemeStackMap_obj_schemePt, schemeStackMap_obj_schemePt] at l
    exact eq_of_hom_schemePt l
  obtain ⟨q⟩ := Q.pointOf_eq_iff.mp (hF r s hrs)
  have hq := q.hom.w
  rw [schemeFibre_hom_ext q.hom.fst l, schemeFibre_hom_ext q.hom.snd l] at hq
  exact hq

end HodgeAtoms.Stack

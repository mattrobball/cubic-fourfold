module
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.map_comp

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack Bicategory
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

theorem seidelCurveMark {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : D.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (i : Fin n) :
    let ρ : pull(a,q).toSchPseudofunctor ⟶ C.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd a q
    ∃ (t : B.toSchPseudofunctor ⟶ C.toSchPseudofunctor) (l : t ≫ q ≅ 𝟙 _)
      (σ : D.toSchPseudofunctor ⟶ pull(a,q).toSchPseudofunctor)
      (r : Cell(D,D; σ.vcomp π(a,q), Pseudofunctor.StrongTrans.id D.toSchPseudofunctor))
      (v : σ ≫ ρ ≅ a ≫ t),
      whiskerRightIso (B := SchPseudofunctor.{0}) r a ≪≫ (leftUnitor a ≪≫ (rightUnitor a).symm) =
        (associator σ π(a,q) a ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) σ (twoFibreProductComm a q) ≪≫
          (associator σ ρ q).symm ≪≫
          whiskerRightIso (B := SchPseudofunctor.{0}) v q ≪≫ associator a t q) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) a l ∧
      ∀ (S : Scheme.{0}) (w : D.toSchPseudofunctor.obj ⟨op S⟩),
        m.point a S (fib[σ,⟨op S⟩].obj w) ≫
          m.familyMap (fib[a,⟨op S⟩].map ((r.hom.as.app ⟨op S⟩).toNatTrans.app w)) =
        (m.family (fib[a,⟨op S⟩].obj w)).marking i := by
  intro ρ
  let b : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := Pseudofunctor.StrongTrans.id B.toSchPseudofunctor
  let p := fun z : CoGrothendieck B.toSchPseudofunctor => (m.family (T := z.base) z.fiber).marking i
  have hb : ∀ z, p z ≫ (m.family (T := z.base) z.fiber).space.hom = 𝟙 _ :=
    fun z => MarkedCurveFamily.marking_comp_hom _ _
  have hn : ∀ {z w : CoGrothendieck B.toSchPseudofunctor} (f : z ⟶ w),
      (p z).hom ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (b.vcomp m.b)).map ((CoGrothendieck.map b).map f)) =
      yoneda.map f.base ≫ (p w).hom :=
    fun f => (markedCurveTotalMap_cartesian
      ((CoGrothendieck.map (b.vcomp m.b)).map ((CoGrothendieck.map b).map f))).2 i
  let τ := nodeFamilySectionTrans m (D := B) b (K := B) b p hb hn
  let ι := nodeFamilySectionTransIso m (D := B) b (K := B) b p hb hn
  obtain ⟨t,η,e,he⟩ := nodeSectionProduct m (D := B) b (K := B) b τ ι
  let l : t ≫ q ≅ 𝟙 _ := e ≪≫ leftUnitor b
  let u := Pseudofunctor.StrongTrans.id D.toSchPseudofunctor
  let d : (a ≫ t) ≫ q ≅ u ≫ a := associator a t q ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) a l ≪≫
    rightUnitor a ≪≫ (leftUnitor a).symm
  let σ := twoFibreProductLift a q u (a ≫ t) d.symm
  let r := twoFibreProductLift_fstIso a q u (a ≫ t) d.symm
  let v := twoFibreProductLift_sndIso a q u (a ≫ t) d.symm
  have hc (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : D.toSchPseudofunctor.obj V) :
      fib[a,V].map (cellAt r.hom V w) =
        cellAt (twoFibreProductComm a q).hom V (fib[σ,V].obj w) ≫
          fib[q,V].map (cellAt v.hom V w) ≫ cellAt e.hom V (fib[a,V].obj w) := by
    have h := congrArg (fun k => cellAt k V w) (twoFibreProductLift_comm a q u (a ≫ t) d.symm)
    change fib[a,V].map (cellAt r.hom V w) ≫ cellAt d.inv V w =
      𝟙 _ ≫ cellAt (twoFibreProductComm a q).hom V (fib[σ,V].obj w) ≫
        𝟙 _ ≫ fib[q,V].map (cellAt v.hom V w) at h
    have hi : cellAt d.inv V w ≫ cellAt d.hom V w = 𝟙 _ :=
      congrArg (fun k => cellAt k V w) d.inv_hom_id
    have hd : cellAt d.hom V w = cellAt e.hom V (fib[a,V].obj w) := by
      change 𝟙 _ ≫ (cellAt e.hom V (fib[a,V].obj w) ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp
    rw [Category.id_comp, Category.id_comp] at h
    erw [← hd, ← Category.assoc, ← h, Category.assoc, hi, Category.comp_id]
  refine ⟨t,l,σ,r,v,?_,fun S w => ?_⟩
  · ext V w
    simp [l, cellAt]
    erw [Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
    exact hc V w
  · let V := LocallyDiscrete.mk (op S)
    let y := fib[a,V].obj w
    refine (nodeSectionPoint m a S (fib[σ,V].obj w) w (fib[t,V].obj y)
      (fib[τ,V].obj y) (cellAt r.hom V w) (cellAt v.hom V w) (cellAt e.hom V y)
      (cellAt η.hom V y) (cellAt ι.hom V y) (he V y) (hc V w)).trans ?_
    change p ⟨S,y⟩ ≫ (familyHom (𝟙 (fib[m.b,V].obj y))).left = _
    rw [familyHom_id, Over.id_left, Category.comp_id]

end HodgeAtoms

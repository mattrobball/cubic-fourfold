module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cut_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_disjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_node_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.open_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
/-- The families of stable maps over the scheme `T`. -/
local notation "over(" Y "," n "," β "," T ")" => Pseudofunctor.CoGrothendieck.ι
  (StackInGroupoids.toSchPseudofunctor (StackOver.X M(Y,n,β))) T ⋙ stableMapFamily Y n β
set_option quotPrecheck false
/-- The functor of a map of stacks on the objects over a scheme. -/
local notation "at(" f "," T ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)
/-- The value at the mark `i` of the stable map that `f` attaches to the object `q`. -/
local notation "val(" f "," Y "," n "," β "," i "," T "," q ")" =>
  pt (yoneda.obj (schemePower (SmoothProjectiveComplexVariety.over Y) n).left)
    (at((Over.Hom.left (evaluationProductMorphism Y n β)),T).obj (at((Over.Hom.left f),T).obj q)) ≫
    WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
  {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver S₀}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- The two pieces of a gluing have the same value at the node. -/
theorem OneNodeCutGluing.eval_node (G : OneNodeCutGluing Y i₁ i₂ e x y g) (T : Scheme.{0})
    (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩) : val(x,Y,n₁,β₁,i₁,T,z) = val(y,Y,n₂,β₂,i₂,T,z) := by
  let r := G.glue ⟨T, z⟩
  obtain ⟨h₁, b₁⟩ := G.baseLeft ⟨T, z⟩
  obtain ⟨h₂, b₂⟩ := G.baseRight ⟨T, z⟩
  have w := r.isPushout.w
  rw [over_inv_left_eq_eqToHom _ b₁, over_inv_left_eq_eqToHom _ b₂] at w
  have l := r.left_map
  have m := r.right_map
  refine (stableMapEvaluation_coordinate Y n₁ β₁ T (at(x.left,T).obj z) i₁).trans
    (Eq.trans ?_ (stableMapEvaluation_coordinate Y n₂ β₂ T (at(y.left,T).obj z) i₂).symm)
  let D := (fam(g,Y,k,β).obj ⟨T, z⟩)
  let a : T ⟶ D.base.left := eqToHom (at(g.left,T).obj z).2.symm
  have w' := congrArg (fun t => a ≫ t ≫ D.fiber.of.obj.map ≫ pullback.fst Y.structureMap D.base.hom) w
  simp only [Category.assoc] at w'
  erw [l, m, eqToHom_trans_assoc, eqToHom_trans_assoc] at w'
  exact w'

/-- An arrow of stable maps over one scheme, as an arrow of families, lies over an equality of schemes. -/
theorem stableMapFamily_iso_marking {n : ℕ} {γ : H₂(Y)} (T : Scheme.{0})
    {a b : M(Y,n,γ).X.toSchPseudofunctor.obj ⟨op T⟩} (j : a ⟶ b) (i : Fin n) :
    ∃ h, (over(Y,n,γ,T).map j).base.left = eqToHom h ∧
      (over(Y,n,γ,T).obj a).fiber.of.obj.curve.marking i ≫ markedMapCurveMap (over(Y,n,γ,T).map j) =
        eqToHom h ≫ (over(Y,n,γ,T).obj b).fiber.of.obj.curve.marking i := by
  obtain ⟨h, hj⟩ := stableMapFamily_iota_map_base_left_eqToHom Y n γ T j
  exact ⟨h, hj, ((markedMapCurveMap_cartesian _).2.1 i).trans (congrArg (· ≫ _) hj)⟩

/-- Two families glued from isomorphic pieces over the same base are related by an arrow that matches the first
pieces and lies over an equality of schemes. -/
theorem OneNodeGlued.exists_vertical_arrow {S X : Scheme.{0}} {sY : X ⟶ S}
    {P P' : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor sY n₁)}
    {R R' : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor sY n₂)}
    {D D' : Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor sY k)}
    (r' : OneNodeGlued i₁ i₂ e P' R' D') (r : OneNodeGlued i₁ i₂ e P R D) (f₁ : P' ⟶ P) (f₂ : R' ⟶ R)
    (h₁ : ∃ h, f₁.base.left = eqToHom h) (h₂ : ∃ h, f₂.base.left = eqToHom h)
    (l' : ∃ h, r'.baseLeft.hom.left = eqToHom h) (m' : ∃ h, r'.baseRight.hom.left = eqToHom h)
    (l : ∃ h, r.baseLeft.hom.left = eqToHom h) (m : ∃ h, r.baseRight.hom.left = eqToHom h) :
    ∃ f : D' ⟶ D, (∃ h, f.base.left = eqToHom h) ∧
      r'.left ≫ markedMapCurveMap f = markedMapCurveMap f₁ ≫ r.left := by
  obtain ⟨a₁, ha₁⟩ := h₁
  obtain ⟨a₂, ha₂⟩ := h₂
  obtain ⟨b₁', hb₁'⟩ := l'
  obtain ⟨b₂', hb₂'⟩ := m'
  obtain ⟨b₁, hb₁⟩ := l
  obtain ⟨b₂, hb₂⟩ := m
  let t := r'.baseLeft.inv ≫ f₁.base ≫ r.baseLeft.hom
  have ht : t.left = eqToHom (b₁'.symm.trans (a₁.trans b₁)) := by
    rw [Over.comp_left, Over.comp_left, over_inv_left_eq_eqToHom _ hb₁', ha₁, hb₁, eqToHom_trans, eqToHom_trans]
  obtain ⟨f, ⟨hf, hl, -⟩, -⟩ := r'.arrow r f₁ f₂ t (Iso.hom_inv_id_assoc _ _) (by
    ext1
    change r'.baseRight.hom.left ≫ t.left = f₂.base.left ≫ r.baseRight.hom.left
    rw [ht, hb₂', ha₂, hb₂, eqToHom_trans, eqToHom_trans])
  exact ⟨f, ⟨_, (congrArg Over.Hom.left hf).trans ht⟩, hl⟩

/-- Two gluings of isomorphic pieces give isomorphic stable maps, by an isomorphism that matches the first pieces. -/
theorem OneNodeCutGluing.exists_hom_of_pieces {Q' : StackOver S₀} {x' : StackOver.Hom Q' M(Y,n₁,β₁)}
    {y' : StackOver.Hom Q' M(Y,n₂,β₂)} {g' : StackOver.Hom Q' M(Y,k,β)}
    (G' : OneNodeCutGluing Y i₁ i₂ e x' y' g') (G : OneNodeCutGluing Y i₁ i₂ e x y g) (T : Scheme.{0})
    (q : Q'.X.toSchPseudofunctor.obj ⟨op T⟩) (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩)
    (j₁ : at(x'.left,T).obj q ⟶ at(x.left,T).obj z) (j₂ : at(y'.left,T).obj q ⟶ at(y.left,T).obj z) :
    ∃ θ : at(g'.left,T).obj q ⟶ at(g.left,T).obj z,
      (G'.glue ⟨T, q⟩).left ≫ markedMapCurveMap (over(Y,k,β,T).map θ) =
        markedMapCurveMap (over(Y,n₁,β₁,T).map j₁) ≫ (G.glue ⟨T, z⟩).left := by
  obtain ⟨f, hf, hl⟩ := (G'.glue ⟨T, q⟩).exists_vertical_arrow (G.glue ⟨T, z⟩) (over(Y,n₁,β₁,T).map j₁)
    (over(Y,n₂,β₂,T).map j₂) (stableMapFamily_iota_map_base_left_eqToHom Y n₁ β₁ T j₁)
    (stableMapFamily_iota_map_base_left_eqToHom Y n₂ β₂ T j₂) (G'.baseLeft ⟨T, q⟩) (G'.baseRight ⟨T, q⟩)
    (G.baseLeft ⟨T, z⟩) (G.baseRight ⟨T, z⟩)
  obtain ⟨_, _⟩ := qrrStableMapFamilyFullyFaithful Y k β
  obtain ⟨-, -, surj⟩ := qrrFamilyVertical Y k β T (at(g'.left,T).obj q) (at(g.left,T).obj z)
  obtain ⟨θ, hθ⟩ := surj f hf
  exact ⟨θ, (congrArg (fun t => (G'.glue ⟨T, q⟩).left ≫ markedMapCurveMap t) hθ).trans hl⟩

/-- **Every gluing is a cut.** A stable map glued from two pieces, with its node, is given by a point of the cut
stack of the two classes. -/
theorem OneNodeCut.exists_point_of_gluing (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e)
    {G : OneNodeCutGluing Y i₁ i₂ e x y g} {hM : IsDeligneMumford M(Y,k,β).X}
    {U : StableMapMarkedCotangentPresentation Y k β hM} {ν : StackInGroupoids.Hom Q.X U.U}
    {ν' : StackInGroupoids.Hom (StackOver.twoFibreProduct C.test C.ι).X U.U} (h' : C.glue.IsNode U ν')
    (h : G.IsNode U ν) (T : Scheme.{0}) (z : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ q : (StackOver.twoFibreProduct C.test C.ι).X.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty (at(ν',T).obj q ≅ at(ν,T).obj z) := by
  obtain ⟨q, ⟨j₁⟩, ⟨j₂⟩⟩ := C.isTwoCartesian_value.exists_obj_of_iso (at(x.left,T).obj z) (at(y.left,T).obj z)
    (eqToIso (congrArg (fun a => (⟨⟨a⟩⟩ : (schemeStack Y.over.left).toSchPseudofunctor.obj ⟨op T⟩))
      (G.eval_node T z)))
  obtain ⟨θ, hθ⟩ := C.glue.exists_hom_of_pieces G T q z j₁.hom j₂.hom
  have := M(Y,k,β).X.isGroupoid T
  refine ⟨q, (h'.nonempty_iso_iff h T q z).2 ⟨asIso θ, ?_⟩⟩
  obtain ⟨a, -, ha⟩ := stableMapFamily_iso_marking T j₁.hom i₁
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) hθ).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ha).trans (Category.assoc _ _ _)))))).trans ?_)
  exact eqToHom_trans_assoc _ _ _

end HodgeAtoms

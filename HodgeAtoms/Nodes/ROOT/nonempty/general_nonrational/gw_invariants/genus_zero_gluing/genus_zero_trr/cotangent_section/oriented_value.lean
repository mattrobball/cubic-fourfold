module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_disjoint
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.cut_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.oriented_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.node_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_effective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x
/-- The identity of `W`, as an object of the stack of maps to `W`. -/
local notation "idt(" W "," r ")" =>
  (⟨⟨𝟙 W⟩⟩ : (StackOver.X (schemeOverStack (Over.mk r))).toSchPseudofunctor.obj ⟨op W⟩)


/-- Cut at a singular point using finitely many possible numberings. The right-hand
map can be replaced by any isomorphic representative before gluing back. -/
theorem exists_oriented_cut_value (Y : SmoothProjectiveComplexVariety) (k : ℕ) :
    ∃ (I : Type) (_ : Finite I) (n m : I → ℕ) (a : ∀ i, Fin (n i)) (b : ∀ i, Fin (m i))
      (e : ∀ i, OneNodeMarks (a i) (b i) ≃ Fin k),
    ∀ {β : H₂(Y)} {K : Type} [Field K] [IsAlgClosed K] (r : Spec (.of K) ⟶ S₀)
      (d : M(Y,k,β).X.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩) (_ : M(Y,k,β).str d = r)
      (p q : (stableMapCurve Y k β).obj at(Spec (.of K),d))
      (_ : p ∉ (stableMapCurveBase at(Spec (.of K),d)).smoothLocus)
      (_ : q ∉ (stableMapCurveBase at(Spec (.of K),d)).smoothLocus),
      ∃ (i : I) (δ : {u : H₂(Y) // u ∈ projectiveEffectiveCurveHomology Y.over ∧
          β - u ∈ projectiveEffectiveCurveHomology Y.over})
        (x : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,n i,δ.1))
        (y : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,m i,β - δ.1)),
        (p ≠ q → ∃ z, z ∉ (stableMapCurveBase at(Spec (.of K),val(y.left,Spec (.of K),idt(Spec (.of K),r)))).smoothLocus) ∧
        ∀ y' : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,m i,β - δ.1),
          (val(y'.left,Spec (.of K),idt(Spec (.of K),r)) ≅ val(y.left,Spec (.of K),idt(Spec (.of K),r))) →
          ∃ g : StackOver.Hom (schemeOverStack (Over.mk r)) M(Y,k,β),
            Nonempty (OneNodeCutGluing Y (a i) (b i) (e i) x y' g) ∧
            Nonempty (val(g.left,Spec (.of K),idt(Spec (.of K),r)) ≅ d) := by
  obtain ⟨I,hI,n,m,a,b,e,hs⟩ := exists_split_of_family_oriented k
  refine ⟨I,hI,n,m,a,b,e,?_⟩
  intro β K _ _ r d hr p q hp hq
  let W := Spec (.of K)
  let D := (stableMapFamily Y k β).obj at(W,d)
  have hD : D.base.left = W := stableMapFamily_base at(W,d)
  obtain ⟨i,P₁,P₂,gl,st₁,st₂,hz⟩ := hs D hD (degreeStableMapProperty_stable d.1.fiber.property) p q
    (fun h => hp ((mem_smoothLocus_comp_iso D.fiber.of.obj.curve.toBase (eqToHom hD) p).mpr h))
    (fun h => hq ((mem_smoothLocus_comp_iso D.fiber.of.obj.curve.toBase (eqToHom hD) q).mpr h))
  have hDr : eqToHom hD.symm ≫ D.base.hom = r := by
    rw [← hr, ← stableMap_str d, ← Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp]
  let j₁ : W ≅ P₁.base.left := eqToIso hD.symm ≪≫ ((Over.forget _).mapIso gl.baseLeft).symm
  let j₂ : W ≅ P₂.base.left := eqToIso hD.symm ≪≫ ((Over.forget _).mapIso gl.baseRight).symm
  obtain ⟨δ₁, h₁, x, f₁, hf₁⟩ := exists_map_of_stable_family (r := r) P₁ st₁ j₁
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w gl.baseLeft.inv)).trans hDr))
  obtain ⟨δ₂, h₂, y, f₂, hf₂⟩ := exists_map_of_stable_family (r := r) P₂ st₂ j₂
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w gl.baseRight.inv)).trans hDr))
  have : Nonempty D.base.left := (inferInstance : Nonempty W).map (eqToHom hD.symm)
  have hβ : δ₁ + δ₂ = β := gl.class_add h₁ h₂ d.1.fiber.property
  have eq : δ₂ = β - δ₁ := by rw [← hβ, add_comm, add_sub_cancel_right]
  subst δ₂
  have hK : IsSpecOfField W := ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩
  refine ⟨i,⟨δ₁,(effective_and_stable_of_points Y (n := n i)
    ⟨StackPoints.mk ⟨W,hK,val(x.left,W,idt(W,r))⟩⟩).1,
    (effective_and_stable_of_points Y (n := m i)
    ⟨StackPoints.mk ⟨W,hK,val(y.left,W,idt(W,r))⟩⟩).1⟩,x,y,?_,?_⟩
  · intro ne
    obtain ⟨z,hz'⟩ := hz ne
    let D₂ := (stableMapFamily Y (m i) (β - δ₁)).obj at(W,val(y.left,W,idt(W,r)))
    have hD₂ : D₂.base.left = W := stableMapFamily_base at(W,val(y.left,W,idt(W,r)))
    have : IsIso f₂.base.left := by rw [hf₂]; infer_instance
    have sq := (markedMapCurveMap_cartesian f₂).1
    have := sq.isIso_fst_of_isIso
    obtain ⟨w,rfl⟩ := (asIso (markedMapCurveMap f₂)).schemeIsoToHomeo.surjective z
    refine ⟨w,fun hw => hz' ?_⟩
    have hw' := (mem_smoothLocus_comp_iso D₂.fiber.of.obj.curve.toBase (eqToHom hD₂) w).mp hw
    change w ∈ (markedMapCurveMap f₂) ⁻¹ᵁ P₂.fiber.of.obj.curve.toBase.smoothLocus
    rw [← Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (.inr inferInstance)]
    exact hw'
  · intro y' θ
    let u := (stableMapFamily Y (m i) (β - δ₁)).map ((CoGrothendieck.ι _ W).map θ.hom)
    apply exists_cut_of_family_values d gl hβ f₁ (u ≫ f₂) hf₁
    obtain ⟨q',hq'⟩ := stableMapFamily_iota_map_base_left_eqToHom Y (m i) (β - δ₁) W θ.hom
    have hu : u.base.left = eqToHom q' := hq'
    change u.base.left ≫ f₂.base.left = _
    rw [hu, hf₂, ← Category.assoc, eqToHom_trans]
    rfl

end HodgeAtoms

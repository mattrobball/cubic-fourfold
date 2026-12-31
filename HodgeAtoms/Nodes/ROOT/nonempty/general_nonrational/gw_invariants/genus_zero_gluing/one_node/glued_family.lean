module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_degree
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "Fam(" p "," m ")" => Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor p m)

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- Two stable families with the same value at one mark of each glue to a stable family of the sum
class over any base identified with the two given ones. -/
theorem oneNodeGlued_exists (Y : SmoothProjectiveComplexVariety) (β₁ β₂ : H₂(Y)) {n₁ n₂ k : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    (a₁ : Fam(Y.structureMap,n₁)) (a₂ : Fam(Y.structureMap,n₂)) (T : Over (Spec (.of ℂ)))
    (b₁ : a₁.base ≅ T) (b₂ : a₂.base ≅ T)
    (h₁ : (degreeStableMapProperty Y n₁ β₁).prop ⟨op a₁.base⟩ a₁.fiber)
    (h₂ : (degreeStableMapProperty Y n₂ β₂).prop ⟨op a₂.base⟩ a₂.fiber)
    (h : b₁.inv.left ≫ a₁.fiber.of.obj.curve.marking i₁ ≫ a₁.fiber.of.obj.map ≫
        pullback.fst Y.structureMap a₁.base.hom =
      b₂.inv.left ≫ a₂.fiber.of.obj.curve.marking i₂ ≫ a₂.fiber.of.obj.map ≫
        pullback.fst Y.structureMap a₂.base.hom) :
    ∃ (ξ : MarkedMapObject Y.structureMap T.hom k)
      (g : OneNodeGlued i₁ i₂ e a₁ a₂ (⟨T, ξ⟩ : Fam(Y.structureMap,k))),
      (degreeStableMapProperty Y k (β₁ + β₂)).prop ⟨op T⟩ ξ ∧
      g.baseLeft.hom = b₁.hom ∧ g.baseRight.hom = b₂.hom := by
  have pull {n : ℕ} {β : H₂(Y)} (a : Fam(Y.structureMap,n)) (b : a.base ≅ T)
      (ha : (degreeStableMapProperty Y n β).prop ⟨op a.base⟩ a.fiber) :
      ∃ (A : MarkedMapObject Y.structureMap T.hom n) (u : a ≅ (⟨T, A⟩ : Fam(Y.structureMap,n))),
        (degreeStableMapProperty Y n β).prop ⟨op T⟩ A ∧ u.hom.base = b.hom ∧
        ∀ i, A.of.obj.curve.marking i ≫ A.of.obj.map ≫ pullback.fst Y.structureMap T.hom =
          b.inv.left ≫ a.fiber.of.obj.curve.marking i ≫ a.fiber.of.obj.map ≫
            pullback.fst Y.structureMap a.base.hom := by
    have := degreeStableMapProperty_isClosed Y n β
    let A := (markedMapPull Y.structureMap n b.inv).obj a.fiber
    let f : (⟨T, A⟩ : Fam(Y.structureMap,n)) ⟶ a := ⟨b.inv, 𝟙 A⟩
    obtain ⟨u, hu, hv⟩ := markedMapFamily_iso f b.hom b.inv_hom_id b.hom_inv_id
    refine ⟨A, u.symm, Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj (P := degreeStableMapProperty Y n β) ha b.inv.op.toLoc,
      hv, fun i => ?_⟩
    obtain ⟨-, m, r⟩ := markedMapCurveMap_cartesian f
    have m' : A.of.obj.curve.marking i ≫ markedMapCurveMap f =
      b.inv.left ≫ a.fiber.of.obj.curve.marking i := m i
    have r' : markedMapCurveMap f ≫ a.fiber.of.obj.map ≫ pullback.fst Y.structureMap a.base.hom =
      A.of.obj.map ≫ pullback.fst Y.structureMap T.hom := r
    rw [← r', ← Category.assoc, m', Category.assoc]
  obtain ⟨A, u₁, hA, ub₁, m₁⟩ := pull a₁ b₁ h₁
  obtain ⟨B, u₂, hB, ub₂, m₂⟩ := pull a₂ b₂ h₂
  have hs {n : ℕ} (C : MarkedMapObject Y.structureMap T.hom n) (i : Fin n) :
      (C.of.obj.curve.marking i ≫ C.of.obj.map) ≫ pullback.snd Y.structureMap T.hom = 𝟙 _ := by
    rw [Category.assoc, C.of.obj.w, C.of.obj.curve.marking_comp_toBase]
  have ev : A.of.obj.ev i₁ = B.of.obj.ev i₂ := by
    rw [← PrestableMap.marking_comp_map, ← PrestableMap.marking_comp_map]
    refine pullback.hom_ext ?_ ((hs A i₁).trans (hs B i₂).symm)
    rw [Category.assoc, Category.assoc, m₁, m₂, h]
  obtain ⟨G, hg, st, l, r, po, ⟨lb, rb⟩, ⟨lm, rm⟩, ml, mr⟩ := oneNodeGluing_exists i₁ i₂ e
    A.of.obj B.of.obj A.of.property B.of.property ev
  let ξ : MarkedMapObject Y.structureMap T.hom k := ⟨⟨G, hg⟩⟩
  let g : OneNodeGlued i₁ i₂ e (⟨T, A⟩ : Fam(Y.structureMap,n₁)) (⟨T, B⟩ : Fam(Y.structureMap,n₂))
      (⟨T, ξ⟩ : Fam(Y.structureMap,k)) :=
    { baseLeft := Iso.refl T
      baseRight := Iso.refl T
      left := l
      right := r
      isPushout := by
        have e1 : (Iso.refl T).inv.left ≫ A.of.obj.curve.marking i₁ = A.of.obj.curve.marking i₁ :=
          Category.id_comp _
        have e2 : (Iso.refl T).inv.left ≫ B.of.obj.curve.marking i₂ = B.of.obj.curve.marking i₂ :=
          Category.id_comp _
        change IsPushout ((Iso.refl T).inv.left ≫ A.of.obj.curve.marking i₁)
          ((Iso.refl T).inv.left ≫ B.of.obj.curve.marking i₂) l r
        rw [e1, e2]
        exact po
      left_base := lb.trans (Category.comp_id _).symm
      right_base := rb.trans (Category.comp_id _).symm
      left_map := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) lm)
      right_map := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) rm)
      left_mark := fun t => (ml t).trans (Category.id_comp _).symm
      right_mark := fun t => (mr t).trans (Category.id_comp _).symm }
  obtain ⟨g', ⟨c₁, c₂⟩, -⟩ := g.transport u₁ u₂ (Iso.refl _)
  refine ⟨ξ, g', degreeStableMapProperty_intro ?_ ?_, ?_, ?_⟩
  · exact oneNode_familyDegree Y T A B ξ i₁ i₂ β₁ β₂ (degreeStableMapProperty_degree hA)
      (degreeStableMapProperty_degree hB) l r po lm rm
  · exact stableMapObjectProperty_prop_iff.mpr (st.mpr
      ⟨stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable hA),
        stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable hB)⟩)
  · exact c₁.trans ((congrArg (· ≫ _) ub₁).trans
      ((congrArg (b₁.hom ≫ ·) (Category.comp_id (𝟙 T))).trans (Category.comp_id _)))
  · exact c₂.trans ((congrArg (· ≫ _) ub₂).trans
      ((congrArg (b₂.hom ≫ ·) (Category.comp_id (𝟙 T))).trans (Category.comp_id _)))

end HodgeAtoms

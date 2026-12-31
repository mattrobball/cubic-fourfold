module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RecoveringMorphisms.Existence.PreimageOpen

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- In the lifted family the affine chart determines a natural open on every
test scheme equipped with a point. Points in the chart correspond bijectively
to functions avoiding one, with the chosen marking corresponding to zero. -/
theorem section_bubble_tests
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n)
    (a b : Fin (n+1)) (hab : a ≠ b) (ha : a = 0 ∨ a = i.succ) (hb : b = 0 ∨ b = i.succ) :
    letI iM := degreeStableMapProperty_isClosed Y n β
    letI iN := degreeStableMapProperty_isClosed Y (n+1) β
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (σ : M ⟶ N) (_e : liftStrongTrans.{1} σ ≫ d.2.2.1 ≅ universalSections Y n β i),
      ∃ (O : ∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩), (S.left ⟶ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total) → S.left.Opens)
        (w : ∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (z : S.left ⟶ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total), O S ξ z = ⊤ → Γ(S.left, ⊤)),
        (∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩), ∃ h : O S ξ (((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.marking b) = ⊤,
          w S ξ (((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.marking b) h = 0) ∧
        (∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (z : S.left ⟶ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total) (h : O S ξ z = ⊤), IsUnit (w S ξ z h - 1)) ∧
        (∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (v : Γ(S.left, ⊤)), IsUnit (v - 1) →
          ∃! z : S.left ⟶ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total, z ≫ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.toBase = 𝟙 _ ∧
            ∃ h, w S ξ z h = v) ∧
        ∀ (S T : Over (Spec (.of ℂ))) (g : T ⟶ S) (ξ : M.obj ⟨op S⟩) (ζ : M.obj ⟨op T⟩)
          (φ : (σ.app ⟨op T⟩).toFunctor.obj ζ ⟶ (N.map g.op.toLoc).toFunctor.obj ((σ.app ⟨op S⟩).toFunctor.obj ξ))
          (z : S.left ⟶ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total) (y : T.left ⟶ ((σ.app ⟨op T⟩).toFunctor.obj ζ).obj.of.obj.curve.total),
          y ≫ φ.hom.iso.hom.hom.curve.hom ≫ pullback.fst ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.toBase g.left =
            g.left ≫ z →
          O T ζ y = g.left ⁻¹ᵁ O S ξ z ∧
          ∀ h h', w T ζ y h' = g.left.appTop (w S ξ z h) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro M N d σ e
  let η : ∀ S : Over (Spec (.of ℂ)), M.obj ⟨op S⟩ → N.obj ⟨op S⟩ := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => (σ.app ⟨op S⟩).toFunctor.obj ξ
  let C : ∀ S : Over (Spec (.of ℂ)), M.obj ⟨op S⟩ → TauCeti.AlgebraicGeometry.PointedPrestableFamily S.left (n+1) := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => (η S ξ).obj.of.obj.curve
  obtain ⟨U,c,-,mark,lift,nat⟩ := section_bubble_coordinates Y n β hStable i a b hab ha hb σ e
  let D := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => (C S ξ).total.basicOpen (c S ξ - 1)
  let O := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (z : S.left ⟶ (C S ξ).total) => z ⁻¹ᵁ D S ξ
  have inside (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (z : S.left ⟶ (C S ξ).total) (h : O S ξ z = ⊤) :
      ⊤ ≤ z ⁻¹ᵁ U S ξ := h.ge.trans (z.preimage_mono ((C S ξ).total.basicOpen_le _))
  let w := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (z : S.left ⟶ (C S ξ).total) (h : O S ξ z = ⊤) =>
    (z.appLE (U S ξ) ⊤ (inside S ξ z h)).hom (c S ξ)
  have criterion (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (z : S.left ⟶ (C S ξ).total)
      (hz : ⊤ ≤ z ⁻¹ᵁ U S ξ) :
      IsUnit ((z.appLE (U S ξ) ⊤ hz).hom (c S ξ) - 1) ↔ O S ξ z = ⊤ := by
    rw [← map_one (z.appLE (U S ξ) ⊤ hz).hom, ← map_sub,
      Stacks.AlgebraicGeometry.Scheme.isUnit_iff_basicOpen_eq_top,
      Scheme.basicOpen_appLE, top_inf_eq]
  refine ⟨O,w,?_,?_,?_,?_⟩
  · intro S ξ
    obtain ⟨hz,hc⟩ := mark S ξ
    refine ⟨(criterion S ξ _ hz).mp ?_, hc⟩
    rw [hc,zero_sub]
    exact isUnit_one.neg
  · exact fun S ξ z h => (criterion S ξ z (inside S ξ z h)).mpr h
  · intro S ξ v hv
    obtain ⟨z,⟨hz,ez,hc⟩,hu⟩ := lift S ξ S.left (𝟙 _) v hv
    refine ⟨z,⟨hz,(criterion S ξ z ez).mp ?_,hc⟩,?_⟩
    · rw [hc]
      exact hv
    · rintro y ⟨hy,ey,he⟩
      exact hu y ⟨hy,inside S ξ y ey,he⟩
  · intro S T g ξ ζ φ z y comm
    let f := φ.hom.iso.hom.hom.curve.hom ≫ pullback.fst (C S ξ).toBase g.left
    obtain ⟨eq,hc⟩ := nat S T g ξ ζ φ
    have eq' : U T ζ = f ⁻¹ᵁ U S ξ := eq
    have pull : D T ζ = f ⁻¹ᵁ D S ξ := by
      have h : (f.appLE (U S ξ) (U T ζ) eq'.le).hom (c S ξ - 1) = c T ζ - 1 := by
        rw [map_sub, map_one]
        exact congrArg (· - 1) hc
      unfold D
      rw [← h, Scheme.basicOpen_appLE]
      exact inf_eq_right.mpr ((f.preimage_mono ((C S ξ).total.basicOpen_le _)).trans eq'.ge)
    change y ≫ f = g.left ≫ z at comm
    constructor
    · unfold O
      rw [pull, ← Scheme.Hom.comp_preimage, comm, Scheme.Hom.comp_preimage]
    · intro h h'
      let ey := inside T ζ y h'
      let ez := inside S ξ z h
      have el : ⊤ ≤ (y ≫ f) ⁻¹ᵁ U S ξ := ey.trans (y.preimage_mono eq'.le)
      have er : ⊤ ≤ (g.left ≫ z) ⁻¹ᵁ U S ξ := by rw [← comm]; exact el
      have h1 : w T ζ y h' = ((y ≫ f).appLE (U S ξ) ⊤ el).hom (c S ξ) := by
        have eapp := Scheme.Hom.appLE_comp_appLE y f (U S ξ) (U T ζ) ⊤ eq'.le ey
        refine Eq.trans ?_ (congrArg (fun l => l.hom (c S ξ)) eapp)
        exact congrArg (fun x => (y.appLE (U T ζ) ⊤ ey).hom x) hc.symm
      rw [h1, appLE_top_congr comm el er, comp_appLE_top g.left z ez er]
      exact congrArg (fun l => l.hom (w S ξ z h)) (g.left.appLE_eq_app (U := ⊤))

end HodgeAtoms.Stack

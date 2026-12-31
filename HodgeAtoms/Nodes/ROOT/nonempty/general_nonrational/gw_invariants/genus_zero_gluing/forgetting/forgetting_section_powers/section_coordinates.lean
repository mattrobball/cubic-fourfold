module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.contraction_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.bubble_coordinate

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Both colliding markings admit coordinates on the family over the slice
section. They vanish at the specified marking and parametrize the complement
of one. They commute with arbitrary base changes and isomorphisms of inputs. -/
theorem section_bubble_coordinates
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
      ∃ (U : ∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩), ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total.Opens) (c : ∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩), Γ(((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total, U S ξ)),
        (∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (z : ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total), z ∈ U S ξ ↔ z ∉ Set.range (((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.marking a)) ∧
        (∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩), ∃ h : ⊤ ≤ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.marking b ⁻¹ᵁ U S ξ,
          (((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.marking b).appLE (U S ξ) ⊤ h (c S ξ) = 0) ∧
        (∀ (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (T : Scheme.{0}) (t : T ⟶ S.left) (w : Γ(T, ⊤)), IsUnit (w - 1) →
          ∃! m : T ⟶ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.total, m ≫ ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.toBase = t ∧
            ∃ h : ⊤ ≤ m ⁻¹ᵁ U S ξ, m.appLE (U S ξ) ⊤ h (c S ξ) = w) ∧
        ∀ (S T : Over (Spec (.of ℂ))) (g : T ⟶ S) (ξ : M.obj ⟨op S⟩) (ζ : M.obj ⟨op T⟩)
          (φ : (σ.app ⟨op T⟩).toFunctor.obj ζ ⟶ (N.map g.op.toLoc).toFunctor.obj ((σ.app ⟨op S⟩).toFunctor.obj ξ)),
          let f := φ.hom.iso.hom.hom.curve.hom ≫ pullback.fst ((σ.app ⟨op S⟩).toFunctor.obj ξ).obj.of.obj.curve.toBase g.left
          ∃ h : U T ζ = f ⁻¹ᵁ U S ξ, f.appLE (U S ξ) (U T ζ) h.le (c S ξ) = c T ζ := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro M N d σ e
  let η : ∀ S : Over (Spec (.of ℂ)), M.obj ⟨op S⟩ → N.obj ⟨op S⟩ := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => (σ.app ⟨op S⟩).toFunctor.obj ξ
  let C : ∀ S : Over (Spec (.of ℂ)), M.obj ⟨op S⟩ → TauCeti.AlgebraicGeometry.PointedPrestableFamily S.left (n+1) := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => (η S ξ).obj.of.obj.curve
  let F := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => (η S ξ).obj.of.obj
  let γ := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => (d.1.app ⟨op S⟩).toFunctor.obj (η S ξ)
  let G := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => (γ S ξ).obj.of.obj
  let r := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => d.2.2.2 S (η S ξ)
  have spec := section_family_contraction_spec Y n β hStable i σ e
  have hr (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) : r S ξ ≫ (G S ξ).curve.toBase = (C S ξ).toBase :=
    Classical.choose (spec S ξ)
  have h0 (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) :
      IsForgottenMarkFiberContraction (F S ξ) (G S ξ) 0 (r S ξ) (hr S ξ) :=
    (Classical.choose_spec (spec S ξ)).2.1
  have hm (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) : r S ξ ≫ (G S ξ).map = (F S ξ).map :=
    (Classical.choose_spec (spec S ξ)).2.2.1
  have hz (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) : (C S ξ).marking 0 ≫ r S ξ = (G S ξ).curve.marking i :=
    (Classical.choose_spec (spec S ξ)).2.2.2.1
  have hs (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (j : Fin n) :
      (C S ξ).marking j.succ ≫ r S ξ = (G S ξ).curve.marking j :=
    (Classical.choose_spec (spec S ξ)).2.2.2.2 j
  have mark (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (j : Fin (n+1)) (h : j = 0 ∨ j = i.succ) :
      (C S ξ).marking j ≫ r S ξ = (G S ξ).curve.marking i := by
    rcases h with rfl | rfl
    · exact hz S ξ
    · exact hs S ξ i
  have hf (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) :
      IsForgottenMarkFiberContraction (F S ξ) (G S ξ) a (r S ξ) (hr S ξ) := by
    rcases ha with h | h
    · rw [h]
      exact h0 S ξ
    · exact isForgottenMarkFiberContraction_of_marking_comp_eq
        (show 0 ≠ a by rw [h]; exact (Fin.succ_ne_zero i).symm) (h0 S ξ)
        ((hz S ξ).trans (mark S ξ a (.inr h)).symm)
  let U := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) =>
    (⟨(Set.range ((C S ξ).marking a))ᶜ,
      ((C S ξ).marking a).isClosedEmbedding.isClosed_range.isOpen_compl⟩ : (C S ξ).total.Opens)
  have hU (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) (z : (C S ξ).total) :
      z ∈ U S ξ ↔ z ∉ Set.range ((C S ξ).marking a) := Iff.rfl
  have hF (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) : GenusZero (C S ξ).toBase := (η S ξ).obj.of.property
  have hG (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) : GenusZero (G S ξ).curve.toBase := (γ S ξ).obj.of.property
  let c := fun (S : Over (Spec (.of ℂ))) (ξ : M.obj ⟨op S⟩) => canonicalBubbleCoord (hf S ξ) (hF S ξ) (hG S ξ)
    hab (mark S ξ a ha) (mark S ξ b hb) (U S ξ) (hU S ξ)
  refine ⟨U,c,hU,?_,?_,?_⟩
  · intro S ξ
    have h : ⊤ ≤ (C S ξ).marking b ⁻¹ᵁ U S ξ := fun t _ =>
      (hU S ξ _).mpr (fun q => Set.disjoint_left.mp
        ((C S ξ).pairwise_disjoint_range hab) q ⟨t,rfl⟩)
    exact ⟨h,canonicalBubbleCoord_marking_b (hf S ξ) (hF S ξ) (hG S ξ) hab
      (mark S ξ a ha) (mark S ξ b hb) (U S ξ) (hU S ξ) h⟩
  · intro S ξ T t w hw
    exact existsUnique_bubbleOpen_lift (hf S ξ) (hF S ξ) (hG S ξ) hab
      (mark S ξ a ha) (mark S ξ b hb) (U S ξ) (hU S ξ) t w hw
  · intro S T g ξ ζ φ f
    obtain ⟨k,comm,-,hk⟩ := contraction_change_of_input Y n β S T g
      (η S ξ) (η T ζ) (γ S ξ) (γ T ζ) φ (r S ξ) (r T ζ) (hr S ξ) (hr T ζ)
      (hm S ξ) (hm T ζ) (hs S ξ) (hs T ζ) (h0 S ξ) (h0 T ζ)
    have : IsIso (show (C T ζ).total ⟶ pullback (C S ξ).toBase g.left from
        φ.hom.iso.hom.hom.curve.hom) := inferInstanceAs (IsIso φ.hom.iso.hom.hom.curve.hom)
    have hφ := (curve_marking_ker_of_pullback_iso (C S ξ) (C T ζ) g.left
      φ.hom.iso.hom.hom.curve.hom φ.hom.iso.hom.hom.curve.hom_comp_toBase
      (fun j => φ.hom.iso.hom.hom.curve.marking_comp_hom j)).2
    have eq : U T ζ = f ⁻¹ᵁ U S ξ := by
      ext z
      change z ∈ U T ζ ↔ f z ∈ U S ξ
      rw [hU, hU, mem_range_of_ker_comap_iff _ _ f (hφ a).2]
    exact ⟨eq, canonicalBubbleCoord_pullback (hf S ξ) (hf T ζ) (hF S ξ) (hG S ξ)
      (hF T ζ) (hG T ζ) hab (mark S ξ a ha) (mark S ξ b hb)
      (mark T ζ a ha) (mark T ζ b hb) (U S ξ) (U T ζ) (hU S ξ) (hU T ζ)
      f k g.left comm (hφ a).1 (hφ b).1 (hφ a).2 (hk i).2 eq.le⟩

end HodgeAtoms.Stack

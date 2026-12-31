module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge

@[expose] public section

open Bundle CategoryTheory Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Product transitions on a common cover imply addition of the transition classes. -/
@[blueprint "line_bundle_class_add_of_product_frames"]
theorem lineBundleClass_add_of_productFrames
    (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (A : X → Type) [∀ x, AddCommGroup (A x)] [∀ x, Module ℂ (A x)]
    [∀ x, TopologicalSpace (A x)] [TopologicalSpace (TotalSpace ℂ A)]
    [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [ContMDiffVectorBundle ω ℂ A 𝓘(ℂ, Fin d → ℂ)]
    (B : X → Type) [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace ℂ B)]
    [FiberBundle ℂ B] [VectorBundle ℂ ℂ B] [ContMDiffVectorBundle ω ℂ B 𝓘(ℂ, Fin d → ℂ)]
    (C : X → Type) [∀ x, AddCommGroup (C x)] [∀ x, Module ℂ (C x)]
    [∀ x, TopologicalSpace (C x)] [TopologicalSpace (TotalSpace ℂ C)]
    [FiberBundle ℂ C] [VectorBundle ℂ ℂ C] [ContMDiffVectorBundle ω ℂ C 𝓘(ℂ, Fin d → ℂ)]
    (W : X → Opens X)
    (hA : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ A b).baseSet)
    (hB : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ B b).baseSet)
    (hcover : ∀ x : X, ∃ b, x ∈ W b)
    (s : ∀ b, LocalFrame d X C (W b))
    (hs : ∀ a b (x : ↥(W a ⊓ W b)),
      (s a).toSection ⟨x.1, x.2.1⟩ =
        (chartTransition ℂ X A a b x.1 * chartTransition ℂ X B a b x.1) •
          (s b).toSection ⟨x.1, x.2.2⟩) :
    lineBundleClass d X C = lineBundleClass d X A + lineBundleClass d X B := by
  let g := chartCochain d X A W hA + chartCochain d X B W hB
  have hpair (a b : X) :
      cechPair g a b = cechPair (chartCochain d X A W hA) a b +
        cechPair (chartCochain d X B W hB) a b := by
    simp [g, cechPair]
  let preferredFrame (E : X → Type)
      [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
      [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
      [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
      [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]
      (hE : ∀ b, (W b : Set X) ⊆ (trivializationAt ℂ E b).baseSet) (b : X) :
      LocalFrame d X E (W b) :=
    LocalFrame.mk (fun x => (trivializationAt ℂ E b).localFrame (Module.Basis.singleton Unit ℂ) default x.1) (
      LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (E := E)
        (fun x : W b => (trivializationAt ℂ E b).localFrame (Module.Basis.singleton Unit ℂ) default x.1)
        (by
          intro x h0
          have hx := hE b x.2
          have heq : (trivializationAt ℂ E b).localFrame (Module.Basis.singleton Unit ℂ) default x.1 =
              (trivializationAt ℂ E b).symm x.1 (1 : ℂ) := by
            rw [(trivializationAt ℂ E b).localFrame_apply_of_mem_baseSet (Module.Basis.singleton Unit ℂ) hx,
              TauCeti.Manifold.basisAt_apply (Module.Basis.singleton Unit ℂ) hx default,
              Module.Basis.singleton_apply]
            exact (trivializationAt ℂ E b).symmL_apply hx 1
          have h0' : (trivializationAt ℂ E b).symm x.1 (1 : ℂ) = 0 := by
            simpa [heq] using h0
          have h1 := (trivializationAt ℂ E b).apply_mk_symm hx (1 : ℂ)
          rw [h0'] at h1
          have h2 := congrArg Prod.snd h1
          have h3 : ((trivializationAt ℂ E b) ⟨x.1, (0 : E x.1)⟩).2 = 0 :=
            ((trivializationAt ℂ E b).linear ℂ hx).map_zero
          exact zero_ne_one (h3.symm.trans h2))
        (by
          intro x
          have hx := hE b x.2
          have htar : ((x.1, (1 : ℂ)) : X × ℂ) ∈ (trivializationAt ℂ E b).target :=
            (trivializationAt ℂ E b).mem_target.2 hx
          have hsymm := (trivializationAt ℂ E b).contMDiffOn_symm
            (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω)
          have hat := (hsymm _ htar).contMDiffAt
            ((trivializationAt ℂ E b).open_target.mem_nhds htar)
          have hf : ContMDiffAt 𝓘(ℂ, Fin d → ℂ)
              (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
              (fun y : W b => ((y.1, (1 : ℂ)) : X × ℂ)) x :=
            contMDiff_subtypeVal.contMDiffAt.prodMk contMDiffAt_const
          have h_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ)
              (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
              (fun y : W b =>
                (⟨y.1, (trivializationAt ℂ E b).symm y.1 (1 : ℂ)⟩ : TotalSpace ℂ E)) x :=
            (hat.comp x hf).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y =>
              (trivializationAt ℂ E b).mk_symm (hE b y.2) (1 : ℂ))
          exact h_at.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
            have hy := hE b y.2
            have heq_y :
                (trivializationAt ℂ E b).localFrame (Module.Basis.singleton Unit ℂ) default y.1 =
                  (trivializationAt ℂ E b).symm y.1 (1 : ℂ) := by
              rw [(trivializationAt ℂ E b).localFrame_apply_of_mem_baseSet
                  (Module.Basis.singleton Unit ℂ) hy,
                TauCeti.Manifold.basisAt_apply (Module.Basis.singleton Unit ℂ) hy default,
                Module.Basis.singleton_apply]
              exact (trivializationAt ℂ E b).symmL_apply hy 1
            simp [heq_y])))
  let frameA := preferredFrame A hA
  let frameB := preferredFrame B hB
  have hg : ∀ i j k,
      ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map
          (CategoryTheory.homOfLE
            (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W j from inf_le_left)).op (cechPair g i j) +
      ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map
          (CategoryTheory.homOfLE
            (show W i ⊓ W j ⊓ W k ≤ W j ⊓ W k from
              le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair g j k) =
      ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map
          (CategoryTheory.homOfLE
            (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W k from
              le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair g i k) := by
    intro i j k
    rw [hpair, hpair, hpair]
    simp only [map_add]
    have hA' := chartCochain_cocycle d X A W hA i j k
    have hB' := chartCochain_cocycle d X B W hB i j k
    calc
      _ = (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map
            (CategoryTheory.homOfLE
              (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W j from inf_le_left)).op
            (cechPair (chartCochain d X A W hA) i j) +
          ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map
              (CategoryTheory.homOfLE
                (show W i ⊓ W j ⊓ W k ≤ W j ⊓ W k from
                  le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
              (cechPair (chartCochain d X A W hA) j k)) +
        (((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map
            (CategoryTheory.homOfLE
              (show W i ⊓ W j ⊓ W k ≤ W i ⊓ W j from inf_le_left)).op
            (cechPair (chartCochain d X B W hB) i j) +
          ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X)).obj.map
              (CategoryTheory.homOfLE
                (show W i ⊓ W j ⊓ W k ≤ W j ⊓ W k from
                  le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
              (cechPair (chartCochain d X B W hB) j k)) := by abel
      _ = _ := by rw [hA', hB']
  have hclassC := lineBundleClass_eq_cechToH d X C W hcover s g (by
    intro a b x
    rw [hpair, chartCochain_pair, chartCochain_pair]
    change (s a).toSection ⟨x.1, x.2.1⟩ =
      ((chartTransitionUnit d X A W hA a b * chartTransitionUnit d X B W hB a b :
        ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
          (Opposite.op (W a ⊓ W b)))ˣ) :
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) X).obj.obj
            (Opposite.op (W a ⊓ W b))) x • (s b).toSection ⟨x.1, x.2.2⟩
    rw [Units.val_mul, TauCeti.holomorphicStructureSheaf.mul_apply,
      chartTransitionUnit_apply, chartTransitionUnit_apply]
    exact hs a b x) hg
  have hclassA := lineBundleClass_eq_of_chartRelation d X A A W hA hcover
    frameA
    (fun a b x => by
      change (trivializationAt ℂ A a).localFrame (Module.Basis.singleton Unit ℂ) default x.1 =
        chartTransition ℂ X A a b x.1 •
          (trivializationAt ℂ A b).localFrame (Module.Basis.singleton Unit ℂ) default x.1
      exact chartFrame_relation_local ℂ X A (hA a x.2.1) (hA b x.2.2))
  have hclassB := lineBundleClass_eq_of_chartRelation d X B B W hB hcover
    frameB
    (fun a b x => by
      change (trivializationAt ℂ B a).localFrame (Module.Basis.singleton Unit ℂ) default x.1 =
        chartTransition ℂ X B a b x.1 •
          (trivializationAt ℂ B b).localFrame (Module.Basis.singleton Unit ℂ) default x.1
      exact chartFrame_relation_local ℂ X B (hB a x.2.1) (hB b x.2.2))
  rw [hclassC, hclassA, hclassB, ← TopCat.Sheaf.cechToH_add]
  exact TopCat.Sheaf.cechToH_congr _ _ (by
    change -(chartCochain d X A W hA + chartCochain d X B W hB) =
      -chartCochain d X A W hA + -chartCochain d X B W hB
    rw [neg_add]) _ _

end HodgeAtoms

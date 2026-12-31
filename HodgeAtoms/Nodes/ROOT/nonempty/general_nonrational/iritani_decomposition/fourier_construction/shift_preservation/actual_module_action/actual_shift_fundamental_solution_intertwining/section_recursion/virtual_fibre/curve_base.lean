module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.scheme_stack_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.curve_base_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_base_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_over_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_slice_charts.geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.equiv_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import TauCeti.AlgebraicGeometry.Stack.FullyFaithful

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

local notation "SC" => Spec (CommRingCat.of ℂ)

/-- Let `B` be smooth over the complex numbers and let `i : B' ⟶ B` be a closed immersion of a smooth scheme of
dimension `s'`. The fibre product with `B'` of the stack of prestable curves with `n` markings over `B` is smooth
of dimension `n - 3 + s'`, a substack of it, and every other base change of this stack is equivalent to it. -/
@[blueprint "HodgeAtoms.Stack.prestableCurve_baseChange"]
theorem prestableCurve_baseChange {B B' : Scheme.{0}} (b₀ : B ⟶ SC) (i : B' ⟶ B) [Smooth b₀]
    [Smooth (i ≫ b₀)] [AlgebraicGeometry.IsClosedImmersion i] (s' : ℕ)
    (hB' : SmoothAlgebraicStackOfDimension ⟨schemeStack B', schemeStackMap (i ≫ b₀)⟩ (s' : ℤ)) (n : ℕ)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B)) :
    let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
    let C : StackOver SC := ⟨BB.X, BB.toBase.vcomp (schemeStackMap b₀)⟩
    let A : StackOver SC := ⟨schemeStack B, schemeStackMap b₀⟩
    let A' : StackOver SC := ⟨schemeStack B', schemeStackMap (i ≫ b₀)⟩
    ∀ (t : StackOver.Hom C A) (_ : t.left = BB.toBase) (iS : StackOver.Hom A' A)
      (_ : iS.left = schemeStackMap i),
      SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t iS) ((n : ℤ) - 3 + s') ∧
      (∀ V, ((StackOver.twoFibreProductFst t iS).left.app V).toFunctor.Full ∧
        ((StackOver.twoFibreProductFst t iS).left.app V).toFunctor.Faithful) ∧
      ∀ (hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
        (hBS' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B')),
        let BB' := StackOver.ofSlice (prestableCurveStack n B') hBG' hBS'
        let C' : StackOver SC := ⟨BB'.X, BB'.toBase.vcomp (schemeStackMap (i ≫ b₀))⟩
        ∀ (k : StackInGroupoids.Hom BB'.X BB.X)
          (w : (k ≫ BB.toBase : BB'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
            BB'.toBase ≫ schemeStackMap i),
          IsTwoCartesianWithCell BB.toBase (schemeStackMap i) k BB'.toBase w →
          ∃ ℓ : StackOver.Hom C' (StackOver.twoFibreProduct t iS), ℓ.left.IsFiberwiseEquiv ∧
            Nonempty ((ℓ.left ≫ (StackOver.twoFibreProductFst t iS).left :
              BB'.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor) ≅ k) := by
  intro BB C A A' t ht iS hiS
  have liftKey : ∀ (hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
        (hBS' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B'))
        (k : StackInGroupoids.Hom (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').X BB.X)
        (w : (k ≫ BB.toBase :
            (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').X.toSchPseudofunctor ⟶
              (schemeStack B).toSchPseudofunctor) ≅
          (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').toBase ≫ schemeStackMap i),
        IsTwoCartesianWithCell BB.toBase (schemeStackMap i) k
          (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').toBase w →
        ∃ ℓ : StackOver.Hom ⟨(StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').X,
            (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').toBase.vcomp
              (schemeStackMap (i ≫ b₀))⟩
          (StackOver.twoFibreProduct t iS),
          ℓ.left.IsFiberwiseEquiv ∧
            Nonempty ((ℓ.left ≫ (StackOver.twoFibreProductFst t iS).left :
              (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').X.toSchPseudofunctor ⟶
                BB.X.toSchPseudofunctor) ≅ k) := by
    intro hBG' hBS' k w hcart
    obtain ⟨tl, tw⟩ := t
    obtain ⟨il, iw⟩ := iS
    have ht' : tl = BB.toBase := ht
    have hiS' : il = schemeStackMap i := hiS
    subst ht'
    subst hiS'
    obtain ⟨sq, hapex, hfst, hsnd, _⟩ := hcart.exists_square
    have hcart2 : IsTwoCartesian k
        (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').toBase BB.toBase
        (schemeStackMap i) := ⟨sq, hapex, hfst, hsnd⟩
    obtain ⟨cell, hlift⟩ := hcart2.exists_lift_isEquivalence
    let L : StackInGroupoids.Hom (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').X
        (twoFibreProductStack BB.toBase (schemeStackMap i)) :=
      TauCeti.Stack.twoFiberProduct.lift.{1, 0} BB.toBase (schemeStackMap i) k
        (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').toBase cell
    have hLeq : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv L :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff L).2
        (fun T => hlift (op T))
    refine ⟨CategoryTheory.Over.homMk L ?_, hLeq,
      ⟨TauCeti.Stack.twoFiberProduct.liftCompFst BB.toBase (schemeStackMap i) k
        (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').toBase cell⟩⟩
    apply strongTrans_eq_of_pt
    intro T y
    have e1 : SliceExtension.g ((L.app ⟨op T⟩).toFunctor.obj y).fst =
        SliceExtension.g ((k.app ⟨op T⟩).toFunctor.obj y) :=
      SliceExtension.g_eq_of_hom
        ((Pseudofunctor.StrongTrans.isoApp
          (TauCeti.Stack.twoFiberProduct.liftCompFst BB.toBase (schemeStackMap i) k
            (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS').toBase cell) ⟨op T⟩).hom.toNatTrans.app y)
    have e2 : SliceExtension.g ((k.app ⟨op T⟩).toFunctor.obj y) = SliceExtension.g y ≫ i :=
      ((Pseudofunctor.StrongTrans.isoApp cell ⟨op T⟩).hom.toNatTrans.app y).eq
    show SliceExtension.g ((L.app ⟨op T⟩).toFunctor.obj y).fst ≫ b₀ =
      SliceExtension.g y ≫ (i ≫ b₀)
    rw [e1, e2, Category.assoc]
  refine ⟨?_, ?_, liftKey⟩
  · have hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩) := fun V => markedCurveStack_isGroupoid n (op V.unop.left)
    have hBS' := prestableCurveStack_isStack n B'
    have : SmoothOfRelativeDimension s' (i ≫ b₀) :=
      smoothOfRelativeDimension_of_schemeStack (i ≫ b₀) s' hB'
    have hdimB' : SmoothAlgebraicStackOfDimension
        (StackOver.ofSlice (prestableCurveStack n B') hBG' hBS') ((n : ℤ) - 3 + s') :=
      prestableCurveStack_smoothAlgebraicStackOfDimension n (i ≫ b₀) hBG' hBS'
    have hdimC' := SmoothAlgebraicStackOfDimension.comp_base (i ≫ b₀) hdimB'
    obtain ⟨k, w, hcart⟩ := exists_twoCartesian_prestableCurveStack i n hBG hBS hBG' hBS'
    obtain ⟨ℓ, hℓeq, -⟩ := liftKey hBG' hBS' k w hcart
    exact ⟨twoFibreProduct_isAlgebraicStack t.left iS.left
        (prestableCurveSlice_isAlgebraicStack B n hBG hBS) (schemeStack_isAlgebraicStack B)
        (schemeStack_isAlgebraicStack B'),
      HodgeAtoms.IsSmoothOver.ofFiberwiseEquiv ℓ hℓeq hdimC'.2.1,
      hasDimensionAt_of_isFiberwiseEquiv ℓ hℓeq hdimC'.2.2⟩
  · intro V
    show ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} t.left iS.left).app V).toFunctor.Full ∧
      ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} t.left iS.left).app V).toFunctor.Faithful
    rw [ht, hiS]
    have hff : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseFullyFaithful (schemeStackMap i) := by
      rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff]
      intro T
      have : Mono i := inferInstance
      exact ⟨⟨fun φ => ⟨homOfEq (yoneda.obj B') ((cancel_mono i).1 (hom_eq (yoneda.obj B) φ)),
        hom_schemeFibre_eq _ _⟩⟩, ⟨fun _ => hom_schemeFibre_eq _ _⟩⟩
    have hfst := TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseFullyFaithful_fst
      BB.toBase (schemeStackMap i) hff
    exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff _).mp
      hfst V.as.unop

end HodgeAtoms.Stack

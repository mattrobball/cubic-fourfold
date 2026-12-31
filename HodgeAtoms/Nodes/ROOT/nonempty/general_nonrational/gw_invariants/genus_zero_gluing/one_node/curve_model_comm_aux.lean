module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.universal_curve_product
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- Transport of a commutation isomorphism across equalities of the source and target
pseudofunctors and heterogeneous equalities of the participating strong transformations. -/
theorem comm_transport_aux {P P' Q Q' Z M M' : SchPseudofunctor.{0}} (hP : P = P') (hQ : Q = Q')
    (hM : M = M') (q : Q ⟶ P) (q' : Q' ⟶ P') (hq : HEq q q') (b : P ⟶ Z) (b' : P' ⟶ Z)
    (hb : HEq b b') (c : Q ⟶ M) (c' : Q' ⟶ M') (hc : HEq c c') (π : M ⟶ Z) (π' : M' ⟶ Z)
    (hπ : HEq π π') (e : q ≫ b ≅ c ≫ π) : Nonempty (q' ≫ b' ≅ c' ≫ π') := by
  subst hP; subst hQ; subst hM
  rw [eq_of_heq hq, eq_of_heq hb, eq_of_heq hc, eq_of_heq hπ] at e
  exact ⟨e⟩

/-- A cast of a strong transformation along equalities of its source and target pseudofunctors
is heterogeneously equal to the original transformation. -/
theorem castHeq_hom₂_aux {Q Q' P P' : SchPseudofunctor.{0}} (hQ : Q = Q') (hP : P = P')
    (a : Q ⟶ P) : HEq (cast (show (Q ⟶ P) = (Q' ⟶ P') from by cases hQ; cases hP; rfl) a) a := by
  cases hQ; cases hP
  exact HEq.rfl

/-- The commutation isomorphism for the curve model of a prestable theory, transported from
the commutation isomorphism of the universal prestable curve over `Spec ℂ` along the slice
identifications of the universal square. -/
theorem curveModelCommAux {Y : SmoothProjectiveComplexVariety} {k : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T : PrestableTheory Y k β)
    {hBG : ∀ T_1 : (Over (Spec (.of ℂ)))ᵒᵖ,
        IsGroupoid ((prestableCurveStack k (Spec (.of ℂ))).obj ⟨T_1⟩)}
    {hBS : (prestableCurveStack k (Spec (.of ℂ))).IsStack
        (Scheme.fppfTopology.over (Spec (.of ℂ)))}
    {hCG : ∀ T_1 : (Over (Spec (.of ℂ)))ᵒᵖ,
        IsGroupoid (((universalPrestableCurve.{0} k).over (Spec (.of ℂ))).obj ⟨T_1⟩)}
    {hCS : ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))).IsStack
        (Scheme.fppfTopology.over (Spec (.of ℂ)))}
    (hB : sliceExtension (prestableCurveStack k (Spec (.of ℂ))) = T.B.toSchPseudofunctor)
    (hC : sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) =
        T.C.toSchPseudofunctor)
    (q : sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) ⟶
        sliceExtension (prestableCurveStack k (Spec (.of ℂ))))
    (hq : HEq (show (StackOver.ofSlice ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))
        hCG hCS).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice (prestableCurveStack k (Spec (.of ℂ))) hBG hBS).X.toSchPseudofunctor
        from q) T.q)
    {b₂ : sliceExtension (prestableCurveStack k (Spec (.of ℂ))) ⟶ markedCurveStack.{0} k}
    {c₂ : sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) ⟶
        (universalPrestableCurve.{0} k).data.curve}
    {bT : T.B.toSchPseudofunctor ⟶ markedCurveStack.{0} k}
    {cT : T.C.toSchPseudofunctor ⟶ curvePseudofunctor.{0} k}
    (hb : HEq b₂ bT) (hc : HEq c₂ cT)
    (e : q ≫ b₂ ≅ c₂ ≫ (universalPrestableCurve.{0} k).data.projection) :
    Nonempty (T.q ≫ bT ≅ cT ≫ projection.{0} k) := by
  have eqC : (StackOver.ofSlice ((universalPrestableCurve.{0} k).over (Spec (.of ℂ)))
        hCG hCS).X.toSchPseudofunctor =
      sliceExtension ((universalPrestableCurve.{0} k).over (Spec (.of ℂ))) :=
    StackOver.ofSlice_toSchPseudofunctor hCG hCS
  have eqB : (StackOver.ofSlice (prestableCurveStack k (Spec (.of ℂ)))
        hBG hBS).X.toSchPseudofunctor =
      sliceExtension (prestableCurveStack k (Spec (.of ℂ))) :=
    StackOver.ofSlice_toSchPseudofunctor hBG hBS
  have hq' : HEq q T.q :=
    (castHeq_hom₂_aux eqC.symm eqB.symm q).symm.trans
      ((castHeq_hom₂_aux eqC eqB (show _ from q)).trans hq)
  exact comm_transport_aux hB hC (universalPrestableCurve.{0} k).data.curve_isCurve
    q T.q hq' b₂ bT hb c₂ cT hc _ _ (universalPrestableCurve.{0} k).data.projection_isForgetful e

end HodgeAtoms.Stack

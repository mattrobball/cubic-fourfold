module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.smoothing_ambient
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.projective_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.postcomp_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.model_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smoothing_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.smoothing_dimension

/-! # The smoothing family of the stable maps to a variety in a projective space -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "pf(" X ")" => StackInGroupoids.toSchPseudofunctor X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))

/-- **The stacks of prestable curves of two varieties.** Let `T` and `T'` be theories for `Y` and `A` with
their curve models, and let `g` send a stable map to `Y` to its composite with `Y ⟶ A`. Then there is an equivalence
`a` from the prestable curves of `T'` to those of `T` over the complex numbers, the universal curve of `T'` is pulled
back from that of `T`, and `a` carries the curve of the composite stable map to the curve of the stable map. -/
theorem PrestableTheory.CurveModel.exists_equiv_postcomp {Y A : SmoothProjectiveComplexVariety}
    {j : Y.over ⟶ A.over} {k : ℕ} {β : H₂(Y)} {d : H₂(A)} {g : StackOver.Hom M(Y,k,β) M(A,k,d)}
    (hg : QrrFlowGRRPostcomp j g) {T : PrestableTheory Y k β} (μ : T.CurveModel)
    {T' : PrestableTheory A k d} (μ' : T'.CurveModel) :
    ∃ (a : StackInGroupoids.Hom T'.B T.B) (t : StackInGroupoids.Hom T'.C T.C),
      a.IsFiberwiseEquiv ∧ IsTwoCartesian t T'.q T.q a ∧
      (T'.p.vcomp a).vcomp T.theory.b = M(A,k,d).toBase ∧
      Nonempty (Cell(M(Y,k,β).X, T.B; g.left.vcomp (T'.p.vcomp a), T.p)) := by
  obtain ⟨a, t, ha, -, hsq, ⟨eb⟩, ⟨es⟩, -⟩ :=
    CurveStackModel.exists_equiv μ'.toCurveStackModel μ.toCurveStackModel
  obtain ⟨ec⟩ := μ.postcomp_curve hg μ'
  have h1 : T.p.vcomp T.theory.b = M(Y,k,β).toBase := Over.w T.map
  have h2 : T'.p.vcomp T'.theory.b = M(A,k,d).toBase := Over.w T'.map
  have h3 : g.left.vcomp M(A,k,d).toBase = M(Y,k,β).toBase := Over.w g
  let p' : pf(M(A,k,d).X) ⟶ pf(T'.B) := T'.p
  let s : pf(T.B) ⟶ pf(schemeStack (Spec (.of ℂ))) := T.theory.b
  let s' : pf(T'.B) ⟶ pf(schemeStack (Spec (.of ℂ))) := T'.theory.b
  have h4 : p' ≫ s' = M(A,k,d).toBase := h2
  refine ⟨a, t, ha, hsq, ?_, ?_⟩
  · refine (hom_schemeStack_eq_of_iso (f := T'.p.vcomp (Pseudofunctor.StrongTrans.vcomp a T.theory.b))
      (f' := T'.p.vcomp T'.theory.b) (Bicategory.whiskerLeftIso p' es)).trans h2 |> fun h => ?_
    exact (hom_schemeStack_eq_of_iso (Bicategory.associator p' a s)).trans h
  · exact nonempty_base_cell g.left T'.p T.p a μ.base_equiv eb es ec
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (h1.trans (h3.symm.trans (congrArg (Pseudofunctor.StrongTrans.vcomp g.left) h2.symm))))

/-- **The smoothing family of a variety in a projective space.** Let `Y ⟶ A` be a map to a projective space whose
composition with stable maps is `g`. The stable maps to `A` with their universal curve are a smoothing family for the
universal curve of the stable maps to `Y`. It is pulled back from the universal prestable curve along a smooth
faithful map, compatibly with the maps from the curve over the stable maps to `Y`. If the family has dimension `s`,
its nodes have dimension `s - 2`. -/
theorem PrestableTheory.CurveModel.exists_smoothingAmbient_of_projective {Y A : SmoothProjectiveComplexVariety}
    (m : ℕ) (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m + 1)) (Spec (.of ℂ)))))
    {j : Y.over ⟶ A.over} {k : ℕ} {β : H₂(Y)} {d : H₂(A)} {g : StackOver.Hom M(Y,k,β) M(A,k,d)}
    (hg : QrrFlowGRRPostcomp j g) {T : PrestableTheory Y k β} (μ : T.CurveModel)
    {T' : PrestableTheory A k d} (μ' : T'.CurveModel)
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM)
    (π : StackOver.Hom curve(U,M(Y,k,β)) M(Y,k,β)) (hπ : π.left = U.π)
    (κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T)) (hκ : IsTwoCartesian U.π κ.left T.p T.q) :
    ∃ (B : GWSmoothingAmbient π) (h : StackOver.Hom B.total curves(T)) (h₀ : StackOver.Hom B.base T.base)
      (s : ℤ), SmoothAlgebraicStackOfDimension B.total s ∧ SmoothAlgebraicStackOfDimension B.nodes (s - 2) ∧
      IsTwoCartesian h.left B.family.left T.q h₀.left ∧
      IsRepresentableWith (HoldsViaSome @Smooth) h.left ∧ IsRepresentableWith (HoldsViaSome @Smooth) h₀.left ∧
      (∀ S : Scheme.{0}, (h₀.left.app ⟨op S⟩).toFunctor.Faithful) ∧
      Nonempty (Cell(U.U, T.C; B.toTotal.left.vcomp h.left, κ.left)) := by
  have hMA := stableMapDMRealization_dm A k d
  let W := chosenStableMapMarkedCotangentPresentation A k d hMA.1
  let ρ : StackOver.Hom curve(W,M(A,k,d)) M(A,k,d) := Over.homMk W.π rfl
  obtain ⟨S, -⟩ := exists_presentation_sections W
  obtain ⟨l, -, -, hκ', -⟩ := nodePresentationCartesian μ' W S
  obtain ⟨a, t, ha, hsq, hbase, ⟨e⟩⟩ := μ.exists_equiv_postcomp hg μ'
  obtain ⟨sq, w, cart, over⟩ := exists_family_square hκ' hκ hsq g.left e
  generalize l.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} T'.p T'.q) = κ' at hκ' sq over
  let h₀ : StackOver.Hom M(A,k,d) T.base := Over.homMk (T'.p.vcomp a) hbase
  let h : StackOver.Hom curve(W,M(A,k,d)) curves(T) := Over.homMk (κ'.vcomp t) (sq.comp_base_eq T.theory.b hbase)
  let b : StackOver.Hom curve(U,M(Y,k,β)) curve(W,M(A,k,d)) :=
    Over.homMk w (cart.comp_base_eq M(A,k,d).toBase (Over.w g))
  have sm₀ : IsRepresentableWith (HoldsViaSome @Smooth) h₀.left :=
    compositionRepresentable_of_comp (P₁ := @Smooth) (P₂ := @Smooth) (P₃ := @Smooth)
      (fun k l _ _ => inferInstance) T'.p a (μ'.p_smooth m hA)
      (isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Smooth) (fun S => inferInstance) a ha)
  have sm : IsRepresentableWith (HoldsViaSome @Smooth) h.left :=
    isRepresentableWith_fst_of_isTwoCartesian sq sm₀
  have ff : ∀ S : Scheme.{0}, (h₀.left.app ⟨op S⟩).toFunctor.Faithful := fun S => by
    have h1 := PrestableTheory.p_faithful μ' S
    have h2 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff a).1 ha S
    exact inferInstanceAs ((T'.p.app ⟨op S⟩).toFunctor ⋙ (a.app ⟨op S⟩).toFunctor).Faithful
  have s := qrrFlowGRRProjectiveAmbient_smooth A m hA k d
  have dM : SmoothAlgebraicStackOfDimension M(A,k,d) (gwVirtualDimension A k d) :=
    ⟨hMA.1.isAlgebraicStack, s, qrrExpectedDimension A m hA k d s⟩
  have st := qrrMarkedSmooth A m hA k d W
  obtain ⟨chart, et, sur⟩ := qrrMarkedChart W
  have ft := qrrMarkedDM W ρ rfl chart et sur
  have hf : IsFlatMorphismDMStacks ρ.left ∧ IsPureRelativeDimensionDMStacks ρ.left 1 := qrrMarkedFlat W
  obtain ⟨N, hn, sn, i, reg, L, c, cl, u, nsq, fp, sing⟩ :=
    qrrNodalCenter ft hMA ρ s st chart et sur
  have cart' : IsTwoCartesian b.left π.left ρ.left g.left := by
    rw [hπ]
    exact cart
  obtain ⟨d1, d2⟩ := smoothDimensions_of_curve_family hn ft hMA dM st sn ρ hf.1 hf.2 i reg
  exact ⟨⟨_, _, N, ft, hMA, hn, st, s, sn, ρ, b, g, cart', i, reg, chart, et, sur, L, c, cl, u, nsq,
    fp, sing⟩, h, h₀, gwVirtualDimension A k d + 1, d1, by convert d2 using 1; ring, sq, sm, sm₀, ff, over⟩

end HodgeAtoms.Stack

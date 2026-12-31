module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_section_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_presentation_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_stable_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_glued_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_point.node_value
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- **The node of the glued stable maps.** The universal curve of the stable maps is the universal prestable
curve pulled back to them. The nodes of the glued stable maps over `Q` give a map from `Q` to this curve. It
lies over the node of the curves glued over `D`. If `Q` is étale over the stable maps whose curve is glued
over `D`, then it is étale over the points of the universal curve that lie over this node. -/
theorem exists_nodePoint {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel) (_ : IsAlgebraicStack D.X)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) (hc : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c)
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (hn : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    (he : IsRepresentableWith (HoldsViaSome @Etale)
      (show Q.X.toSchPseudofunctor ⟶ (twoFibreProductStack T.p γ.left).toSchPseudofunctor from
        twoFibreProductLift.{0, 1} T.p γ.left g.left q.left c))
    {hM : IsDeligneMumford M(Y,k,β).X} (U : StableMapMarkedCotangentPresentation Y k β hM) :
    ∃ (κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T)) (ν : StackOver.Hom Q curve(U,M(Y,k,β)))
      (c' : Cell(Q.X, T.C; ν.left.vcomp κ.left, q.left.vcomp node(N,γ,T))),
      IsTwoCartesian U.π κ.left T.p T.q ∧ G.IsNode U ν.left ∧
      IsRepresentableWith (HoldsViaSome @Etale)
        (show Q.X.toSchPseudofunctor ⟶ (twoFibreProductStack κ.left node(N,γ,T)).toSchPseudofunctor from
          twoFibreProductLift.{0, 1} κ.left node(N,γ,T) ν.left q.left c') := by
  let := degreeStableMapProperty_isClosed Y k β
  obtain ⟨A,hA⟩ := exists_presentation_sections_iff U
  obtain ⟨l,o,hl,hκ,hpt⟩ := nodePresentationCartesian μ U A
  let i : D.X.toSchPseudofunctor ⟶ (twoFibreProductStack γ.left T.q).toSchPseudofunctor :=
    N.s.vcomp N.l
  let m : D.X.toSchPseudofunctor ⟶ T.C.toSchPseudofunctor := node(N,γ,T)
  let δ : i ≫ pulledCurves γ.left T.q ≅ 𝟙 D.X.toSchPseudofunctor :=
    Bicategory.associator (B := SchPseudofunctor.{0}) N.s N.l (pulledCurves γ.left T.q) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) N.s N.overL.symm ≪≫ N.sectionL.symm
  let σ : m ≫ T.q ≅ γ.left :=
    Bicategory.associator (B := SchPseudofunctor.{0}) i (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ.left T.q) T.q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) i (twoFibreProductComm γ.left T.q).symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) i (pulledCurves γ.left T.q) γ.left).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) δ γ.left ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) γ.left
  obtain ⟨ν,α,β',het,eq⟩ := nodeSectionEtale
    (Q := Q.X) (D := D.X) (U := U.U) (M := M(Y,k,β).X) (C := T.C) (B := T.B) T.p T.q l hl m σ c he
  let r : U.U.toSchPseudofunctor ⟶ T.C.toSchPseudofunctor :=
    l.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p T.q)
  let a : ν ≫ U.π ≅ g.left := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ν o ≪≫ α
  obtain ⟨hb⟩ := T.theory.valid.2.2.1
  let h : r ≫ T.q ≅ U.π ≫ T.p :=
    Bicategory.associator (B := SchPseudofunctor.{0}) l (TauCeti.Stack.twoFiberProduct.snd.{1,0} T.p T.q) T.q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l (twoFibreProductComm T.p T.q).symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) l (pulledCurves T.p T.q) T.p).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) o.symm T.p
  let b : r ≫ (T.q ≫ T.theory.b) ≅ U.π ≫ M(Y,k,β).toBase :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) r T.q T.theory.b).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) h T.theory.b ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) U.π T.p T.theory.b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) U.π hb
  let eg : Cell(Q.X, schemeStack (Spec (.of ℂ)); g.left.vcomp M(Y,k,β).toBase, Q.toBase) :=
    eqToIso (Over.w g)
  let j : ν ≫ (U.π ≫ M(Y,k,β).toBase) ≅ Q.toBase :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) ν U.π M(Y,k,β).toBase).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a M(Y,k,β).toBase ≪≫ eg
  let κ : StackOver.Hom curve(U,M(Y,k,β)) curves(T) :=
    Over.homMk r (hom_schemeStack_eq_of_iso (X := U.U) b)
  let v : StackOver.Hom Q curve(U,M(Y,k,β)) :=
    Over.homMk ν (hom_schemeStack_eq_of_iso (X := Q.X) j)
  refine ⟨κ,v,β',hκ,G.isNode_of_point U ν ⟨a⟩ ?_,het⟩
  intro W z ξ hξ s hs hs'
  let S := W.left
  let t := LocallyDiscrete.mk (op S)
  let u := fib[ν,t].obj z
  let w := fib[l,t].obj u
  let d := fib[q.left,t].obj z
  let y' := fib[i,t].obj d
  let f := cellAt N.overL.inv t (fib[N.s,t].obj d) ≫ cellAt N.sectionL.inv t d
  let s' := (stableMapCurveMark i₁ ((CoGrothendieck.map x.left).obj ⟨S,z⟩)).1 ≫ (G.glue ⟨S,z⟩).left
  have hσ : cellAt σ.hom t d = cellAt (twoFibreProductComm γ.left T.q).inv t y' ≫
      fib[γ.left,t].map f := by
    change 𝟙 _ ≫ cellAt (twoFibreProductComm γ.left T.q).inv t y' ≫ 𝟙 _ ≫
      fib[γ.left,t].map (𝟙 _ ≫ f) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hv := nodeStableValue μ γ.left S w y' (cellAt α.hom t z) (cellAt c.hom t z)
    (cellAt β'.hom t z) f ((eq t z).trans (by rw [hσ])) s'
      (nodeGluedMark μ μ₁ μ₂ G H e₁ e₂ c hc N hn S z)
  let F := CoGrothendieck.ι M(Y,k,β).X.toSchPseudofunctor S ⋙ stableMapCurve Y k β
  let e' : fib[g.left,t].obj z ≅ fib[U.π,t].obj u :=
    @asIso _ _ _ _ (cellAt a.inv t z) ((M(Y,k,β).X.isGroupoid S).all_isIso _)
  have hp : s' ≫ F.map e'.hom = (A.point ⟨S,u⟩).1 := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, ← hv, Category.assoc, ← yoneda.map_comp]
    change _ ≫ yoneda.map (F.map (cellAt α.hom t z) ≫ F.map (cellAt α.inv t z ≫ cellAt o.inv t u)) = _
    have inv : cellAt α.hom t z ≫ cellAt α.inv t z = 𝟙 _ :=
      congrArg (fun k => cellAt k t z) α.hom_inv_id
    rw [← F.map_comp, ← Category.assoc, inv, Category.id_comp]
    exact (nodePresentationVertical μ S w (cellAt o.inv t u)).trans (hpt S u)
  obtain ⟨θ,hθ⟩ := stableMapCurve_map_of_heq hξ e' s s'
    (hs'.trans ((eqToHom_comp_heq _ _).symm.trans (heq_of_eq (Category.assoc _ _ _).symm))) hp
  exact (hA W.left W.hom ξ s hs _).2 ⟨θ,hθ⟩

end HodgeAtoms.Stack

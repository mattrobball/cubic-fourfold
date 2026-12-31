module
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.maps_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_match
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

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
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))


local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

/-- On objects of a fibre, the base change by the identity is the identity. -/
theorem bigJFixed_base_identity {Q L D : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom Q D) (π : StackInGroupoids.Hom L D)
    (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : (twoFibreProductStack q π).toSchPseudofunctor.obj a) :
    let j := Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor
    let u := pulledCurveBaseMap (p := q) (q := j.vcomp q) π j (Iso.refl _)
    (u.app a).toFunctor.obj w = w := by
  intro j u
  have hh : ((u.app a).toFunctor.obj w).iso.hom = w.iso.hom := by
    change (𝟙 _ ≫ (𝟙 _ ≫ w.iso.hom)) = _
    simp
  exact congrArg (fun i => (⟨w.fst,w.snd,i⟩ : (twoFibreProductStack q π).toSchPseudofunctor.obj a))
    (Iso.ext hh)

/-- The point of the universal curve only depends on the components of
the comparison cell, even when an identity base map has been inserted. -/
theorem bigJFixed_identity_curve {Q M B C D : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (π : StackInGroupoids.Hom C B)
    (q : StackInGroupoids.Hom Q D) (g : StackInGroupoids.Hom Q M)
    (b : StackInGroupoids.Hom D B) (c : Cell(Q,B; g.vcomp p, q.vcomp b)) :
    let q' := (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor).vcomp q
    ∀ (c' : Cell(Q,B; g.vcomp p, q'.vcomp b))
      (a : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (w : (twoFibreProductStack q (pulledCurves b π)).toSchPseudofunctor.obj a),
      (∀ z, (c'.hom.as.app a).toNatTrans.app z = (c.hom.as.app a).toNatTrans.app z) →
      ((pulledFamilyMap p π q g b c).app a).toFunctor.obj w =
        ((pulledFamilyMap p π q' g b c').app a).toFunctor.obj w := by
  intro q' c' a w he
  let v := (b.app a).toFunctor.map w.iso.hom
  let f := fun u : (p.app a).toFunctor.obj ((g.app a).toFunctor.obj w.fst) ⟶
      (b.app a).toFunctor.obj ((q.app a).toFunctor.obj w.fst) =>
    𝟙 _ ≫ u ≫ 𝟙 _ ≫ v ≫ 𝟙 _ ≫ w.snd.iso.hom ≫ 𝟙 _
  let obj := fun u => (⟨(g.app a).toFunctor.obj w.fst, w.snd.snd, asIso (f u)⟩ :
    (twoFibreProductStack p π).toSchPseudofunctor.obj a)
  have h₁ : ((pulledFamilyMap p π q g b c).app a).toFunctor.obj w =
      obj ((c.hom.as.app a).toNatTrans.app w.fst) := by
    exact congrArg (fun i => (⟨(g.app a).toFunctor.obj w.fst, w.snd.snd,i⟩ :
      (twoFibreProductStack p π).toSchPseudofunctor.obj a)) (Iso.ext (by rfl))
  have h₂ : ((pulledFamilyMap p π q' g b c').app a).toFunctor.obj w =
      obj ((c'.hom.as.app a).toNatTrans.app w.fst) := by
    exact congrArg (fun i => (⟨(g.app a).toFunctor.obj w.fst, w.snd.snd,i⟩ :
      (twoFibreProductStack p π).toSchPseudofunctor.obj a)) (Iso.ext (by rfl))
  exact h₁.trans ((congrArg obj (he w.fst).symm).trans h₂.symm)

/-- Inserting an identity in a base map leaves the pulled inclusion
of a curve piece unchanged on the objects of each fibre. -/
theorem bigJFixed_identity_piece {Q D C L : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom Q D) {π : StackInGroupoids.Hom C D}
    {πL : StackInGroupoids.Hom L D} (l : StackInGroupoids.Hom L C)
    (over : Cell(L,D; πL, l.vcomp π))
    (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : (twoFibreProductStack q πL).toSchPseudofunctor.obj a) :
    let q' := (Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor).vcomp q
    ((pulledCurvePiece q l over).app a).toFunctor.obj w =
      ((pulledCurvePiece q' l over).app a).toFunctor.obj w := by
  intro q'
  let f := w.iso.hom ≫ (over.hom.as.app a).toNatTrans.app w.snd ≫ 𝟙 _
  let z : (twoFibreProductStack q π).toSchPseudofunctor.obj a :=
    ⟨w.fst,(l.app a).toFunctor.obj w.snd,asIso f⟩
  trans z
  · exact congrArg (fun i => (⟨w.fst,(l.app a).toFunctor.obj w.snd,i⟩ :
      (twoFibreProductStack q π).toSchPseudofunctor.obj a)) (Iso.ext (by rfl))
  · exact congrArg (fun i => (⟨w.fst,(l.app a).toFunctor.obj w.snd,i⟩ :
      (twoFibreProductStack q π).toSchPseudofunctor.obj a)) (Iso.ext (by rfl))

/-- Transport a restriction comparison from the identity base change
back to the original pulled family. -/
theorem bigJFixed_cut_restrict {Q M B C D L : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (p : StackInGroupoids.Hom M B) (π : StackInGroupoids.Hom C B)
    (q : StackInGroupoids.Hom Q D) (g : StackInGroupoids.Hom Q M)
    (b : StackInGroupoids.Hom D B) (c : Cell(Q,B; g.vcomp p, q.vcomp b))
    (πL : StackInGroupoids.Hom L D) (l : StackInGroupoids.Hom L (twoFibreProductStack b π))
    (over : Cell(L,D; πL, l.vcomp (pulledCurves b π)))
    (G : StackInGroupoids.Hom (twoFibreProductStack p π) (schemeStack Y))
    (f₁ : StackInGroupoids.Hom (twoFibreProductStack q πL) (schemeStack Y)) :
    let j := Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor
    let q' := j.vcomp q
    let f := (pulledFamilyMap p π q g b c).vcomp G
    ∀ (c' : Cell(Q,B; g.vcomp p, q'.vcomp b)),
    (∀ a z, (c'.hom.as.app a).toNatTrans.app z = (c.hom.as.app a).toNatTrans.app z) →
    Cell(twoFibreProductStack q' πL, schemeStack Y;
      (pulledCurveBaseMap (p := q) (q := q') πL j (Iso.refl _)).vcomp f₁,
      (pulledCurvePiece q' l over).vcomp ((pulledFamilyMap p π q' g b c').vcomp G)) →
    Nonempty (Cell(twoFibreProductStack q πL, schemeStack Y; (pulledCurvePiece q l over).vcomp f, f₁)) := by
  intro j q' f c' he v
  have h (a : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (w : (twoFibreProductStack q πL).toSchPseudofunctor.obj a) :
      (((pulledCurvePiece q l over).vcomp f).app a).toFunctor.obj w = (f₁.app a).toFunctor.obj w := by
    have hv := congrArg (fun z => (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app z a)).obj w) (hom_schemeStack_eq_of_iso v)
    change (f₁.app a).toFunctor.obj _ = _ at hv
    have hh := bigJFixed_identity_curve p π q g b c c' a
      (((pulledCurvePiece q l over).app a).toFunctor.obj w) (he a)
    have hh' := hh.trans (congrArg ((pulledFamilyMap p π q' g b c').app a).toFunctor.obj
      (bigJFixed_identity_piece q l over a w))
    exact (congrArg (G.app a).toFunctor.obj hh').trans (hv.symm.trans (congrArg (f₁.app a).toFunctor.obj
      (bigJFixed_base_identity q πL a w)))
  exact ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents
      (fun w => eqToIso (h a w)) (fun φ => Discrete.hom_eq)))
    (by intro a b f; ext k; exact Discrete.hom_eq)⟩

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- The actual maps of a cut restrict to both families and their attaching
sections have the same value in the target. -/
theorem bigJFixed_cut_maps {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) (hc : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c)
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (hn : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H) :
    let f := maps(T,q.left,g.left,γ.left,c)
    let f₁ := maps(T₁,q.left,x.left,a₁.left,e₁)
    let f₂ := maps(T₂,q.left,y.left,a₂.left,e₂)
    let t := x.left.vcomp value(Y,n₁,β₁,i₁)
    Nonempty (Cell(twoFibreProductStack q.left (pulledCurves a₁.left T₁.q), schemeStack Y.scheme;
      (pulledCurvePiece q.left N.l N.overL).vcomp f, f₁)) ∧
    Nonempty (Cell(twoFibreProductStack q.left (pulledCurves a₂.left T₂.q), schemeStack Y.scheme;
      (pulledCurvePiece q.left N.r N.overR).vcomp f, f₂)) ∧
    Nonempty (Cell(Q.X, schemeStack Y.scheme; (pulledCurveSection q.left N.s N.sectionL).vcomp f₁, t)) ∧
    Nonempty (Cell(Q.X, schemeStack Y.scheme; (pulledCurveSection q.left N.t N.sectionR).vcomp f₂, t)) := by
  intro f f₁ f₂ t
  let j := Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor
  let c' := c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q.left).symm γ.left
  have he (a : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : Q.X.toSchPseudofunctor.obj a) :
      (c'.hom.as.app a).toNatTrans.app z = (c.hom.as.app a).toNatTrans.app z := by
    change (c.hom.as.app a).toNatTrans.app z ≫ (γ.left.app a).toFunctor.map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  refine ⟨?_,?_,PrestableTheory.maps_mark μ₁ q.left x.left a₁.left e₁ i₁ N.s N.sectionL hn.left_mark,?_⟩
  · obtain ⟨v⟩ := PrestableTheory.maps_restrict μ₁ μ j q.left x.left g.left a₁.left γ.left
      e₁ c' N.l N.overL (fun d => (H.glue d).left.left) hn.left_point
      (fun h => H.left_comm h) (fun z => ⟨(G.glue z).left, (G.glue z).left_map, by rw [he]; exact hc.left z⟩)
    exact bigJFixed_cut_restrict T.p T.q q.left g.left γ.left c (pulledCurves a₁.left T₁.q)
      N.l N.overL T.theory.F f₁ c' he v
  · obtain ⟨v⟩ := PrestableTheory.maps_restrict μ₂ μ j q.left y.left g.left a₂.left γ.left
      e₂ c' N.r N.overR (fun d => (H.glue d).right.left) hn.right_point
      (fun h => H.right_comm h) (fun z => ⟨(G.glue z).right, (G.glue z).right_map, by rw [he]; exact hc.right z⟩)
    exact bigJFixed_cut_restrict T.p T.q q.left g.left γ.left c (pulledCurves a₂.left T₂.q)
      N.r N.overR T.theory.F f₂ c' he v
  · obtain ⟨v⟩ := PrestableTheory.maps_mark μ₂ q.left y.left a₂.left e₂ i₂ N.t N.sectionR hn.right_mark
    refine ⟨v ≪≫ Pseudofunctor.StrongTrans.isoMk
      (fun a => Cat.Hom.isoMk (NatIso.ofComponents
        (fun w => schemeStack_iso_mk (G.eval_node a.as.unop w).symm)
        (fun φ => Discrete.hom_eq))) ?_⟩
    intro a b h
    ext k
    exact Discrete.hom_eq

end HodgeAtoms.Stack

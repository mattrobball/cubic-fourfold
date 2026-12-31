module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_product_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.maps_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_etale

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "dimY(" Y ")" => TopologicalSpace.dim (SmoothProjectiveComplexVariety.over Y).left
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)

/-- The curves of the maps to `Y` of the piece `T`, pulled back to `W ⟶ D` along `z` and `a`, with
their map to `Y`. -/
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))

/-- The value at an object of a cell restricted along a map and rebracketed. -/
private theorem restricted_cell_app {Q P A B D : StackInGroupoids.{0}} (f : StackInGroupoids.Hom Q P)
    {x : StackInGroupoids.Hom P A} {t : StackInGroupoids.Hom A B} {p : StackInGroupoids.Hom P D}
    {a : StackInGroupoids.Hom D B} (e : Cell(P, B; x.vcomp t, p.vcomp a)) (S : Scheme.{0})
    (z : Q.toSchPseudofunctor.obj ⟨op S⟩) :
    ((Bicategory.associator (B := SchPseudofunctor.{0}) f x t ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f e ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) f p a).symm).hom.as.app ⟨op S⟩).toNatTrans.app z =
      (e.hom.as.app ⟨op S⟩).toNatTrans.app ((f.app ⟨op S⟩).toFunctor.obj z) := by
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- **The glued curves over the product of the stacks of prestable curves.** Gluing two prestable curves
at the marks `i₁` and `i₂` gives a map `γ` from the product `D` of the stacks of prestable curves of the
two pieces to the stack of prestable curves with the remaining marks. The universal curve pulled back
along `γ` is glued from the universal curves of the pieces along one section of each. On the locus `Q`
where the values at the two marks agree, the stable maps glued from the two pieces lie over `γ`, their
maps to `Y` restrict to those of the pieces, and `Q` is étale over the stable maps to `Y` whose curve is
glued by `γ`. -/
theorem exists_gluedCurves {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} (hβ : β₁ + β₂ = β)
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {P D : StackOver (Spec (.of ℂ))} (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    (xy : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase)
    (T₁ : PrestableTheory Y n₁ β₁) (T₂ : PrestableTheory Y n₂ β₂) (T : PrestableTheory Y k β)
    (hD : IsAlgebraicStack D.X) (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase) (p : StackOver.Hom P D)
    (e₁ : Cell(P.X, T₁.B; x.left.vcomp T₁.p, p.left.vcomp a₁.left))
    (e₂ : Cell(P.X, T₂.B; y.left.vcomp T₂.p, p.left.vcomp a₂.left))
    (test : StackOver.Hom P (schemeOverStack sq(Y.over)))
    (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
    (hi : i.left = schemeStackMap (pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) rfl))
    (hv₁ : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom)),
      x.left.vcomp value(Y,n₁,β₁,i₁))))
    (hv₂ : Nonempty (Cell(P.X, schemeStack Y.over.left;
      test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom)),
      y.left.vcomp value(Y,n₂,β₂,i₂))))
    (g : StackOver.Hom (StackOver.twoFibreProduct test i) M(Y,k,β))
    (G : OneNodeCutGluing Y i₁ i₂ e matched(test,i,x,M(Y,n₁,β₁)) matched(test,i,y,M(Y,n₂,β₂)) g) :
    let Q := StackOver.twoFibreProduct test i
    let f : StackInGroupoids.Hom Q.X P.X := (StackOver.twoFibreProductFst test i).left
    let q : StackInGroupoids.Hom Q.X D.X := f.vcomp p.left
    ∃ (γ : StackOver.Hom D T.base)
      (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q)
        (pulledCurves a₂.left T₂.q))
      (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.vcomp γ.left))
      (F : GluedMaps (p := p.left) (q := q) N f (Iso.refl _) Y.scheme),
      IsRepresentableWith (HoldsViaSome @Etale)
        (show Q.X.toSchPseudofunctor ⟶ (twoFibreProductStack T.p γ.left).toSchPseudofunctor from
          twoFibreProductLift.{0, 1} T.p γ.left g.left q c) ∧
      Nonempty (Cell(_, schemeStack Y.scheme; maps(T₁,p.left,x.left,a₁.left,e₁), F.fL)) ∧
      Nonempty (Cell(_, schemeStack Y.scheme; maps(T₂,p.left,y.left,a₂.left,e₂), F.fR)) ∧
      Nonempty (Cell(_, schemeStack Y.scheme; maps(T,q,g.left,γ.left,c), F.f)) ∧
      Nonempty (Cell(P.X, schemeStack Y.scheme; F.valueL,
        test.left.vcomp (schemeStackMap (pullback.fst Y.over.hom Y.over.hom)))) ∧
      Nonempty (Cell(P.X, schemeStack Y.scheme; F.valueR,
        test.left.vcomp (schemeStackMap (pullback.snd Y.over.hom Y.over.hom)))) := by
  intro Q f q
  obtain ⟨μ₁⟩ := T₁.exists_curveModel
  obtain ⟨μ₂⟩ := T₂.exists_curveModel
  obtain ⟨μ⟩ := T.exists_curveModel
  obtain ⟨γ, ⟨H⟩⟩ := exists_gluedBase i₁ i₂ e μ μ₁ μ₂ a₁ a₂
  obtain ⟨c, hc⟩ := exists_gluedCell (Q := StackOver.twoFibreProduct test i) (q := matched(test,i,p,D))
    (γ := γ) μ μ₁ μ₂ G H
    (Bicategory.associator (B := SchPseudofunctor.{0}) f x.left T₁.p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f e₁ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) f p.left a₁.left).symm)
    (Bicategory.associator (B := SchPseudofunctor.{0}) f y.left T₂.p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f e₂ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) f p.left a₂.left).symm)
  obtain ⟨N, hN⟩ := exists_nodeFamily hD ⟨eqToIso ((Over.w a₁).trans (Over.w γ).symm)⟩
    ⟨eqToIso ((Over.w a₂).trans (Over.w γ).symm)⟩ H
  have etale := gluedMaps_etale hβ hP hD x y xy μ μ₁ μ₂ a₁ a₂ cart test i hi hv₁ hv₂
    (𝟙 (StackOver.twoFibreProduct test i).toOver) (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
    matched(test,i,x,M(Y,n₁,β₁)) matched(test,i,y,M(Y,n₂,β₂)) g
    ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _⟩ ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _⟩
    G matched(test,i,p,D) γ H _ _ c hc
  have rL := T₁.maps_restrict μ₁ μ f p.left x.left g.left a₁.left γ.left e₁ c N.l N.overL
    (fun d => (H.glue d).left.left) hN.left_point (fun t => H.left_comm t)
    (fun z => ⟨(G.glue z).left, (G.glue z).left_map,
      by
        have h := hc.left z
        rw [restricted_cell_app] at h
        exact h⟩)
  have rR := T₂.maps_restrict μ₂ μ f p.left y.left g.left a₂.left γ.left e₂ c N.r N.overR
    (fun d => (H.glue d).right.left) hN.right_point (fun t => H.right_comm t)
    (fun z => ⟨(G.glue z).right, (G.glue z).right_map, by
        have h := hc.right z
        rw [restricted_cell_app] at h
        exact h⟩)
  obtain ⟨vL⟩ := T₁.maps_mark μ₁ p.left x.left a₁.left e₁ i₁ N.s N.sectionL hN.left_mark
  obtain ⟨vR⟩ := T₂.maps_mark μ₂ p.left y.left a₂.left e₂ i₂ N.t N.sectionR hN.right_mark
  obtain ⟨w₁⟩ := hv₁
  obtain ⟨w₂⟩ := hv₂
  exact ⟨γ, N, c, ⟨_, _, _, rL, rR⟩, etale, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨vL ≪≫ w₁.symm⟩,
    ⟨vR ≪≫ w₂.symm⟩⟩

end HodgeAtoms

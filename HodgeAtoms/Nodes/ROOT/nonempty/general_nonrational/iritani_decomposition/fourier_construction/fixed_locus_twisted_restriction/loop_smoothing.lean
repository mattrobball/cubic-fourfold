module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_global_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_node_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_matching
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_cell
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Ground" => Spec (CommRingCat.of ℂ)
open scoped TensorProduct
attribute [local instance] BigJFixedMarkedChart.alg
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

attribute [local instance] smallEtaleHasDerivedCategory
open CategoryTheory.Bicategory CategoryTheory.Pretriangulated
theorem bigJFixed_loop_smoothing {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (N : OneNodeFamily (pulledCurves γ q) (pulledCurves a₁ q₁) (pulledCurves a₂ q₂))
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (gl : N.IsGluingOf (m := m) (m₁ := m₁) (m₂ := m₂) H)
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    (A : GWSmoothingAmbient π₀)
    {Q : StackInGroupoids.{0}} {p : St[Q] ⟶ St[D]} {X : StackInGroupoids.{0}}
    {n : St[X] ⟶ St[A.nodes.X]} {p₀ : St[X] ⟶ St[D]}
    (hn : IsRepresentableWith (HoldsViaSome @Etale) n)
    (z : St[Q] ⟶ St[X]) (c : z ≫ p₀ ≅ p)
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    {y : h ≫ q ≅ A.family.left ≫ g}
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
    (hy : IsTwoCartesianWithCell (F := C) (X := B) (F' := A.total.X)
      (X' := A.base.X) q g h A.family.left y)
    (hg : IsRepresentableWith (HoldsViaSome @Smooth) g)
    (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B)
    (η : p ≅ p)
    (G : RelativeDmCotangentPresentation (p ≫ γ))
    (hD : IsAlgebraicStack D) (R : RelativeDmCotangentPresentation p)
    (W : StackCotangentTransitivityForComposite p γ hQ hD hB R G)
    (E : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left))
    {S₀ : Scheme.{0}} (f₀ : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S₀ (ULift.{0} (Fin 1))).X.left))
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    (hs : ∀ (R : CommRingCat.{0}) (t : St[schemeStack (Spec R)] ⟶ St[Q]),
      let T := Spec R
      let β := whiskerLeftIso t η.symm
      let d := t.vcomp p
      let ω := (CoGrothendieck.ι D.toSchPseudofunctor T).map
        ((β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨𝟙 T⟩⟩)
      let Z := (CoGrothendieck.map d).obj (CoGrothendieck.mk T ⟨⟨𝟙 T⟩⟩)
      let z := ((t.vcomp f₀).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
      ∃ r₁ r₂ : Γ(T, ⊤),
        (∀ s : L₀.carrier.val.obj (op (cm(a₁ ≫ m₁.b).obj Z)),
          L₀.carrier.val.map (cm(a₁ ≫ m₁.b).map ω).op s = gammaSmul' L₀ r₁ s) ∧
        (∀ s : M₀.carrier.val.obj (op (cm(a₂ ≫ m₂.b).obj Z)),
          M₀.carrier.val.map (cm(a₂ ≫ m₂.b).map ω).op s = gammaSmul' M₀ r₂ s) ∧
        r₁ * r₂ = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial S₀ χ)) :
    let l : St[A.nodes.X] ⟶ St[A.total.X] := A.inc.left
    let u := (N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)
    ∀ (_x : p₀ ≫ u ≅ (n ≫ l) ≫ h),
    let σ := derivedUnitAction (Z := Q) (dmMonomialEndo f₀ χ) W.pullback
    let HH := DerivedCategory.homologyFunctor (DifferentialStackModules Q) (-1)
    let a := bigJFixed_loop_map hQ hB hB (𝟙 _) ((λ_ (p ≫ γ)) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ _).symm) G G
    HH.map (W.first ≫ a) = HH.map (σ ≫ W.first) := by
  intro l u x σ HH a
  have rep : IsRepresentableWith (fun _ _ _ => True) n :=
    ⟨hn.1,hn.2.1,fun X x => by
      obtain ⟨R,_⟩ := hn.2.2 X x
      exact ⟨R,trivial⟩⟩
  have hX := isDeligneMumford_of_representable n rep A.nodesDM.1
  let π : St[A.total.X] ⟶ St[A.base.X] := A.family.left
  let P : RelativeDmCotangentPresentation (n ≫ l ≫ π) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hX A.baseDM.1.isAlgebraicStack E.base
  obtain ⟨o,ho⟩ := bigJFixed_node_cell N
  let d : p₀ ≫ γ ≅ (n ≫ l ≫ π) ≫ g :=
    whiskerLeftIso p₀ o.symm ≪≫ (α_ p₀ u q).symm ≪≫ whiskerRightIso x q ≪≫
    (α_ (n ≫ l) h q) ≪≫ whiskerLeftIso (n ≫ l) y ≪≫ (α_ (n ≫ l) π g).symm ≪≫
    whiskerRightIso (α_ n l π) g
  let i : p ≫ u ≅ ((z ≫ n) ≫ l) ≫ h := whiskerRightIso c.symm u ≪≫
    (α_ z p₀ u) ≪≫ whiskerLeftIso z x ≪≫ (α_ z (n ≫ l) h).symm ≪≫ whiskerRightIso (α_ z n l).symm h
  let b := whiskerRightIso c.symm γ ≪≫ (α_ z p₀ γ) ≪≫
    whiskerLeftIso z d ≪≫ (α_ z (n ≫ l ≫ π) g).symm ≪≫ whiskerRightIso (α_ z n (l ≫ π)).symm g
  have hb : ∀ V a, cellAt b.hom V a = cellAt o.inv V ((p.app V).toFunctor.obj a) ≫
      (q.app V).toFunctor.map (cellAt i.hom V a) ≫ cellAt y.hom V ((((z ≫ n) ≫ l).app V).toFunctor.obj a) := by
    intro V a
    have hnat := (o.inv.as.app V).toNatTrans.naturality ((c.inv.as.app V).toNatTrans.app a)
    simp [b,d,i,cellAt]
    erw [Category.id_comp]
    have hlast : ((α_ (n ≫ l) π g).symm ≪≫ whiskerRightIso (α_ n l π) g).hom.as.app V = 𝟙 _ := by
      simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
      simp
    erw [hlast]
    simp
    erw [Category.comp_id, reassoc_of% hnat]
    erw [Functor.map_comp, Category.assoc ((q.app V).toFunctor.map _)]
    rfl
  have hw : Triangle.mk W.first (relativeDmCotangentChangeBaseMap γ _ W.chartComparison hQ hD hB)
      W.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have hw := W.distinguished
    rw [W.middle_eq,W.boundary_eq] at hw
    exact hw
  obtain ⟨B₀,hf,hr⟩ := bigJFixed_loop_node_kernel A.nodesDM.1 hQ hX hD A.baseDM.1.isAlgebraicStack
    hB d hg z c G R hn E P W.chartComparison W.first W.transitivity hw
  exact bigJFixed_loop_global_test N H gl A hL hM hy hg hQ hB η G W.first f₀ χ hs
    o i b hb ho E (bigJFixed_smoothing_degree A E).2 B₀ hf hr
end HodgeAtoms.Stack

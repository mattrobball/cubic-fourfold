module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_vector
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Ground" => Spec (CommRingCat.of ℂ)

attribute [local instance] BigJFixedMarkedChart.alg
open scoped TensorProduct
local instance bigJFixed_oppositeModule (R : CommRingCat.{0}) (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
  Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
local instance bigJFixed_centralScalar (R : CommRingCat.{0}) (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩

/-- The two universal lifts into a normalized chart and the resulting
basis of the tensor product of their coefficient modules. -/
structure BigJFixedMarkedBasis {R : CommRingCat.{0}} {m n k : ℕ}
    {i : Fin m} {j : Fin n} {e : OneNodeMarks i j ≃ Fin k}
    {X : Family m (Spec R)} {Y : Family n (Spec R)} {Z : MarkedCurveFamily (Spec R) k}
    (G : OneNodeCurveGlued i j e (familyOf X) (familyOf Y) Z)
    {U P : StackOver Ground} {π : StackOver.Hom U P}
    {A : GWSmoothingAmbient π} {Q : StackInGroupoids.{0}} {r : StackInGroupoids.Hom Q A.nodes.X}
    {t : StackInGroupoids.Hom (schemeStack (Spec R)) Q}
    (W : BigJFixedMarkedChart A r t)
    (F : yoneda.obj W.D ≅ Z.space.left.obj)
    {hG : IsGroupoidValued (markedCurveStack.{0} m)}
    {hS : (markedCurveStack.{0} m).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS' : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack m,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation j hG' hS' M₀) where
  ρ : W.B →+* TrivSqZeroExt R (((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
    (L₀.carrier.val.obj (op ⟨Spec R,X⟩))))
  τ : W.B →+* TrivSqZeroExt R (((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
    (M₀.carrier.val.obj (op ⟨Spec R,Y⟩))))
  hρ : ∀ w, (ρ w).fst = W.σ w
  hτ : ∀ w, (τ w).fst = W.σ w
  left : (yoneda.map W.k ≫ F.hom).app _ (Spec.map (CommRingCat.ofHom ρ)) =
    G.left.left.hom.app _ ((bigJFixed_marked_vector i hG hS L₀ hL).choose R X).val
  right : (yoneda.map W.k ≫ F.hom).app _ (Spec.map (CommRingCat.ofHom τ)) =
    G.right.left.hom.app _ ((bigJFixed_marked_vector j hG' hS' M₀ hM).choose R Y).val
  E : R ≃ₗ[R] (((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
    (L₀.carrier.val.obj (op ⟨Spec R,X⟩))) ⊗[R] ((ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
    (M₀.carrier.val.obj (op ⟨Spec R,Y⟩))))
  basis : E 1 = (ρ W.x).snd ⊗ₜ[R] (τ W.y).snd + (ρ W.y).snd ⊗ₜ[R] (τ W.x).snd

/-- Simultaneous chart comparison and mixed basis for a glued family. -/
theorem bigJFixed_glued_basis {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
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
    {Q : StackInGroupoids.{0}} {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A.nodes.X]}
    {R : CommRingCat.{0}} {t : St[schemeStack (Spec R)] ⟶ St[Q]}
    (W : BigJFixedMarkedChart A r t)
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
      (X' := A.base.X) q g h A.family.left y) :
    let π : St[A.total.X] ⟶ St[A.base.X] := A.family.left
    let j := r ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)
    let u := (N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)
    ∀ (o : Cell(D,B;u.vcomp q,γ)) (i : p ≫ u ≅ j ≫ h) (b : p ≫ γ ≅ (j ≫ π) ≫ g),
    (∀ V a, cellAt b.hom V a = cellAt o.inv V ((p.app V).toFunctor.obj a) ≫
      (q.app V).toFunctor.map (cellAt i.hom V a) ≫ cellAt y.hom V ((j.app V).toFunctor.obj a)) →
    (∀ V t, let z := fib[N.s,V].obj t
            let w := fib[N.l,V].obj z
            cellAt o.hom V t = w.iso.inv ≫ fib[γ,V].map
              ((N.overL.inv.as.app V).toNatTrans.app z ≫ (N.sectionL.inv.as.app V).toNatTrans.app t)) →
    let z := fib[t ≫ p,⟨op (Spec R)⟩].obj ⟨⟨𝟙 _⟩⟩
    ∃ J : BigJFixedGluedChart m γ W y b,
      Nonempty (BigJFixedMarkedBasis (H.glue (CoGrothendieck.mk (Spec R) z)) W J.F hL hM) := by
  intro π j u o i b hb ho z
  obtain ⟨J,hσ⟩ := bigJFixed_glued_chart N H gl A W hy o i b hb ho
  have L := bigJFixed_marked_vector i₁ hG hS L₀ hL
  have M' := bigJFixed_marked_vector i₂ hG' hS' M₀ hM
  obtain ⟨ρ,τ,hρ,hτ,hl,hr,E,hE⟩ := bigJFixed_marked_basis
    (H.glue (CoGrothendieck.mk (Spec R) z)) W J.F J.hF hσ hL hM
    (L.choose R _) (M'.choose R _) (L.choose_spec.1 R _) (M'.choose_spec.1 R _)
  exact ⟨J,⟨⟨ρ,τ,hρ,hτ,hl,hr,E,hE⟩⟩⟩
end HodgeAtoms.Stack

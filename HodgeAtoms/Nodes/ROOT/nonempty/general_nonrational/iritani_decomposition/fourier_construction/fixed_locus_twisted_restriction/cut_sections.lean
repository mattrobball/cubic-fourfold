module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.surviving_section
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option autoImplicit false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- Every surviving mark has a section on its component representing the glued mark. -/
theorem bigJFixed_cut_sections
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (hn : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H) :
    (∀ j : {j // j ≠ i₁},
    ∃ (σ : StackInGroupoids.Hom D.X pull(a₁.left,T₁.q))
      (d : Cell(D.X,D.X; Pseudofunctor.StrongTrans.id D.X.toSchPseudofunctor,σ.vcomp π(a₁.left,T₁.q))),
    let c := d ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) σ N.overL ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) σ N.l π(γ.left,T.q)).symm
    (∀ (T : Scheme.{0}) (z : D.X.toSchPseudofunctor.obj ⟨op T⟩),
      μ₁.toCurveStackModel.point a₁.left T (fib[σ,⟨op T⟩].obj z) ≫
        μ₁.toCurveStackModel.familyMap (fib[a₁.left,⟨op T⟩].map ((d.inv.as.app ⟨op T⟩).toNatTrans.app z)) =
      (μ₁.toCurveStackModel.family (fib[a₁.left,⟨op T⟩].obj z)).marking j.val) ∧
    ∀ (T : Scheme.{0}) (z : D.X.toSchPseudofunctor.obj ⟨op T⟩),
      μ.toCurveStackModel.point γ.left T (fib[σ.vcomp N.l,⟨op T⟩].obj z) ≫
        μ.toCurveStackModel.familyMap (fib[γ.left,⟨op T⟩].map ((c.inv.as.app ⟨op T⟩).toNatTrans.app z)) =
      (μ.toCurveStackModel.family (fib[γ.left,⟨op T⟩].obj z)).marking (e (.inl j))) ∧
    (∀ j : {j // j ≠ i₂},
    ∃ (σ : StackInGroupoids.Hom D.X pull(a₂.left,T₂.q))
      (d : Cell(D.X,D.X; Pseudofunctor.StrongTrans.id D.X.toSchPseudofunctor,σ.vcomp π(a₂.left,T₂.q))),
    let c := d ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) σ N.overR ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) σ N.r π(γ.left,T.q)).symm
    (∀ (T : Scheme.{0}) (z : D.X.toSchPseudofunctor.obj ⟨op T⟩),
      μ₂.toCurveStackModel.point a₂.left T (fib[σ,⟨op T⟩].obj z) ≫
        μ₂.toCurveStackModel.familyMap (fib[a₂.left,⟨op T⟩].map ((d.inv.as.app ⟨op T⟩).toNatTrans.app z)) =
      (μ₂.toCurveStackModel.family (fib[a₂.left,⟨op T⟩].obj z)).marking j.val) ∧
    ∀ (T : Scheme.{0}) (z : D.X.toSchPseudofunctor.obj ⟨op T⟩),
      μ.toCurveStackModel.point γ.left T (fib[σ.vcomp N.r,⟨op T⟩].obj z) ≫
        μ.toCurveStackModel.familyMap (fib[γ.left,⟨op T⟩].map ((c.inv.as.app ⟨op T⟩).toNatTrans.app z)) =
      (μ.toCurveStackModel.family (fib[γ.left,⟨op T⟩].obj z)).marking (e (.inr j))) := by
  have sl (j : {j // j ≠ i₁}) := bigJFixed_surviving_section μ.toCurveStackModel
    μ₁.toCurveStackModel γ.left a₁.left N.l N.overL j.val (e (.inl j)) (by
      intro S u v hu
      exact (hn.left_point S u).trans ((congrArg (fun a => a ≫ (H.glue ⟨S,v⟩).left.left) hu).trans
        ((H.glue ⟨S,v⟩).left_mark j)))
  have sr (j : {j // j ≠ i₂}) := bigJFixed_surviving_section μ.toCurveStackModel
    μ₂.toCurveStackModel γ.left a₂.left N.r N.overR j.val (e (.inr j)) (by
      intro S u v hu
      exact (hn.right_point S u).trans ((congrArg (fun a => a ≫ (H.glue ⟨S,v⟩).right.left) hu).trans
        ((H.glue ⟨S,v⟩).right_mark j)))
  exact ⟨sl,sr⟩
end HodgeAtoms.Stack

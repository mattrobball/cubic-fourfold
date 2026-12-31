module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_chart
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)

/-- A Cartesian representation over the test itself identifies its scheme with the marked family. -/
theorem bigJFixed_test_iso {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T X : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    {p : X ⟶ T}
    {f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj}
    (V : NodeChartRepresentation m a d (𝟙 T) p f)
    (hf : f ≫ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom =
      yoneda.map p) : IsIso f := by
  let g := (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ f ?_
  rintro ⟨S⟩
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  constructor
  · intro k l h
    change S ⟶ X at k l
    have he : yoneda.map k ≫ f = yoneda.map l ≫ f := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact h
    have hb : k ≫ p = l ≫ p := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp, ← hf, ← Category.assoc, ← Category.assoc, he]
    exact (bigJFixed_test_chart m a d (𝟙 T) V (l ≫ p) (yoneda.map l ≫ f)
      (by rw [Category.assoc, hf, Category.comp_id, yoneda.map_comp])).unique ⟨hb,he⟩ ⟨rfl,rfl⟩
  · intro z
    obtain ⟨b,hb⟩ := yoneda.map_surjective (yonedaEquiv.symm z ≫ g)
    obtain ⟨k,⟨-,hk⟩,-⟩ := bigJFixed_test_chart m a d (𝟙 T) V b (yonedaEquiv.symm z)
      (by rw [Category.comp_id]; exact hb.symm)
    refine ⟨k, ?_⟩
    have H := congrArg (fun l => yonedaEquiv l) hk
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply] at H
    exact H
end HodgeAtoms.Stack

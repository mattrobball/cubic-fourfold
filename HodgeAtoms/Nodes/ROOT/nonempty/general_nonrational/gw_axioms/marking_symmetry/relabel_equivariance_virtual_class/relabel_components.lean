module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_restriction.api

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A square on the slice extends to the given absolute map with specified components. -/
theorem relabelCellWithComponents {S : Scheme.{0}}
    {M B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : M ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M)}
    {j : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} M i)
    {p₀ : M ⟶ B} {p : sliceExtension M ⟶ sliceExtension B}
    (ip : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ j)
    {r₀ : M ⟶ M} {b₀ : B ⟶ B}
    {r : sliceExtension M ⟶ sliceExtension M} {b : sliceExtension B ⟶ sliceExtension B}
    (u : i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft r ≅ r₀ ≫ i)
    (v : j ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft b ≅ b₀ ≫ j)
    (e : r₀ ≫ p₀ ≅ p₀ ≫ b₀) :
    ∃ E : r ≫ p ≅ p ≫ b, ∀ (T : Scheme.{0}) (g : T ⟶ S),
      let t := (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
      ∀ x : M.obj t,
        (E.hom.as.app ⟨op T⟩).toNatTrans.app ((i.app t).toFunctor.obj x) =
          (p.app ⟨op T⟩).toFunctor.map ((u.hom.as.app t).toNatTrans.app x) ≫
          (ip.hom.as.app t).toNatTrans.app ((r₀.app t).toFunctor.obj x) ≫
          (j.app t).toFunctor.map ((e.hom.as.app t).toNatTrans.app x) ≫
          (v.inv.as.app t).toNatTrans.app ((p₀.app t).toFunctor.obj x) ≫
          (b.app ⟨op T⟩).toFunctor.map ((ip.inv.as.app t).toNatTrans.app x) := by
  let A := (Over.forget S).op.toPseudofunctor
  let P := A.whiskerLeft p
  let R := A.whiskerLeft r
  let Q := A.whiskerLeft b
  let η : i ≫ A.whiskerLeft (r ≫ p) ≅ i ≫ A.whiskerLeft (p ≫ b) :=
    whiskerLeftIso i (A.whiskerLeftComp r p) ≪≫
      (α_ i R P).symm ≪≫ whiskerRightIso u P ≪≫ (α_ r₀ i P) ≪≫
      whiskerLeftIso r₀ ip ≪≫ (α_ r₀ p₀ j).symm ≪≫ whiskerRightIso e j ≪≫
      (α_ p₀ b₀ j) ≪≫ whiskerLeftIso p₀ v.symm ≪≫ (α_ p₀ j Q).symm ≪≫
      whiskerRightIso ip.symm Q ≪≫ (α_ i P Q) ≪≫
      whiskerLeftIso i (A.whiskerLeftComp p b).symm
  refine ⟨strongTransIsoOfSliceRestriction hi η, ?_⟩
  intro T g t x
  refine (strongTransIsoOfSliceRestriction_hom_app hi η T g x).trans ?_
  let z := (i.app t).toFunctor.obj x
  have h₁ := congrArg (fun φ => φ.toNatTrans.app z) (A.whiskerLeftComp_hom_as_app r p t)
  have h₂ := congrArg (fun φ => φ.toNatTrans.app z) (A.whiskerLeftComp_inv_as_app p b t)
  change ((A.whiskerLeftComp r p).hom.as.app t).toNatTrans.app z ≫ 𝟙 _ ≫
      (p.app ⟨op T⟩).toFunctor.map ((u.hom.as.app t).toNatTrans.app x) ≫ 𝟙 _ ≫
      (ip.hom.as.app t).toNatTrans.app ((r₀.app t).toFunctor.obj x) ≫ 𝟙 _ ≫
      (j.app t).toFunctor.map ((e.hom.as.app t).toNatTrans.app x) ≫ 𝟙 _ ≫
      (v.inv.as.app t).toNatTrans.app ((p₀.app t).toFunctor.obj x) ≫ 𝟙 _ ≫
      (b.app ⟨op T⟩).toFunctor.map ((ip.inv.as.app t).toNatTrans.app x) ≫ 𝟙 _ ≫
      ((A.whiskerLeftComp p b).inv.as.app t).toNatTrans.app z = _
  rw [h₁, h₂]
  simp only [Cat.Hom₂.id_app]
  have clean {a₁ a₂ a₃ a₄ a₅ a₆ : (sliceExtension B).obj ⟨op T⟩}
      (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (f₃ : a₃ ⟶ a₄) (f₄ : a₄ ⟶ a₅) (f₅ : a₅ ⟶ a₆) :
      𝟙 a₁ ≫ 𝟙 a₁ ≫ f₁ ≫ 𝟙 a₂ ≫ f₂ ≫ 𝟙 a₃ ≫ f₃ ≫ 𝟙 a₄ ≫ f₄ ≫ 𝟙 a₅ ≫ f₅ ≫ 𝟙 a₆ ≫ 𝟙 a₆ =
      f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ := by simp only [Category.id_comp, Category.comp_id]
  exact clean
    ((p.app ⟨op T⟩).toFunctor.map ((u.hom.as.app t).toNatTrans.app x))
    ((ip.hom.as.app t).toNatTrans.app ((r₀.app t).toFunctor.obj x))
    ((j.app t).toFunctor.map ((e.hom.as.app t).toNatTrans.app x))
    ((v.inv.as.app t).toNatTrans.app ((p₀.app t).toFunctor.obj x))
    ((b.app ⟨op T⟩).toFunctor.map ((ip.inv.as.app t).toNatTrans.app x))

end HodgeAtoms.Stack

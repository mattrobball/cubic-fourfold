module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleSections
import Mathlib.Algebra.Category.Grp.Basic

public noncomputable section
open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace HodgeAtoms

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type} (X : SheafOfModules.{1} R)
    [HasCoproduct fun _ : I => X] (U : C)
    (hU : Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject J U)

include hU in
/-- On quasi-compact objects, sections of a coproduct of copies of a module sheaf are finitely supported families, with each inclusion giving the corresponding single. -/
theorem frameCoproductSections :
    ∃ e : (∐ fun _ : I => X).val.obj (op U) ≃+ (I →₀ X.val.obj (op U)),
      ∀ i x, e ((Sigma.ι (fun _ : I => X) i).val.app (op U) x) = Finsupp.single i x := by
  classical
  let ev := SheafOfModules.toSheaf.{1} R ⋙ (sheafSections J AddCommGrpCat.{1}).obj (op U)
  have : PreservesColimitsOfShape (Discrete I) ev :=
    Stacks.Sites.sheafOfModules_sections_preserves_coproducts J R U hU I
  have hc := isColimitCofanMkObjOfIsColimit ev (fun _ : I => X) _
    (coproductIsCoproduct fun _ : I => X)
  let A := ev.obj X
  let c := Cofan.mk (AddCommGrpCat.of (I →₀ A))
    fun i : I => AddCommGrpCat.ofHom (Finsupp.singleAddHom (M := A) i)
  let h : IsColimit c := by
    refine Cofan.IsColimit.mk _
      (fun t => AddCommGrpCat.ofHom (Finsupp.liftAddHom fun i => (t.inj i).hom)) ?_ ?_
    · intro t i
      ext x
      exact Finsupp.liftAddHom_apply_single (fun i => (t.inj i).hom) i x
    · intro t m hm
      refine AddCommGrpCat.hom_ext (Finsupp.addHom_ext fun i y => ?_)
      exact (ConcreteCategory.congr_hom (hm i) y).trans
        (Finsupp.liftAddHom_apply_single (fun i => (t.inj i).hom) i y).symm
  let e := hc.coconePointUniqueUpToIso h
  refine ⟨AddEquiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom), ?_⟩
  intro i x
  exact ConcreteCategory.congr_hom (hc.comp_coconePointUniqueUpToIso_hom h ⟨i⟩) x

include hU in
set_option backward.isDefEq.respectTransparency false in
/-- A basis-indexed sum of copies of a sheaf has sections over a quasi-compact object identified with the tensor product of the vector space and the section module, with the prescribed values on basis vectors. -/
theorem frameTensorSections {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] (b : Module.Basis I K V) (a : X.val.obj (op U) ≃+ A) :
    ∃ e : (∐ fun _ : I => X).val.obj (op U) ≃+ (V ⊗[K] A),
      ∀ i x, e ((Sigma.ι (fun _ : I => X) i).val.app (op U) x) = b i ⊗ₜ[K] a x := by
  classical
  obtain ⟨f,hf⟩ := frameCoproductSections (I := I) X U hU
  refine ⟨(f.trans (Finsupp.mapRange.addEquiv a)).trans
    (TensorProduct.equivFinsuppOfBasisLeft b).symm.toAddEquiv, ?_⟩
  intro i x
  change (TensorProduct.equivFinsuppOfBasisLeft b).symm
    (Finsupp.mapRange.addEquiv a (f _)) = _
  rw [hf]
  change (TensorProduct.equivFinsuppOfBasisLeft b).symm
    ((Finsupp.single i x).mapRange a (map_zero a)) = _
  rw [Finsupp.mapRange_single, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  simp

end HodgeAtoms

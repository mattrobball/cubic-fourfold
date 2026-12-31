module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_base_slices
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

/-- Cancelling inverse presentations yields both the projection comparison
for the weights and the comparison through a shorter product for each arm. -/
theorem bigJFixed_suffix_cells {Y X : StackOver S} (f : Hom X Y) (ρ : Hom Y X)
    (h : ∀ {Q A D : StackOver S} (t : Hom Q Y) (v : Hom Y A) (p : Hom Q A) (g : Hom A D),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (t.left.vcomp v.left) p.left) →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((t.left.vcomp ρ.left).vcomp (f.left.vcomp (v.left.vcomp g.left))) (p.left.vcomp g.left))) :
    (∀ {A D : StackOver S} (v : Hom Y A) (g : Hom A D),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.left.vcomp (f.left.vcomp (v.left.vcomp g.left))) (v.left.vcomp g.left))) ∧
    (∀ {A : StackOver S} (v : Hom Y A),
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.left.vcomp (f.left.vcomp v.left)) v.left)) ∧
    ∀ {Q R A : StackOver S} (e : Hom R Q) (r : Hom Q R)
      (_ : ∀ {B : StackOver S} (w : Hom Q B),
        Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
          (r.left.vcomp (e.left.vcomp w.left)) w.left))
      (t : Hom Q Y) (v : Hom Y A) (w : Hom Q A), w = cmp t v →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (r.left.vcomp (e.left.vcomp w.left)) (t.left.vcomp (ρ.left.vcomp (f.left.vcomp v.left)))) := by
  have cancel {A D : StackOver S} (v : Hom Y A) (g : Hom A D) :
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.left.vcomp (f.left.vcomp (v.left.vcomp g.left))) (v.left.vcomp g.left)) := by
    obtain ⟨i⟩ := h (𝟙 Y.toOver) v v g ⟨Bicategory.leftUnitor (B := SchPseudofunctor.{0}) v.left⟩
    exact ⟨Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) ρ.left).symm
      (f.left.vcomp (v.left.vcomp g.left)) ≪≫ i⟩
  have simple {A : StackOver S} (v : Hom Y A) :
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (ρ.left.vcomp (f.left.vcomp v.left)) v.left) := by
    obtain ⟨i⟩ := cancel v (𝟙 A.toOver)
    let j := Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v.left
    exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ρ.left
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f.left j.symm) ≪≫ i ≪≫ j⟩
  refine ⟨fun v g => cancel v g,fun v => simple v,?_⟩
  intro Q R A e r c t v w hw
  subst w
  obtain ⟨i⟩ := c (cmp t v)
  obtain ⟨j⟩ := simple v
  exact ⟨i ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t.left j.symm⟩
end HodgeAtoms

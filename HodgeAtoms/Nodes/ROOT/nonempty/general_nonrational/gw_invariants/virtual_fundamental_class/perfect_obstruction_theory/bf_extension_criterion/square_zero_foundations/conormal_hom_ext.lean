module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import Mathlib.RingTheory.Ideal.Cotangent

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Let `μ : P ⟶ B` be locally surjective with sections `l` and `r`, and suppose
`r`-derivations of `P` into a `B`-module `N` are determined by their values on the image
of `l`. Then maps from the conormal sheaf of `μ` to `N` are determined by their values on
the classes of `r b - l b`. -/
@[blueprint "conormal_sheaf_hom_ext_of_derivation_unique"]
theorem conormalSheaf_hom_ext_of_derivation_unique.{w}
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {B P : Sheaf J CommRingCat.{w}} (μ : P ⟶ B) [Presheaf.IsLocallySurjective J μ.hom]
    (l r : B ⟶ P) (hl : l ≫ μ = 𝟙 B) (hr : r ≫ μ = 𝟙 B)
    {N : SheafOfModules.{w} (ringCatSheaf B)}
    (hdet : ∀ D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).obj N).val) r.hom,
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (l.hom.app X b) = D₂.d (l.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : P.obj.obj X), D₁.d x = D₂.d x)
    {f g : Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ ⟶ N}
    (h : ∀ (X : Cᵒᵖ) (b : B.obj.obj X)
        (hb : r.hom.app X b - l.hom.app X b ∈ Stacks.Sites.Conormal.kernelIdeal μ.hom X),
      f.val.app X (Stacks.Sites.Conormal.conormalClass.{w, w, w, w} J P P B (𝟙 P) μ X ⟨_, hb⟩) =
        g.val.app X
          (Stacks.Sites.Conormal.conormalClass.{w, w, w, w} J P P B (𝟙 P) μ X ⟨_, hb⟩)) :
    f = g := by
  have hμl : ∀ (X : Cᵒᵖ) (b : B.obj.obj X), μ.hom.app X (l.hom.app X b) = b := by
    intro X b
    have h := congrArg (fun f : B ⟶ B => f.hom.app X b) hl
    simpa using h
  have hμr : ∀ (X : Cᵒᵖ) (b : B.obj.obj X), μ.hom.app X (r.hom.app X b) = b := by
    intro X b
    have h := congrArg (fun f : B ⟶ B => f.hom.app X b) hr
    simpa using h
  have hmem : ∀ (X : Cᵒᵖ) (x : P.obj.obj X),
      x - r.hom.app X (μ.hom.app X x) ∈ Stacks.Sites.Conormal.kernelIdeal μ.hom X := by
    intro X x
    rw [RingHom.mem_ker, map_sub, hμr, sub_self]
  have hker : ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
      r.hom.app X b - l.hom.app X b ∈ Stacks.Sites.Conormal.kernelIdeal μ.hom X := by
    intro X b
    rw [RingHom.mem_ker, map_sub, hμr, hμl, sub_self]
  let cl : ∀ X : Cᵒᵖ, Stacks.Sites.Conormal.kernelIdeal μ.hom X →
      (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val.obj X :=
    fun X x => Stacks.Sites.Conormal.conormalClass.{w, w, w, w} J P P B (𝟙 P) μ X x
  have cl_add : ∀ (X : Cᵒᵖ) (x y : Stacks.Sites.Conormal.kernelIdeal μ.hom X),
      cl X (x + y) = cl X x + cl X y :=
    fun X x y => (congrArg _ (map_add _ x y)).trans
      (Stacks.Sites.Conormal.toAssociatedModule_add _ _ _ _ _ _ _ _)
  have cl_zero : ∀ X : Cᵒᵖ, cl X 0 = 0 := by
    intro X
    have h := cl_add X 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have cl_neg : ∀ (X : Cᵒᵖ) (x : Stacks.Sites.Conormal.kernelIdeal μ.hom X),
      cl X (-x) = -cl X x := by
    intro X x
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← cl_add, neg_add_cancel, cl_zero]
  have cl_smul : ∀ (X : Cᵒᵖ) (a : P.obj.obj X) (y : Stacks.Sites.Conormal.kernelIdeal μ.hom X),
      cl X ⟨a * y.1, Ideal.mul_mem_left _ a y.2⟩ =
        (show B.obj.obj X from μ.hom.app X a) • cl X y := by
    intro X a y
    have hsmul : (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent
          ⟨a * y.1, Ideal.mul_mem_left _ a y.2⟩ =
        (Ideal.Quotient.mk (Stacks.Sites.Conormal.kernelIdeal μ.hom X) a) •
          (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent y := by
      have h1 : (Ideal.Quotient.mk (Stacks.Sites.Conormal.kernelIdeal μ.hom X) a) •
          (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent y =
            a • (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent y :=
        Module.IsTorsionBySet.mk_smul (Ideal.isTorsionBySet_cotangent _) a _
      rw [h1, ← map_smul]
      congr 1
    exact (congrArg (Stacks.Sites.Conormal.toAssociatedModule J P B μ
        (Stacks.Sites.Conormal.conormalPresheaf μ.hom) X) hsmul).trans
      (Stacks.Sites.Conormal.toAssociatedModule_smul J P B μ
        (Stacks.Sites.Conormal.conormalPresheaf μ.hom) X _ _)
  -- `e x` is the class of `x - r (μ x)`, the universal `r`-derivation into the conormal sheaf.
  let e : ∀ X : Cᵒᵖ, P.obj.obj X →
      (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val.obj X :=
    fun X x => cl X ⟨x - r.hom.app X (μ.hom.app X x), hmem X x⟩
  have e_add : ∀ (X : Cᵒᵖ) (x y : P.obj.obj X), e X (x + y) = e X x + e X y := by
    intro X x y
    refine (congrArg (cl X) (Subtype.ext ?_)).trans (cl_add X _ _)
    show x + y - r.hom.app X (μ.hom.app X (x + y)) =
      (x - r.hom.app X (μ.hom.app X x)) + (y - r.hom.app X (μ.hom.app X y))
    rw [map_add, map_add]
    ring
  have e_mul : ∀ (X : Cᵒᵖ) (x y : P.obj.obj X), e X (x * y) =
      (show B.obj.obj X from μ.hom.app X x) • e X y +
        (show B.obj.obj X from μ.hom.app X y) • e X x := by
    intro X x y
    have key : (⟨x * y - r.hom.app X (μ.hom.app X (x * y)), hmem X _⟩ :
          Stacks.Sites.Conormal.kernelIdeal μ.hom X) =
        ⟨x * (y - r.hom.app X (μ.hom.app X y)), Ideal.mul_mem_left _ _ (hmem X y)⟩ +
          ⟨r.hom.app X (μ.hom.app X y) * (x - r.hom.app X (μ.hom.app X x)),
            Ideal.mul_mem_left _ _ (hmem X x)⟩ := by
      apply Subtype.ext
      show x * y - r.hom.app X (μ.hom.app X (x * y)) =
        x * (y - r.hom.app X (μ.hom.app X y)) +
          r.hom.app X (μ.hom.app X y) * (x - r.hom.app X (μ.hom.app X x))
      rw [map_mul, map_mul]
      ring
    have h1 := cl_smul X x ⟨_, hmem X y⟩
    have h2 := cl_smul X (r.hom.app X (μ.hom.app X y)) ⟨_, hmem X x⟩
    rw [hμr] at h2
    exact (congrArg (cl X) key).trans ((cl_add X _ _).trans (congrArg₂ (· + ·) h1 h2))
  have e_map : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : P.obj.obj X),
      e Y (P.obj.map f x) =
        (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val.map f (e X x) := by
    intro X Y f x
    have hmap : (Stacks.Sites.Conormal.conormalPresheaf μ.hom).map f
        ((Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent ⟨_, hmem X x⟩) =
        (Stacks.Sites.Conormal.kernelIdeal μ.hom Y).toCotangent
          ⟨P.obj.map f (x - r.hom.app X (μ.hom.app X x)), by
            have h0 : μ.hom.app X (x - r.hom.app X (μ.hom.app X x)) = 0 := hmem X x
            rw [RingHom.mem_ker, μ.hom.naturality_apply, h0, map_zero]⟩ := rfl
    have heq : (⟨P.obj.map f x - r.hom.app Y (μ.hom.app Y (P.obj.map f x)), hmem Y _⟩ :
          Stacks.Sites.Conormal.kernelIdeal μ.hom Y) =
        ⟨P.obj.map f (x - r.hom.app X (μ.hom.app X x)), by
          have h0 : μ.hom.app X (x - r.hom.app X (μ.hom.app X x)) = 0 := hmem X x
          rw [RingHom.mem_ker, μ.hom.naturality_apply, h0, map_zero]⟩ := by
      apply Subtype.ext
      show P.obj.map f x - r.hom.app Y (μ.hom.app Y (P.obj.map f x)) =
        P.obj.map f (x - r.hom.app X (μ.hom.app X x))
      rw [map_sub, μ.hom.naturality_apply, r.hom.naturality_apply]
    exact (congrArg (cl Y) heq).trans
      (((congrArg (Stacks.Sites.Conormal.toAssociatedModule J P B μ
          (Stacks.Sites.Conormal.conormalPresheaf μ.hom) Y) hmap).symm).trans
        (Stacks.Sites.Conormal.toAssociatedModule_map _ _ _ _ _ _ _))
  have e_r : ∀ (X : Cᵒᵖ) (b : B.obj.obj X), e X (r.hom.app X b) = 0 := by
    intro X b
    refine (congrArg (cl X) (Subtype.ext ?_)).trans (cl_zero X)
    show r.hom.app X b - r.hom.app X (μ.hom.app X (r.hom.app X b)) = 0
    rw [hμr, sub_self]
  have e_ker : ∀ (X : Cᵒᵖ) (y : Stacks.Sites.Conormal.kernelIdeal μ.hom X), e X y.1 = cl X y := by
    intro X y
    refine congrArg (cl X) (Subtype.ext ?_)
    have h0 : μ.hom.app X y.1 = 0 := y.2
    show y.1 - r.hom.app X (μ.hom.app X y.1) = y.1
    rw [h0, map_zero, sub_zero]
  have e_l : ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
      e X (l.hom.app X b) = -cl X ⟨_, hker X b⟩ := by
    intro X b
    rw [← cl_neg]
    refine congrArg (cl X) (Subtype.ext ?_)
    show l.hom.app X b - r.hom.app X (μ.hom.app X (l.hom.app X b)) =
      -(r.hom.app X b - l.hom.app X b)
    rw [hμl, neg_sub]
  let D' : PresheafOfModulesOfCommRing.Derivation' (M := ((SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).obj
        (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ)).val) r.hom :=
    { d := fun {X} => AddMonoidHom.mk' (e X) (e_add X)
      d_mul := fun {X} a b => e_mul X a b
      d_map := fun {X Y} f x => e_map f x
      d_app := fun {X} a => e_r X a }
  have huniv := hdet
    (D'.postcomp ((SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).map f).val)
    (D'.postcomp ((SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).map g).val)
    (fun X b => by
      show f.val.app X (e X (l.hom.app X b)) = g.val.app X (e X (l.hom.app X b))
      rw [e_l, map_neg, map_neg]
      exact congrArg Neg.neg (h X b (hker X b)))
  refine Stacks.Sites.Conormal.sheafify_hom_ext J P B μ
    (Stacks.Sites.Conormal.conormalPresheaf μ.hom) N (fun X x => ?_)
  obtain ⟨y, rfl⟩ := (Stacks.Sites.Conormal.kernelIdeal μ.hom X).toCotangent_surjective x
  show f.val.app X (cl X y) = g.val.app X (cl X y)
  rw [← e_ker]
  exact huniv X y.1

end HodgeAtoms.Stack

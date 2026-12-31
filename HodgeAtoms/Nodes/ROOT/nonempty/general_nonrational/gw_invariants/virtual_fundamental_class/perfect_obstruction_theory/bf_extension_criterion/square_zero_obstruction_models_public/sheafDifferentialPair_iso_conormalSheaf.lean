module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import Mathlib.RingTheory.Ideal.Cotangent

public section

open CategoryTheory Opposite PresheafOfModulesOfCommRing
open Stacks.Sites.Conormal TauCeti.SheafOfModules

namespace HodgeAtoms

universe w

variable {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B P : Sheaf J CommRingCat.{w}}

/-- Let `μ : P ⟶ B` be locally surjective with sections `l` and `r` which agree on `A`.
If `r`-derivations of `P` are determined by their values on the image of `l`, and one of them
sends `l b` to `d b`, then the differentials of `B` over `A` are the conormal sheaf of `μ`. -/
@[blueprint "sheafDifferentialPair_iso_conormalSheaf"]
theorem sheafDifferentialPair_iso_conormalSheaf
    (φ : A ⟶ B) (μ : P ⟶ B) [Presheaf.IsLocallySurjective J μ.hom]
    (l r : B ⟶ P) (hl : l ≫ μ = 𝟙 B) (hr : r ≫ μ = 𝟙 B) (hφ : φ ≫ l = φ ≫ r)
    (hext : ∃ D : Derivation' (M := ((SheafOfModules.restrictScalars
          ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).obj
            (sheafDifferentialPair φ).1).val) r.hom,
        ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
          D.d (l.hom.app X b) = (sheafDifferentialPair φ).2.d b)
    (hdet : ∀ D₁ D₂ : Derivation' (M := ((SheafOfModules.restrictScalars
          ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).obj
            (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ)).val) r.hom,
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (l.hom.app X b) = D₂.d (l.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : P.obj.obj X), D₁.d x = D₂.d x) :
    ∃ θ : (sheafDifferentialPair φ).1 ≅ Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ,
      ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
        ∃ hb : r.hom.app X b - l.hom.app X b ∈ kernelIdeal μ.hom X,
          θ.hom.val.app X ((sheafDifferentialPair φ).2.d b) =
            conormalClass.{w, w, w, w} J P P B (𝟙 P) μ X ⟨_, hb⟩ := by
  have hμl : ∀ (X : Cᵒᵖ) (b : B.obj.obj X), μ.hom.app X (l.hom.app X b) = b := by
    intro X b
    have h := congrArg (fun f : B ⟶ B => f.hom.app X b) hl
    simpa using h
  have hμr : ∀ (X : Cᵒᵖ) (b : B.obj.obj X), μ.hom.app X (r.hom.app X b) = b := by
    intro X b
    have h := congrArg (fun f : B ⟶ B => f.hom.app X b) hr
    simpa using h
  have hmem : ∀ (X : Cᵒᵖ) (x : P.obj.obj X),
      x - r.hom.app X (μ.hom.app X x) ∈ kernelIdeal μ.hom X := by
    intro X x
    rw [RingHom.mem_ker, map_sub, hμr, sub_self]
  have hker : ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
      r.hom.app X b - l.hom.app X b ∈ kernelIdeal μ.hom X := by
    intro X b
    rw [RingHom.mem_ker, map_sub, hμr, hμl, sub_self]
  let cl : ∀ X : Cᵒᵖ, kernelIdeal μ.hom X → (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val.obj X :=
    fun X x => conormalClass.{w, w, w, w} J P P B (𝟙 P) μ X x
  have cl_add : ∀ (X : Cᵒᵖ) (x y : kernelIdeal μ.hom X), cl X (x + y) = cl X x + cl X y :=
    fun X x y => (congrArg _ (map_add _ x y)).trans (toAssociatedModule_add _ _ _ _ _ _ _ _)
  have cl_zero : ∀ X : Cᵒᵖ, cl X 0 = 0 := by
    intro X
    have h := cl_add X 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  have cl_neg : ∀ (X : Cᵒᵖ) (x : kernelIdeal μ.hom X), cl X (-x) = -cl X x := by
    intro X x
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← cl_add, neg_add_cancel, cl_zero]
  have cl_smul : ∀ (X : Cᵒᵖ) (a : P.obj.obj X) (y : kernelIdeal μ.hom X),
      cl X ⟨a * y.1, Ideal.mul_mem_left _ a y.2⟩ =
        (show B.obj.obj X from μ.hom.app X a) • cl X y := by
    intro X a y
    have hsmul : (kernelIdeal μ.hom X).toCotangent ⟨a * y.1, Ideal.mul_mem_left _ a y.2⟩ =
        (Ideal.Quotient.mk (kernelIdeal μ.hom X) a) • (kernelIdeal μ.hom X).toCotangent y := by
      have h1 : (Ideal.Quotient.mk (kernelIdeal μ.hom X) a) •
          (kernelIdeal μ.hom X).toCotangent y = a • (kernelIdeal μ.hom X).toCotangent y :=
        Module.IsTorsionBySet.mk_smul (Ideal.isTorsionBySet_cotangent _) a _
      rw [h1, ← map_smul]
      congr 1
    exact (congrArg (toAssociatedModule J P B μ (conormalPresheaf μ.hom) X) hsmul).trans
      (toAssociatedModule_smul J P B μ (conormalPresheaf μ.hom) X _ _)
  -- `e x` is the class of `x - r (μ x)`, the universal `r`-derivation into the conormal sheaf.
  let e : ∀ X : Cᵒᵖ, P.obj.obj X → (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val.obj X :=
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
    have key : (⟨x * y - r.hom.app X (μ.hom.app X (x * y)), hmem X _⟩ : kernelIdeal μ.hom X) =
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
      e Y (P.obj.map f x) = (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val.map f (e X x) := by
    intro X Y f x
    have hmap : (conormalPresheaf μ.hom).map f
        ((kernelIdeal μ.hom X).toCotangent ⟨_, hmem X x⟩) =
        (kernelIdeal μ.hom Y).toCotangent
          ⟨P.obj.map f (x - r.hom.app X (μ.hom.app X x)), by
            have h0 : μ.hom.app X (x - r.hom.app X (μ.hom.app X x)) = 0 := hmem X x
            rw [RingHom.mem_ker, μ.hom.naturality_apply, h0, map_zero]⟩ := rfl
    have heq : (⟨P.obj.map f x - r.hom.app Y (μ.hom.app Y (P.obj.map f x)), hmem Y _⟩ :
          kernelIdeal μ.hom Y) =
        ⟨P.obj.map f (x - r.hom.app X (μ.hom.app X x)), by
          have h0 : μ.hom.app X (x - r.hom.app X (μ.hom.app X x)) = 0 := hmem X x
          rw [RingHom.mem_ker, μ.hom.naturality_apply, h0, map_zero]⟩ := by
      apply Subtype.ext
      show P.obj.map f x - r.hom.app Y (μ.hom.app Y (P.obj.map f x)) =
        P.obj.map f (x - r.hom.app X (μ.hom.app X x))
      rw [map_sub, μ.hom.naturality_apply, r.hom.naturality_apply]
    exact (congrArg (cl Y) heq).trans
      (((congrArg (toAssociatedModule J P B μ (conormalPresheaf μ.hom) Y) hmap).symm).trans
        (toAssociatedModule_map _ _ _ _ _ _ _))
  have e_r : ∀ (X : Cᵒᵖ) (b : B.obj.obj X), e X (r.hom.app X b) = 0 := by
    intro X b
    refine (congrArg (cl X) (Subtype.ext ?_)).trans (cl_zero X)
    show r.hom.app X b - r.hom.app X (μ.hom.app X (r.hom.app X b)) = 0
    rw [hμr, sub_self]
  have e_ker : ∀ (X : Cᵒᵖ) (y : kernelIdeal μ.hom X), e X y.1 = cl X y := by
    intro X y
    refine congrArg (cl X) (Subtype.ext ?_)
    have h0 : μ.hom.app X y.1 = 0 := y.2
    show y.1 - r.hom.app X (μ.hom.app X y.1) = y.1
    rw [h0, map_zero, sub_zero]
  have e_l : ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
      -e X (l.hom.app X b) = cl X ⟨_, hker X b⟩ := by
    intro X b
    rw [← cl_neg]
    refine (congrArg (fun z => cl X (-z)) (Subtype.ext ?_ :
      (⟨l.hom.app X b - r.hom.app X (μ.hom.app X (l.hom.app X b)), hmem X _⟩ :
        kernelIdeal μ.hom X) = -⟨_, hker X b⟩)).trans (congrArg (cl X) (neg_neg _))
    show l.hom.app X b - r.hom.app X (μ.hom.app X (l.hom.app X b)) =
      -(r.hom.app X b - l.hom.app X b)
    rw [hμl, neg_sub]
  let D' : Derivation' (M := ((SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).obj
        (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ)).val) r.hom :=
    { d := fun {X} => AddMonoidHom.mk' (e X) (e_add X)
      d_mul := fun {X} a b => e_mul X a b
      d_map := fun {X Y} f x => e_map f x
      d_app := fun {X} a => e_r X a }
  let F : Derivation' (M := (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val) φ.hom :=
    { d := fun {X} => AddMonoidHom.mk' (fun b => -e X (l.hom.app X b))
        (fun a b => by rw [map_add, e_add, neg_add])
      d_mul := fun {X} a b => by
        show -e X (l.hom.app X (a * b)) =
          a • (-e X (l.hom.app X b)) + b • (-e X (l.hom.app X a))
        rw [map_mul, e_mul, hμl, hμl, neg_add, smul_neg, smul_neg]
      d_map := fun {X Y} f b => by
        show -e Y (l.hom.app Y (B.obj.map f b)) =
          (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val.map f (-e X (l.hom.app X b))
        rw [l.hom.naturality_apply, e_map]
        exact (map_neg _ _).symm
      d_app := fun {X} a => by
        show -e X (l.hom.app X (φ.hom.app X a)) = 0
        have h : l.hom.app X (φ.hom.app X a) = r.hom.app X (φ.hom.app X a) := by
          have h' := congrArg (fun f : A ⟶ P => f.hom.app X a) hφ
          simpa using h'
        rw [h, e_r, neg_zero] }
  obtain ⟨hf, hfF⟩ := (sheafDifferentialPair_universal φ
    (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ)).surjective F
  have hfd : ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
      hf.val.app X ((sheafDifferentialPair φ).2.d b) = -e X (l.hom.app X b) := fun X b =>
    Derivation.congr_d hfF (X := X) b
  obtain ⟨D, hD⟩ := hext
  -- `δ` is `D` read in the module of differentials.
  let δ : ∀ X : Cᵒᵖ, P.obj.obj X → (sheafDifferentialPair φ).1.val.obj X := fun X x => D.d x
  have δ_add : ∀ (X : Cᵒᵖ) (x y : P.obj.obj X), δ X (x + y) = δ X x + δ X y :=
    fun X x y => map_add D.d x y
  have δ_sub : ∀ (X : Cᵒᵖ) (x y : P.obj.obj X), δ X (x - y) = δ X x - δ X y :=
    fun X x y => map_sub D.d x y
  have δ_r : ∀ (X : Cᵒᵖ) (b : B.obj.obj X), δ X (r.hom.app X b) = 0 := fun X b => D.d_app b
  have δ_l : ∀ (X : Cᵒᵖ) (b : B.obj.obj X),
      δ X (l.hom.app X b) = (sheafDifferentialPair φ).2.d b := hD
  have δ_map : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y) (x : P.obj.obj X),
      δ Y (P.obj.map f x) = (sheafDifferentialPair φ).1.val.map f (δ X x) :=
    fun f x => D.d_map f x
  have δ_mul : ∀ (X : Cᵒᵖ) (a : P.obj.obj X) (y : kernelIdeal μ.hom X),
      δ X (a * y.1) = (show B.obj.obj X from μ.hom.app X a) • δ X y.1 := by
    intro X a y
    have h : δ X (a * y.1) =
        (show B.obj.obj X from μ.hom.app X a) • δ X y.1 +
          (show B.obj.obj X from μ.hom.app X y.1) • δ X a := D.d_mul a y.1
    have h0 : μ.hom.app X y.1 = 0 := y.2
    rw [h0] at h
    exact h.trans ((congrArg _ (zero_smul _ _)).trans (add_zero _))
  have hlift : ∀ X : Cᵒᵖ,
      ∃ g : (kernelIdeal μ.hom X).Cotangent →+ (sheafDifferentialPair φ).1.val.obj X,
        (∀ y : kernelIdeal μ.hom X, g ((kernelIdeal μ.hom X).toCotangent y) =
          -(show (sheafDifferentialPair φ).1.val.obj X from D.d y.1)) ∧
        (∀ (a : P.obj.obj X) x, g (a • x) = (show B.obj.obj X from μ.hom.app X a) • g x) := by
    intro X
    let : Module (P.obj.obj X) ((sheafDifferentialPair φ).1.val.obj X) :=
      Module.compHom _ (show (P.obj.obj X) →+* ((ringCatSheaf B).obj.obj X) from
        (μ.hom.app X).hom)
    let f : kernelIdeal μ.hom X →ₗ[P.obj.obj X] (sheafDifferentialPair φ).1.val.obj X :=
      { toFun := fun y => -δ X y.1
        map_add' := fun y z => (congrArg Neg.neg (δ_add X y.1 z.1)).trans (neg_add _ _)
        map_smul' := fun a y => (congrArg Neg.neg (δ_mul X a y)).trans (smul_neg _ _).symm }
    have hf0 : ∀ x y : kernelIdeal μ.hom X, f (x * y) = 0 := by
      intro x y
      have h0 : μ.hom.app X x.1 = 0 := x.2
      show -δ X (x.1 * y.1) = 0
      rw [δ_mul X x.1 y, h0]
      exact (congrArg Neg.neg (zero_smul _ _)).trans neg_zero
    exact ⟨(Ideal.Cotangent.lift f hf0).toAddMonoidHom,
      fun y => Ideal.Cotangent.lift_toCotangent f hf0 y,
      fun a x => (Ideal.Cotangent.lift f hf0).map_smul a x⟩
  choose g hg hgsmul using hlift
  have hadd : ∀ (X : Cᵒᵖ) (x y : (conormalPresheaf μ.hom).obj X),
      g X (x + y) = g X x + g X y := fun X x y => map_add (g X) x y
  have hsmul : ∀ (X : Cᵒᵖ) (s : (quotientPresheaf μ.hom).obj X)
      (x : (conormalPresheaf μ.hom).obj X),
      g X (s • x) = (quotientToRingSheaf J P B μ).app X s •
        (show (sheafDifferentialPair φ).1.val.obj X from g X x) := by
    intro X s x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
    have h1 : (Ideal.Quotient.mk (kernelIdeal μ.hom X) a) •
        (show (kernelIdeal μ.hom X).Cotangent from x) =
          a • (show (kernelIdeal μ.hom X).Cotangent from x) :=
      Module.IsTorsionBySet.mk_smul (Ideal.isTorsionBySet_cotangent _) a _
    exact (congrArg (g X) h1).trans (hgsmul X a x)
  have hnat : ∀ (X Y : Cᵒᵖ) (f : X ⟶ Y) (x : (conormalPresheaf μ.hom).obj X),
      g Y ((conormalPresheaf μ.hom).map f x) =
        (sheafDifferentialPair φ).1.val.map f (g X x) := by
    intro X Y f x
    obtain ⟨y, rfl⟩ := (kernelIdeal μ.hom X).toCotangent_surjective x
    have hmap : (conormalPresheaf μ.hom).map f ((kernelIdeal μ.hom X).toCotangent y) =
        (kernelIdeal μ.hom Y).toCotangent ⟨P.obj.map f y.1, by
          have h0 : μ.hom.app X y.1 = 0 := y.2
          rw [RingHom.mem_ker, μ.hom.naturality_apply, h0, map_zero]⟩ := rfl
    refine (congrArg (g Y) hmap).trans ((hg Y _).trans ?_)
    rw [hg X y]
    exact (congrArg Neg.neg (δ_map f y.1)).trans (map_neg _ _).symm
  let ψ : Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ ⟶ (sheafDifferentialPair φ).1 :=
    sheafifyLiftDesc.{w, w, w, w} J P B μ (conormalPresheaf μ.hom) (sheafDifferentialPair φ).1
      (fun X x => g X x) hadd hsmul hnat
  have hψ : ∀ (X : Cᵒᵖ) (y : kernelIdeal μ.hom X),
      ψ.val.app X (cl X y) = -δ X y.1 := by
    intro X y
    exact (sheafifyLiftDesc_toAssociatedModule J P B μ (conormalPresheaf μ.hom)
      (sheafDifferentialPair φ).1 (fun X x => g X x) hadd hsmul hnat X _).trans (hg X y)
  have hfψ : hf ≫ ψ = 𝟙 _ := by
    apply (sheafDifferentialPair_universal φ (sheafDifferentialPair φ).1).injective
    ext X b
    show ψ.val.app X (hf.val.app X ((sheafDifferentialPair φ).2.d b)) =
      (sheafDifferentialPair φ).2.d b
    rw [hfd, e_l, hψ]
    show -δ X (r.hom.app X b - l.hom.app X b) = _
    rw [δ_sub, δ_r, zero_sub, neg_neg, δ_l]
  have hψf : ψ ≫ hf = 𝟙 _ := by
    refine sheafify_hom_ext J P B μ (conormalPresheaf μ.hom)
      (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ) (fun X x => ?_)
    obtain ⟨y, rfl⟩ := (kernelIdeal μ.hom X).toCotangent_surjective x
    show hf.val.app X (ψ.val.app X (cl X y)) = cl X y
    let D₂ := D.postcomp (-((SheafOfModules.restrictScalars
      ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).map hf).val)
    have hD₂ : ∀ (X : Cᵒᵖ) (x : P.obj.obj X),
        (show (Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} J P B μ).val.obj X from D₂.d x) =
          -(hf.val.app X (δ X x)) :=
      fun X x => rfl
    have h := hdet D' D₂ (fun X b => by
      show e X (l.hom.app X b) = D₂.d (l.hom.app X b)
      refine Eq.trans ?_ (hD₂ X _).symm
      rw [δ_l]
      exact (neg_neg _).symm.trans (congrArg Neg.neg (hfd X b)).symm) X y.1
    have h' : cl X y = -(hf.val.app X (δ X y.1)) := (e_ker X y).symm.trans h
    exact (congrArg (hf.val.app X) (hψ X y)).trans ((map_neg _ _).trans h'.symm)
  refine ⟨⟨hf, ψ, hfψ, hψf⟩, fun X b => ⟨hker X b, ?_⟩⟩
  exact (hfd X b).trans (e_l X b)

end HodgeAtoms

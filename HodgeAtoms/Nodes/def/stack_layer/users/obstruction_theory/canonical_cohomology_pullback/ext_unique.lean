module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import TauCeti.Algebra.Homology.Ext.Efface

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u u₁ v₁ u₂ v₂

attribute [local instance] HasExt.standard

/-- A natural morphism of the Ext-defined sheaf-cohomology δ-functors is determined by its
degree-zero component. -/
@[blueprint "canonical_cohomology_pullback.ext_unique"]
theorem sheafExtPullback_unique
    {C₁ : Type u₁} [Category.{v₁, u₁} C₁] {J₁ : GrothendieckTopology C₁}
    {C₂ : Type u₂} [Category.{v₂, u₂} C₂] {J₂ : GrothendieckTopology C₂}
    [HasSheafify J₁ AddCommGrpCat.{u}] [HasSheafify J₂ AddCommGrpCat.{u}]
    [HasExt (Sheaf J₁ AddCommGrpCat.{u})] [HasExt (Sheaf J₂ AddCommGrpCat.{u})]
    (pb : Sheaf J₂ AddCommGrpCat.{u} ⥤ Sheaf J₁ AddCommGrpCat.{u}) [pb.Additive]
    [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    (κ : pb.obj ((constantSheaf J₂ AddCommGrpCat.{u}).obj ↧(ULift.{u} ℤ)) ≅
      (constantSheaf J₁ AddCommGrpCat.{u}).obj ↧(ULift.{u} ℤ))
    (ψ : ∀ (F : Sheaf J₂ AddCommGrpCat.{u}) (n : ℕ),
      Sheaf.H F n →+ Sheaf.H (pb.obj F) n)
    (hNat : ∀ {F G : Sheaf J₂ AddCommGrpCat.{u}} (f : F ⟶ G) (n : ℕ)
      (x : Sheaf.H F n),
      ψ G n ((Sheaf.H.map f n) x) =
        (Sheaf.H.map (pb.map f) n) (ψ F n x))
    (hδ : ∀ (T : ShortComplex (Sheaf J₂ AddCommGrpCat.{u})) (hT : T.ShortExact)
      (n₀ n₁ : ℕ) (hn : n₀ + 1 = n₁) (x : Sheaf.H T.X₃ n₀),
      ∃ (hInvT : (ShortComplex.map T pb).ShortExact),
        ψ T.X₁ n₁ (Sheaf.H.δ hT n₀ n₁ hn x) =
          Sheaf.H.δ hInvT n₀ n₁ hn (ψ T.X₃ n₀ x))
    (hzero : ∀ (F : Sheaf J₂ AddCommGrpCat.{u}) (x : Sheaf.H F 0),
      Abelian.Ext.addEquiv₀ (ψ F 0 x) =
        κ.inv ≫ (pb.map (Abelian.Ext.addEquiv₀ x))) :
    ψ = fun F n => Sheaf.H.pullback pb κ.inv F n := by
  -- Naturality is part of the morphism of δ-functors; the comparison uses `hδ` and degree zero.
  have _nat := @hNat
  funext F n
  induction n generalizing F with
  | zero =>
    ext x
    apply Abelian.Ext.addEquiv₀.injective
    rw [hzero, Sheaf.H.addEquiv₀_pullback]
  | succ n ih =>
    ext x
    obtain ⟨Z, f, hf, hxf⟩ := Abelian.Ext.exists_mono_comp_mk₀_eq_zero x
    let S : ShortComplex (Sheaf J₂ AddCommGrpCat.{u}) :=
      ShortComplex.mk (X₁ := F) (X₂ := Z) (X₃ := cokernel f) f (cokernel.π f)
        (cokernel.condition f)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) hf inferInstance
    have hx0 : Sheaf.H.map S.f (n + 1) x = 0 := hxf
    obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₁ hS x hx0 (n₀ := n) (h := rfl)
    obtain ⟨hInv, hψ⟩ := hδ S hS n (n + 1) rfl y
    have hInv_eq : hInv = hS.map_of_exact pb := Subsingleton.elim _ _
    rw [← hy, hψ, hInv_eq, ih S.X₃, ← Sheaf.H.pullback_δ pb κ.inv hS n (n + 1) rfl y]

end HodgeAtoms.Stack

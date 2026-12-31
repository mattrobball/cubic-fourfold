module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit
public import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationTower
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.etale_site_affine_basis_acyclic
import StacksFrontier.AlgebraicGeometry.Duality.AffineVanishing.UpperBounds
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedLimits
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.TruncationConvergenceAcyclicCover

public section

open CategoryTheory Pretriangulated TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v w

namespace HodgeAtoms.Stack

/-- An object of the derived category of an abelian category with countable products and enough
injectives is a derived limit of its truncations from below, if every map to a derived limit of
the tower that is compatible with the truncation maps is an isomorphism. -/
private theorem isDerivedLimit_truncGETower_of_isIso {A : Type u} [Category.{v} A] [Abelian A]
    [Limits.HasProductsOfShape ℕ A] [EnoughInjectives A] [HasDerivedCategory.{w} A]
    (E : DerivedCategory A)
    [hprod : Limits.HasProduct fun n : ℕ => (Stacks.DerivedLimit.truncGETower A E).obj ⟨n⟩]
    (h : ∀ (L : DerivedCategory A) (c : E ⟶ L)
      (p : L ⟶ ∏ᶜ fun n : ℕ => (Stacks.DerivedLimit.truncGETower A E).obj ⟨n⟩)
      (δ : (∏ᶜ fun n : ℕ => (Stacks.DerivedLimit.truncGETower A E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧),
      Triangle.mk p (Limits.Pi.lift fun n : ℕ =>
        Limits.Pi.π (fun n : ℕ => (Stacks.DerivedLimit.truncGETower A E).obj ⟨n⟩) n -
          Limits.Pi.π (fun n : ℕ => (Stacks.DerivedLimit.truncGETower A E).obj ⟨n⟩) (n + 1) ≫
            (Stacks.DerivedLimit.truncGETower A E).map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory A) →
      (∀ n : ℕ, c ≫ p ≫
        Limits.Pi.π (fun n : ℕ => (Stacks.DerivedLimit.truncGETower A E).obj ⟨n⟩) n =
          (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) → IsIso c) :
    Stacks.CategoryTheory.Pretriangulated.IsDerivedLimit
      (Stacks.DerivedLimit.truncGETower A E) E := by
  obtain ⟨_, L, hL⟩ := Stacks.DerivedCategory.exists_isDerivedLimit_of_forall_isGE
    (Stacks.DerivedLimit.truncGETower A E) fun n => ⟨-(n : ℤ), by
      rw [Stacks.DerivedLimit.truncGETower_obj]
      infer_instance⟩
  obtain ⟨p, δ, hT⟩ := hL
  obtain ⟨c, hc⟩ := (Triangle.mk p _ δ).coyoneda_exact₂ hT
    (Stacks.DerivedLimit.truncGETowerCone E) (Stacks.DerivedLimit.truncGETowerCone_comp_diff E)
  change Stacks.DerivedLimit.truncGETowerCone E = c ≫ p at hc
  have hciso : IsIso c := h L c p δ hT fun n => by
    rw [← Category.assoc, ← hc]
    exact Stacks.DerivedLimit.truncGETowerCone_comp_π E n
  exact Stacks.CategoryTheory.Pretriangulated.isDerivedLimit_of_iso _ ⟨p, δ, hT⟩ (asIso c).symm

attribute [local instance] Stacks.Cohomology.AcyclicCover.evaluation_additive
  HasDerivedCategory.standard

/-- If the cohomology sheaves of `E` have no higher cohomology over a class of objects covering the
site, then `E` is a derived limit of its truncations from below. -/
private theorem isDerivedLimit_truncGETower_of_acyclic {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [EnoughInjectives (SheafOfModules.{u} O)]
    (E : DerivedCategory (SheafOfModules.{u} O))
    (B : ObjectProperty C)
    (hB : Stacks.CategoryTheory.GrothendieckTopology.HasEnoughObjects J B)
    (hvan : ∀ V : C, B V → ∀ p : ℕ, 0 < p → ∀ q : ℤ,
      Limits.IsZero (((SheafOfModules.evaluation O (.op V)).rightDerived p).obj
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u} O) q).obj E)))
    [Limits.HasProduct fun n : ℕ =>
      (Stacks.DerivedLimit.truncGETower (SheafOfModules.{u} O) E).obj ⟨n⟩] :
    Stacks.CategoryTheory.Pretriangulated.IsDerivedLimit
      (Stacks.DerivedLimit.truncGETower (SheafOfModules.{u} O) E) E :=
  isDerivedLimit_truncGETower_of_isIso E fun L c p δ hL hc =>
    Stacks.Cohomology.AcyclicCover.isIso_to_isDerivedLimit_truncGETower_of_acyclic
      O E B hB hvan L c p δ hL hc

/-- Postnikov convergence on the small étale site of a Deligne–Mumford stack: every object of
the derived category of modules with quasi-coherent cohomology is a derived limit of its
truncations from below. -/
@[blueprint "stack_proper_direct_image_postnikov_convergence"]
theorem dmStackPostnikovConvergence {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (E : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (hE : ∀ j : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) j).obj E))
    [Limits.HasProduct fun k : ℕ => (Stacks.DerivedLimit.truncGETower (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) E).obj ⟨k⟩] :
    @Stacks.CategoryTheory.Pretriangulated.IsDerivedLimit _ _ _ _ _
      (fun n => DerivedCategory.instAdditiveShiftFunctorInt n)
      DerivedCategory.instPretriangulated
      (Stacks.DerivedLimit.truncGETower (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) E) _ E := by
  obtain ⟨B, hB, hvan, _⟩ := etaleSiteAffineBasisAcyclic hX
  exact isDerivedLimit_truncGETower_of_acyclic _ E B hB fun V hV p hp q =>
    hvan V hV _ (hE q) p hp

end HodgeAtoms.Stack

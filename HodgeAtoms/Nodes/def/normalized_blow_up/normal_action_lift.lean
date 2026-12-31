module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.lifted_action
import HodgeAtoms.Nodes.«def».normalized_blow_up.normal_lift
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Group actions lift to a normal scheme that is integral and birational over the target
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- The product of a smooth geometrically irreducible scheme with a normal integral scheme is
integral and normal. -/
private theorem isIntegral_isNormal_tensor {S : Scheme.{u}} (G X : Over S) [Smooth G.hom]
    [GeometricallyIrreducible G.hom] [IsIntegral X.left]
    [Stacks.AlgebraicGeometry.IsNormal X.left] :
    IsIntegral (G ⊗ X).left ∧ Stacks.AlgebraicGeometry.IsNormal (G ⊗ X).left := by
  have h1 : Smooth (Limits.pullback.snd G.hom X.hom) := inferInstance
  have h2 : IsReduced (Limits.pullback G.hom X.hom) :=
    (Limits.pullback.snd G.hom X.hom).isReduced_of_smooth
  have h3 : IrreducibleSpace (Limits.pullback G.hom X.hom : Scheme.{u}) := inferInstance
  refine ⟨?_, ?_⟩
  · change IsIntegral (Limits.pullback G.hom X.hom)
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    exact ⟨h3, h2⟩
  · exact Stacks.AlgebraicGeometry.isNormal_of_smooth (Limits.pullback.snd G.hom X.hom)

/-- Let `G` be a smooth group scheme with geometrically irreducible fibres over `S`, acting on an
integral `S`-scheme `Z`, and let `ν : X ⟶ Z` be an integral birational morphism over `S` from a
normal integral scheme. Then `G` acts on `X` in exactly one way for which `ν` is equivariant. -/
theorem exists_normal_action_lift {S : Scheme.{u}} (G X Z : Over S) [GrpObj G] [Smooth G.hom]
    [GeometricallyIrreducible G.hom] [IsIntegral X.left] [IsIntegral Z.left]
    [Stacks.AlgebraicGeometry.IsNormal X.left] [ModObj G Z] (ν : X ⟶ Z) [IsIntegralHom ν.left]
    (hν : Stacks.AlgebraicGeometry.IsBirational ν.left) :
    ∃ act : ModObj G X, IsModHom G ν ∧
      ∀ s : G ⊗ X ⟶ X, s ≫ ν = (G ◁ ν) ≫ γ[G, Z] → s = act.smul := by
  have hdom : IsDominant ν.left := isDominant_of_isBirational ν.left hν
  obtain ⟨hint, hnorm⟩ := isIntegral_isNormal_tensor G X
  obtain ⟨hint', hnorm'⟩ := isIntegral_isNormal_tensor G (G ⊗ X)
  -- the unit section shows that the action composed with `ν` is dominant
  have hsec : (λ_ X).inv ≫ (η[G] ▷ X) ≫ (G ◁ ν) ≫ γ[G, Z] = ν := by
    have h0 : (η[G] ▷ Z) ≫ γ[G, Z] = (λ_ Z).hom := ModObj.one_smul (M := G) Z
    rw [← whisker_exchange_assoc, h0, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have hdomof : ∀ (T : Over S) (t : X ⟶ T) (g : T ⟶ Z), t ≫ g = ν → IsDominant g.left := by
    intro T t g h
    refine ⟨hdom.denseRange.mono ?_⟩
    rintro _ ⟨x, rfl⟩
    refine ⟨t.left x, ?_⟩
    rw [← h]
    rfl
  have hdomg : IsDominant ((G ◁ ν) ≫ γ[G, Z]).left :=
    hdomof _ ((λ_ X).inv ≫ (η[G] ▷ X)) _ (by rw [Category.assoc, hsec])
  have hdom2 : IsDominant ((μ[G] ▷ X) ≫ (G ◁ ν) ≫ γ[G, Z]).left := by
    refine hdomof _ ((λ_ X).inv ≫ (((λ_ (𝟙_ (Over S))).inv ≫ (η[G] ⊗ₘ η[G])) ▷ X)) _ ?_
    have h3 : (η[G] ⊗ₘ η[G]) ≫ μ[G] = (λ_ (𝟙_ (Over S))).hom ≫ η[G] := by
      rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]
    rw [Category.assoc, ← comp_whiskerRight_assoc, Category.assoc, h3, Iso.inv_hom_id_assoc, hsec]
  -- morphisms to `X` from normal integral schemes are determined by their composites with `ν`
  have huniq : ∀ (T : Over S) [IsIntegral T.left] [Stacks.AlgebraicGeometry.IsNormal T.left]
      (k : T ⟶ Z), IsDominant k.left → ∀ f g : T ⟶ X, f ≫ ν = k → g ≫ ν = k → f = g := by
    intro T _ _ k hd f g hf hg
    apply Over.OverMorphism.ext
    exact (existsUnique_lift_of_isIntegralHom_of_isBirational ν.left hν k.left
      (fun x hx => map_mem_genericPoints_of_isDominant _ hx)).unique
        (congrArg (fun k : T ⟶ Z => k.left) hf) (congrArg (fun k : T ⟶ Z => k.left) hg)
  obtain ⟨l, hl, -⟩ := existsUnique_lift_of_isIntegralHom_of_isBirational ν.left hν
    ((G ◁ ν) ≫ γ[G, Z]).left (fun x hx => map_mem_genericPoints_of_isDominant _ hx)
  let s : G ⊗ X ⟶ X := Over.homMk l (by
    rw [← Over.w ν, ← Category.assoc]
    rw [hl]
    exact Over.w ((G ◁ ν) ≫ γ[G, Z]))
  have hs : s ≫ ν = (G ◁ ν) ≫ γ[G, Z] := Over.OverMorphism.ext hl
  have hint3 : IsIntegral ((G ⊗ G) ⊗ X).left := by
    have : Nonempty ((G ⊗ G) ⊗ X).left := (inferInstance : Nonempty (G ⊗ (G ⊗ X)).left).map
      (α_ G G X).inv.left
    exact isIntegral_of_isOpenImmersion (α_ G G X).hom.left
  have hnorm3 : Stacks.AlgebraicGeometry.IsNormal ((G ⊗ G) ⊗ X).left :=
    Stacks.AlgebraicGeometry.isNormal_of_smooth (α_ G G X).hom.left
  obtain ⟨act, hact, heq⟩ := exists_modObj_of_unique_lift ν s hs
    (fun f hf => huniq X ν hdom f (𝟙 X) hf (Category.id_comp ν))
    (fun f g hf hg => huniq _ _ hdom2 f g hf hg)
  exact ⟨act, heq, fun s' hs' => (huniq _ _ hdomg s' s hs' hs).trans hact.symm⟩

end HodgeAtoms

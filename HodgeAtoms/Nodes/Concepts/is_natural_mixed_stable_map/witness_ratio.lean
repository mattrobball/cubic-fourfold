module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A pair of torsor maps over the same base has a natural ratio on test schemes.
Transport back along the marking recovers the unique translation on each torsor. -/
theorem mixedWitnessRatio {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X]
    {K : SchPseudofunctor.{u}}
    (R : K.CoGrothendieck ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (ρ σ : R ⟶ (Functor.const _).obj t)
    (hb : ∀ x, (ρ.app x).base = (σ.app x).base)
    (χ : (R ⋙ Pseudofunctor.CoGrothendieck.forget _) ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget K) :
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    letI := t.fiber.act
    ∃ (h : ∀ (V : Scheme.{u}), K.obj ⟨op V⟩ → (V ⟶ G.X.left))
      (g : ∀ x, (R.obj x).base ⟶ G.X),
      (∀ V {x y : K.obj ⟨op V⟩}, (x ⟶ y) → h V x = h V y) ∧
      (∀ {V' V : Scheme.{u}} (f : V' ⟶ V) (x : K.obj ⟨op V⟩),
        h V' ((K.map f.op.toLoc).toFunctor.obj x) = f ≫ h V x) ∧
      ∀ x, χ.hom.app x ≫ h x.base x.fiber = (g x).left ∧
        ((R.obj x).fiber.π ≫ g x) • (show (R.obj x).fiber.E ⟶ t.fiber.E from E.map (ρ.app x)) =
          E.map (σ.app x) := by
  intro E
  let actT : ModObj G.X t.fiber.E := t.fiber.act
  have hr (x : K.CoGrothendieck) : ∃ g : (R.obj x).base ⟶ G.X,
      ((R.obj x).fiber.π ≫ g) • (show (R.obj x).fiber.E ⟶ t.fiber.E from E.map (ρ.app x)) = E.map (σ.app x) ∧
      ∀ y : (R.obj x).base ⟶ G.X, ((R.obj x).fiber.π ≫ y) •
        (show (R.obj x).fiber.E ⟶ t.fiber.E from E.map (ρ.app x)) = E.map (σ.app x) → y = g :=
    torsorMap_existsUnique_ratio G (ρ.app x) (σ.app x) (hb x)
  choose g hg uniq using hr
  have nat {x y} (a : x ⟶ y) : (R.map a).base ≫ g y = g x := by
    apply uniq x
    have hπ : (R.obj x).fiber.π ≫ (R.map a).base =
        E.map (R.map a) ≫ (R.obj y).fiber.π := (torsorTotalSpace_map_π (R.map a)).symm
    have hn (r : R ⟶ (Functor.const _).obj t) :
        E.map (R.map a) ≫ E.map (r.app y) = E.map (r.app x) := by
      rw [← E.map_comp, r.naturality a]
      simp
    change ((R.obj x).fiber.π ≫ (R.map a).base ≫ g y) •
      (show (R.obj x).fiber.E ⟶ t.fiber.E from E.map (ρ.app x)) = E.map (σ.app x)
    rw [← Category.assoc, hπ, Category.assoc, ← hn ρ, ← ModObj.comp_smul (M := G.X) (X := t.fiber.E)]
    exact (congrArg (E.map (R.map a) ≫ ·) (hg y)).trans (hn σ)
  let k (x : K.CoGrothendieck) := χ.inv.app x ≫ (g x).left
  have hk (x y : K.CoGrothendieck) (a : x ⟶ y) : a.base ≫ k y = k x := by
    have h : a.base ≫ χ.inv.app y = χ.inv.app x ≫ (R.map a).base.left := χ.inv.naturality a
    have w : (R.map a).base.left ≫ (g y).left = (g x).left := congrArg CommaMorphism.left (nat a)
    unfold k
    rw [← Category.assoc, h, Category.assoc, w]
  refine ⟨fun V x => k ⟨V, x⟩, g, ?_, ?_, fun x => ⟨?_, hg x⟩⟩
  · intro V x y a
    have w : 𝟙 V ≫ k ⟨V, y⟩ = k ⟨V, x⟩ :=
      hk _ _ ((Pseudofunctor.CoGrothendieck.ι K V).map a)
    exact w.symm.trans (Category.id_comp _)
  · intro V' V f x
    exact (hk ⟨V', (K.map f.op.toLoc).toFunctor.obj x⟩ ⟨V, x⟩ ⟨f, 𝟙 _⟩).symm
  · change χ.hom.app x ≫ χ.inv.app x ≫ (g x).left = _
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

end HodgeAtoms.Stack

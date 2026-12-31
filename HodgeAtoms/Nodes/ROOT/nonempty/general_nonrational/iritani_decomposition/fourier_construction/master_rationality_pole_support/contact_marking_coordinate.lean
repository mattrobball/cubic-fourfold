module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

theorem contact_marking_coordinate {Y Q D : StackInGroupoids.{0}}
    (k : StackInGroupoids.Hom Y Q) (q : StackInGroupoids.Hom Q D)
    (d : D.toSchPseudofunctor.CoGrothendieck)
    (φ : ∀ x : Y.toSchPseudofunctor.CoGrothendieck, (M q).obj ((M k).obj x) ⟶ d)
    (hφ : ∀ {x y : Y.toSchPseudofunctor.CoGrothendieck} (b : x ⟶ y), (M q).map ((M k).map b) ≫ φ y = φ x)
    (lift : ∀ (V : Scheme.{0}) (x y : Y.toSchPseudofunctor.obj ⟨op V⟩)
      (a : (M k).obj ⟨V,x⟩ ⟶ (M k).obj ⟨V,y⟩),
      a.base = 𝟙 V → (M q).map a ≫ φ ⟨V,y⟩ = φ ⟨V,x⟩ →
      ∃ b : (⟨V,x⟩ : Y.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨V,y⟩, b.base = 𝟙 V ∧ (M k).map b = a)
    {K : Type} [Field K] (y : Y.toSchPseudofunctor.obj ⟨op (pt K)⟩)
    (c : K)
    (hc : ∀ (F : Type) [Field F] (z : Y.toSchPseudofunctor.obj ⟨op (pt F)⟩)
      (p r : (⟨pt F,z⟩ : Y.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt K,y⟩),
      p.base.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c) =
        r.base.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c))
    {F : Type} [Field F] (z : Q.toSchPseudofunctor.obj ⟨op (pt F)⟩)
    (f g : (⟨pt F,z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ (M k).obj ⟨pt K,y⟩)
    (he : (M q).map f ≫ φ ⟨pt K,y⟩ = (M q).map g ≫ φ ⟨pt K,y⟩) :
    f.base.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c) =
      g.base.appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom c) := by
  let V := pt F
  let x := (Y.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj y
  let x' := (Y.toSchPseudofunctor.map g.base.op.toLoc).toFunctor.obj y
  let a : (⟨V,x⟩ : Y.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt K,y⟩ := ⟨f.base,𝟙 _⟩
  let a' : (⟨V,x'⟩ : Y.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨pt K,y⟩ := ⟨g.base,𝟙 _⟩
  obtain ⟨b,hb,eb⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid ((M k).map a) f (𝟙 V) (Category.id_comp _)
  obtain ⟨e,he',ee⟩ := StackBigFlatSite.factor_over _ Q.isGroupoid (b ≫ g) ((M k).map a')
    (𝟙 V) (by change 𝟙 V ≫ g.base = b.base ≫ g.base; rw [hb])
  have hm : (M q).map e ≫ φ ⟨V,x'⟩ = φ ⟨V,x⟩ := by
    rw [← hφ a', ← Category.assoc, ← Functor.map_comp, ee, Functor.map_comp,
      Category.assoc, ← he, ← Category.assoc, ← Functor.map_comp, eb, hφ]
  obtain ⟨u,hu,_⟩ := lift V x x' e he' hm
  have h := hc F x a (u ≫ a')
  have hu' : (u ≫ a').base = g.base := by
    change u.base ≫ g.base = _
    rw [hu, Category.id_comp]
  rwa [hu'] at h

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.product_stable
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.geometry
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.descend
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.second_rank

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Two good pairs and a homomorphism of their tori have a third good pair of the first rank that
maps to the second one, equivariantly along the homomorphism and smoothly on the quotients. -/
theorem exists_roofProductPair_map {r t s : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d) (b : EdidinGrahamStablePair (K := ℂ) t v' d')
    (φ : G(r) ⟶ G(t)) (j : ℤ) (hj : d - j < ((min a.codim b.codim : ℕ) : ℤ))
    (hs : r + s = a.pair.dimension + t) :
    letI := a.pair.torsorObject.act
    letI := b.pair.torsorObject.act
    ∀ (Y : Over a.pair.quotient.left)
      (cover : a.pair.torsorObject.E ⊗ b.pair.torsorObject.E ⟶
        (Over.map a.pair.quotient.hom).obj Y),
      IsAlgebraicAssociatedBundle γ[(G(r)).X, a.pair.torsorObject.E]
        ((φ.hom.hom ▷ b.pair.torsorObject.E) ≫ γ[(G(t)).X, b.pair.torsorObject.E])
        a.pair.torsorObject.π Y cover →
      ∃ (c : EdidinGrahamStablePair (K := ℂ) r j d)
        (l : c.pair.torsorObject.E ⟶ b.pair.torsorObject.E)
        (g : c.pair.quotient ⟶ b.pair.quotient),
        c.pair.dimension = a.pair.dimension + b.pair.dimension ∧
        l ≫ b.pair.torsorObject.π = c.pair.torsorObject.π ≫ g ∧
        (φ.hom.hom ⊗ₘ l) ≫ b.pair.torsorObject.act.smul = c.pair.torsorObject.act.smul ≫ l ∧
        SmoothOfRelativeDimension s g.left := by
  intro Y cover hY
  let := a.pair.torsorObject.act
  let := b.pair.torsorObject.act
  obtain ⟨-, hsep, hft, hqc⟩ := roofProductGeometry a b _ Y cover hY
  obtain ⟨c, e, l, hd, -, hact⟩ :=
    roofProductGoodPair_stable a b φ j hj Y cover hY hsep hft hqc
  let := c.pair.torsorObject.act
  have : IsFppfGTorsor (G := (G(r)).X) c.pair.torsorObject.π := c.pair.torsorObject.isTorsor
  have : IsFppfGTorsor (G := (G(t)).X) b.pair.torsorObject.π := b.pair.torsorObject.isTorsor
  have hl : (φ.hom.hom ⊗ₘ (l.hom ≫ snd _ _)) ≫ γ[(G(t)).X, b.pair.torsorObject.E] =
      γ[(G(r)).X, c.pair.torsorObject.E] ≫ l.hom ≫ snd _ _ := by
    have h := congrArg (fun f => f ≫ snd a.pair.torsorObject.E b.pair.torsorObject.E) hact
    dsimp only at h
    rw [Category.assoc, Category.assoc, lift_snd] at h
    refine Eq.trans ?_ h.symm
    rw [tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
  obtain ⟨g, hg, -⟩ := torsor_map_of_equivariant (πU := c.pair.torsorObject.π)
    (πV := b.pair.torsorObject.π) hl
  exact ⟨c, l.hom ≫ snd _ _, g, hd, hg, hl,
    roofProductSecondSmooth_rank a b c.pair.finiteType hs l c.pair.torsorObject.π g hg⟩

end HodgeAtoms.Stack

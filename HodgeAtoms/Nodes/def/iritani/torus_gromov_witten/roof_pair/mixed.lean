module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_associated_bundle
public import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.product
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.geometry
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.diagonal
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.torsor
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.section
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.second
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A common stable pair for a graph between standard pairs of ranks one and two.
The two projections have specified smooth dimensions and the given graph lifts
to a section, including on the free loci. -/
theorem exists_mixedRankRoof (s : ℕ) (v d v' d' : ℤ)
    (hc : d - v < ((s+1 : ℕ) : ℤ)) (hc' : d' - v' < ((s+1 : ℕ) : ℤ))
    (φ : G₁ ⟶ G₂) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s+1) hc
    let b := mkStandardStablePair (k := ℂ) (r := 2) v' d' (s+1) hc'
    let U := a.pair.torsorObject.E
    let V := b.pair.torsorObject.E
    letI := a.pair.torsorObject.act
    letI := b.pair.torsorObject.act
    ∀ (i : U ⟶ V) (j : a.pair.quotient ⟶ b.pair.quotient),
      (φ.hom.hom ⊗ₘ i) ≫ γ[(G₂).X,V] = γ[(G₁).X,U] ≫ i →
      i ≫ b.pair.torsorObject.π = a.pair.torsorObject.π ≫ j →
      ∃ (c : EdidinGrahamStablePair (K := ℂ) 1 (d+1) d)
        (l : c.pair.torsorObject.E ≅ U ⊗ V)
        (q : c.pair.quotient ⟶ a.pair.quotient) (r : c.pair.quotient ⟶ b.pair.quotient)
        (σ : a.pair.quotient ⟶ c.pair.quotient),
        c.pair.dimension = a.pair.dimension + b.pair.dimension ∧
        SmoothOfRelativeDimension b.pair.dimension q.left ∧
        SmoothOfRelativeDimension (a.pair.dimension+1) r.left ∧
        σ ≫ q = 𝟙 _ ∧ σ ≫ r = j ∧
        lift (𝟙 U) i ≫ l.inv ≫ c.pair.torsorObject.π = a.pair.torsorObject.π ≫ σ ∧
        l.hom ≫ fst U V ≫ a.pair.torsorObject.π = c.pair.torsorObject.π ≫ q ∧
        l.hom ≫ snd U V ≫ b.pair.torsorObject.π = c.pair.torsorObject.π ≫ r ∧
        c.pair.torsorObject.act.smul ≫ l.hom = (G₁).X ◁ l.hom ≫
          lift ((G₁).X ◁ fst U V ≫ γ[(G₁).X,U])
            ((G₁).X ◁ snd U V ≫ φ.hom.hom ▷ V ≫ γ[(G₂).X,V]) := by
  intro a b U V i j hi hj
  let := a.pair.torsorObject.act
  let := b.pair.torsorObject.act
  let : ModObj (G₁).X V := Mod.scalarRestriction φ.hom.hom V
  have : IsFppfGTorsor (G := (G₁).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have : IsFppfGTorsor (G := (G₂).X) b.pair.torsorObject.π := b.pair.torsorObject.isTorsor
  obtain ⟨Y,w,hy⟩ := exists_torusBorelRoof_associatedBundle 1 2 v d v' d' s s hc hc' φ
  let W := (Over.map a.pair.quotient.hom).obj Y
  let q : W ⟶ a.pair.quotient := Over.homMk Y.hom rfl
  have hq : w ≫ q = fst U V ≫ a.pair.torsorObject.π :=
    ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hy).1.w
  obtain ⟨sq,hs,hf,hcpt⟩ := roofProductGeometry a b _ Y w hy
  obtain ⟨c,e,l,hd,hπ,ha⟩ := roofProductGoodPair a b φ Y w hy hs hf hcpt
  obtain ⟨act,hact⟩ := exists_modObj_product (G₁).X U V
  let := act
  have : IsFppfGTorsor (G := (G₁).X) w := isFppfGTorsor_associatedBundle hy hact
  obtain ⟨r,σ,hr,hσ,h₁,h₂⟩ := roofProductSection hi hj hq hact
  have sr := roofProductSecondSmooth a b hf w r hr
  refine ⟨c,l,e.hom ≫ q,e.hom ≫ r,σ ≫ e.inv,hd,?_,?_,?_,?_,?_,?_,?_,ha⟩
  · have : SmoothOfRelativeDimension b.pair.dimension q.left := sq
    have h := smoothOfRelativeDimension_comp 0 b.pair.dimension e.hom.left q.left
    rw [Nat.zero_add] at h
    exact h
  · have h := smoothOfRelativeDimension_comp 0 (a.pair.dimension+1) e.hom.left r.left
    rw [Nat.zero_add] at h
    exact h
  · rw [Category.assoc, e.inv_hom_id_assoc, h₁]
  · rw [Category.assoc, e.inv_hom_id_assoc, h₂]
  · apply (cancel_mono e.hom).mp
    simp only [Category.assoc, ← hπ, l.inv_hom_id_assoc, e.inv_hom_id, hσ]
    rw [Category.comp_id]
  · rw [← hq, ← Category.assoc, hπ, Category.assoc]
  · rw [hr, ← Category.assoc, hπ, Category.assoc]

end HodgeAtoms.Stack

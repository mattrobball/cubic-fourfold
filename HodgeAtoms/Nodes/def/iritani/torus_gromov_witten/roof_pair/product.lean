module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.algebraic_roof_helpers
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.product_open
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.zero

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The mixed quotient of the two free loci by the first torus is itself a
stable pair at index one above the stack dimension. Its torsor is marked
by the two original free loci, with the diagonal action along the homomorphism. -/
theorem roofProductGoodPair {r t : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d) (b : EdidinGrahamStablePair (K := ℂ) t v' d')
    (φ : G(r) ⟶ G(t)) :
    let U := a.pair.torsorObject.E
    let V := b.pair.torsorObject.E
    letI := a.pair.torsorObject.act
    letI := b.pair.torsorObject.act
    let actV := (φ.hom.hom ▷ V) ≫ γ[(G(t)).X,V]
    ∀ (Y : Over a.pair.quotient.left) (cover : U ⊗ V ⟶ (Over.map a.pair.quotient.hom).obj Y),
      IsAlgebraicAssociatedBundle γ[(G(r)).X,U] actV a.pair.torsorObject.π Y cover →
      let W := (Over.map a.pair.quotient.hom).obj Y
      IsSeparated W.hom → LocallyOfFiniteType W.hom → QuasiCompact W.hom →
      ∃ (c : EdidinGrahamStablePair (K := ℂ) r (d+1) d)
        (e : c.pair.quotient ≅ W) (l : c.pair.torsorObject.E ≅ U ⊗ V),
        c.pair.dimension = a.pair.dimension + b.pair.dimension ∧
        l.hom ≫ cover = c.pair.torsorObject.π ≫ e.hom ∧
        c.pair.torsorObject.act.smul ≫ l.hom = (G(r)).X ◁ l.hom ≫
          lift ((G(r)).X ◁ fst U V ≫ γ[(G(r)).X,U]) ((G(r)).X ◁ snd U V ≫ actV) := by
  intro U V actV Y cover hY W hsep hft hqc
  let := a.pair.action
  let := b.pair.action
  let := a.pair.torsorObject.act
  let := b.pair.torsorObject.act
  let Z : Over S := Over.mk (AffineSpace (ULift (Fin b.pair.dimension)) S ↘ S)
  let : ModObj (G(r)).X b.pair.openTorsor.E := Mod.scalarRestriction φ.hom.hom V
  let : ModObj (G(r)).X (Over.mk (AffineSpace (ULift (Fin b.pair.dimension)) S ↘ S)) := Mod.scalarRestriction φ.hom.hom Z
  have : IsModHom (G(r)).X a.pair.openTorsor.eps := a.pair.openTorsor.isEquivariant
  have : IsModHom (G(t)).X b.pair.openTorsor.eps := b.pair.openTorsor.isEquivariant
  have : IsModHom (G(r)).X b.pair.openTorsor.eps :=
    Mod.scalarRestriction_hom φ.hom.hom V Z b.pair.openTorsor.eps
  have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
  have : IsOpenImmersion b.pair.openTorsor.eps.left := b.pair.isOpen
  have : IsFppfGTorsor (G := (G(r)).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  have lin := edidinGrahamLinearAction_scalarRestriction G(r) G(t) φ b.pair.dimension
    b.pair.action b.pair.linear
  let j : V ⟶ Z := b.pair.openTorsor.eps
  let : ModObj (G(r)).X V := Mod.scalarRestriction φ.hom.hom V
  have : IsModHom (G(r)).X j := Mod.scalarRestriction_hom φ.hom.hom V Z b.pair.openTorsor.eps
  have : IsOpenImmersion j.left := b.pair.isOpen
  obtain ⟨c,h,ε,hlin,hd,ht,he,ho,_,_⟩ :=
    roofProductOpenTorsor (G := (G(r)).X) (U := U) (V := V) (π := a.pair.torsorObject.π)
      (Y := Y) (cover := cover) hY a.pair.linear lin a.pair.openTorsor.eps j
  let P : @QuotientStackObj S (G(r)).X _ W _ c :=
    { E := U ⊗ V, π := cover, act := h, isTorsor := ht, eps := ε, isEquivariant := he }
  obtain ⟨q,_,hn,_,_,e,l,hπ,hact⟩ :=
    stablePairOfOpenTorsor_marked (d := d) c hlin W hsep hft hqc P ho
  refine ⟨q,e,l,hn,hπ,?_⟩
  change q.pair.torsorObject.act.smul ≫ l.hom = (G(r)).X ◁ l.hom ≫ h.smul at hact
  rw [hd] at hact
  exact hact

end HodgeAtoms.Stack

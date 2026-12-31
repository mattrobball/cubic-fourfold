module

public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Compare a test and its translate on one common refinement. Both lift
through the specified point, and the étale model detects their equality. -/
theorem bigJFixed_refinement_jet {X W Z S D : Scheme.{0}} [IsAffine D]
    (i : S ⟶ D) [IsFirstOrderThickening i] (g : W ⟶ X) [Etale g]
    (ψ : W ⟶ Z) [Etale ψ] (e : X ⟶ X) (s : S ⟶ W) (hs : s ≫ g ≫ e = s ≫ g)
    (v : D ⟶ X) (hv : i ≫ v = s ≫ g) :
    let p := pullback.fst (g ≫ e) g
    let q := pullback.snd (g ≫ e) g
    ∃ u : D ⟶ pullback (g ≫ e) g,
      i ≫ u = pullback.lift s s hs ∧
      u ≫ p ≫ g = v ∧ u ≫ q ≫ g = v ≫ e ∧
      (u ≫ p = u ≫ q ↔ v = v ≫ e) ∧
      (u ≫ p ≫ ψ = u ≫ q ≫ ψ ↔ v = v ≫ e) := by
  intro p q
  obtain ⟨a,⟨ha,ag⟩,uniq⟩ :=
    FormallyEtale.existsUnique_lift (f := g) i s v hv.symm
  obtain ⟨b,⟨hb,bg⟩,_⟩ :=
    FormallyEtale.existsUnique_lift (f := g) i s (v ≫ e)
      (by rw [← Category.assoc,hv,Category.assoc,hs])
  have h : a ≫ g ≫ e = b ≫ g := by rw [← Category.assoc,ag,bg]
  let u := pullback.lift a b h
  have up : u ≫ p = a := pullback.lift_fst _ _ _
  have uq : u ≫ q = b := pullback.lift_snd _ _ _
  have same : a = b ↔ v = v ≫ e := by
    constructor
    · intro ab
      exact ag.symm.trans ((congrArg (· ≫ g) ab).trans bg)
    · intro he
      exact (uniq b ⟨hb,bg.trans he.symm⟩).symm
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc,up,ha,pullback.lift_fst]
    · rw [Category.assoc,uq,hb,pullback.lift_snd]
  · rw [← Category.assoc,up,ag]
  · rw [← Category.assoc,uq,bg]
  · rw [up,uq]; exact same
  · rw [← Category.assoc,← Category.assoc,up,uq,← same]
    constructor
    · intro ab
      obtain ⟨_,_,huniq⟩ := FormallyEtale.existsUnique_lift (f := ψ) i s (a ≫ ψ)
        (by rw [← Category.assoc,ha])
      exact (huniq a ⟨ha,rfl⟩).trans (huniq b ⟨hb,ab.symm⟩).symm
    · exact fun ab => congrArg (· ≫ ψ) ab

end HodgeAtoms

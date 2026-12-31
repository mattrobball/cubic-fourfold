module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_specialize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_equality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loop.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop.api

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- A normalized comparison on the family induces the actual fixing loop on the prestable base at the chosen group point. -/
theorem bigJFixed_fixing_point {Q W U P Z M : SchPseudofunctor.{0}}
    (π : W ⟶ Q) (r : U ⟶ P) (l : W ⟶ U) (w : Q ⟶ P)
    (v : l ≫ r = π ≫ w)
    (s : Q ⟶ W) (t : P ⟶ U) (us : s ≫ π = 𝟙 Q) (ut : t ≫ r = 𝟙 P)
    (e : s ≫ l = w ≫ t)
    (h : U ⟶ Z) (i : P ⟶ M) {τ : Q ⟶ M} (c : w ≫ i ≅ τ)
    (pr act : Z ⟶ M) (b : r ≫ i ≅ h ≫ pr) (z : r ≫ i ≅ h ≫ act)
    {B : SchPseudofunctor.{0}} (p : M ⟶ B) (u : pr ≫ p ≅ act ≫ p)
    (u₀ : Q ⟶ W) (a₀ : (π ≫ τ) ≫ p ≅ (π ≫ τ) ≫ p) :
    let d := (α_ l r i).symm ≪≫ whiskerRightIso (eqToIso v) i ≪≫ (α_ π w i) ≪≫ whiskerLeftIso π c
    let a := (α_ t r i).symm ≪≫ whiskerRightIso (eqToIso ut) i ≪≫ (λ_ i)
    let ep := (α_ l h pr) ≪≫ whiskerLeftIso l b.symm ≪≫ d
    let ea := (α_ l h act) ≪≫ whiskerLeftIso l z.symm ≪≫ d
    bigJFixed_normalized_loop p pr act u (l ≫ h) (π ≫ τ) ep ea u₀ a₀ →
    let bp := (α_ t h pr) ≪≫ whiskerLeftIso t b.symm ≪≫ a
    let ba := (α_ t h act) ≪≫ whiskerLeftIso t z.symm ≪≫ a
    let jp := whiskerRightIso (Iso.refl (w ≫ t ≫ h)) pr ≪≫
      (α_ w (t ≫ h) pr) ≪≫ whiskerLeftIso w bp ≪≫ c
    let ja := whiskerRightIso (Iso.refl (w ≫ t ≫ h)) act ≪≫
      (α_ w (t ≫ h) act) ≪≫ whiskerLeftIso w ba ≪≫ c
    let η := (α_ π τ p).symm ≪≫ a₀ ≪≫ (α_ π τ p)
    bigJFixed_domain_loop p pr act u (w ≫ t ≫ h) τ jp ja (τ ≫ p) (𝟙 _) (ρ_ _).symm
      (bigJFixed_section_loop (eqToIso us) (τ ≫ p) η) := by
  intro d a ep ea ha bp ba jp ja η
  have he := bigJFixed_fixing_equality π r l w v s t us ut e
  rw [bigJFixed_section_loop_eq]
  refine bigJFixed_fixing_specialize π r l w (eqToIso v) s t (eqToIso us) (eqToIso ut)
    (eqToIso e) he h i c pr act b z p u (τ ≫ p) (𝟙 _) (ρ_ _).symm η ?_
  have H := @((bigJFixed_normalized_loop_iff p pr act u (l ≫ h) (π ≫ τ) ep ea u₀ a₀).mp ha).2
  refine (@H B _ _ _ η).mpr ?_
  apply Iso.ext
  ext V x
  change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ cellAt a₀.hom V x ≫ 𝟙 _) =
    cellAt a₀.hom V x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Category.id_comp,Category.comp_id]

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_adjust

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- The universal loop specializes to the two actual fixing comparisons
used for character projectors on the fixed factor. -/
theorem bigJFixed_fixing_specialize {Q W U P Z M : SchPseudofunctor.{0}}
    (π : W ⟶ Q) (r : U ⟶ P) (l : W ⟶ U) (w : Q ⟶ P)
    (v : l ≫ r ≅ π ≫ w)
    (s : Q ⟶ W) (t : P ⟶ U) (us : s ≫ π ≅ 𝟙 Q) (ut : t ≫ r ≅ 𝟙 P)
    (e : s ≫ l ≅ w ≫ t)
    (he : ∀ V x, cellAt v.hom V (F(s,V).obj x) ≫ F(w,V).map (cellAt us.hom V x) =
      F(r,V).map (cellAt e.hom V x) ≫ cellAt ut.hom V (F(w,V).obj x))
    (h : U ⟶ Z) (i : P ⟶ M) {τ : Q ⟶ M} (c : w ≫ i ≅ τ)
    (pr act : Z ⟶ M) (b : r ≫ i ≅ h ≫ pr) (z : r ≫ i ≅ h ≫ act)
    {B D : SchPseudofunctor.{0}} (p : M ⟶ B) (u : pr ≫ p ≅ act ≫ p)
    (q : Q ⟶ D) (γ : D ⟶ B) (C : τ ≫ p ≅ q ≫ γ) (η : π ≫ q ≅ π ≫ q) :
    let d := (α_ l r i).symm ≪≫ whiskerRightIso v i ≪≫ (α_ π w i) ≪≫ whiskerLeftIso π c
    let a := (α_ t r i).symm ≪≫ whiskerRightIso ut i ≪≫ (λ_ i)
    let ep := (α_ l h pr) ≪≫ whiskerLeftIso l b.symm ≪≫ d
    let ea := (α_ l h act) ≪≫ whiskerLeftIso l z.symm ≪≫ d
    let CW := (α_ π τ p) ≪≫ whiskerLeftIso π C ≪≫ (α_ π q γ).symm
    bigJFixed_domain_loop p pr act u (l ≫ h) (π ≫ τ) ep ea (π ≫ q) γ CW η →
    let bp := (α_ t h pr) ≪≫ whiskerLeftIso t b.symm ≪≫ a
    let ba := (α_ t h act) ≪≫ whiskerLeftIso t z.symm ≪≫ a
    let jp := whiskerRightIso (Iso.refl (w ≫ t ≫ h)) pr ≪≫
      (α_ w (t ≫ h) pr) ≪≫ whiskerLeftIso w bp ≪≫ c
    let ja := whiskerRightIso (Iso.refl (w ≫ t ≫ h)) act ≪≫
      (α_ w (t ≫ h) act) ≪≫ whiskerLeftIso w ba ≪≫ c
    let g := (α_ s π q).symm ≪≫ whiskerRightIso us q ≪≫ (λ_ q)
    bigJFixed_domain_loop p pr act u (w ≫ t ≫ h) τ jp ja q γ C
      (g.symm ≪≫ whiskerLeftIso s η ≪≫ g) := by
  intro d a ep ea CW hη bp ba jp ja g
  let E := (α_ s l h).symm ≪≫ whiskerRightIso e h ≪≫ (α_ w t h)
  have hs := bigJFixed_domain_slice π s us p pr act u (l ≫ h) τ ep ea q γ C η hη
  refine bigJFixed_domain_adjust p pr act u _ τ _ _ q γ C _ hs E.symm jp ja ?_ ?_
  · have hp := bigJFixed_fixing_section π r l w v s t us ut e he h i c pr b
    change whiskerRightIso E pr ≪≫ jp = _ at hp
    rw [← hp]
    exact Iso.symm_self_id_assoc (whiskerRightIso E pr) jp
  · have ha := bigJFixed_fixing_section π r l w v s t us ut e he h i c act z
    change whiskerRightIso E act ≪≫ ja = _ at ha
    rw [← ha]
    exact Iso.symm_self_id_assoc (whiskerRightIso E act) ja

end HodgeAtoms.Stack

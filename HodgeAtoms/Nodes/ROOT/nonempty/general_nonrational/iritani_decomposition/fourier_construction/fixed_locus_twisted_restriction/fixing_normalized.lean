module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_direct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_unit_cell

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- A fixing comparison which is equality transport at the unit gives a
normalized domain loop on the family, in any gluing presentation. -/
theorem bigJFixed_fixing_normalized {M B Z Q U W : SchPseudofunctor.{0}}
    {p p' : M ⟶ B} (ψ : p ≅ p') {pr act : Z ⟶ M} (hi : act ≫ p' = pr ≫ p')
    (h : U ⟶ Z) {t : U ⟶ M} (b : t ≅ h ≫ pr) (z : t ≅ h ≫ act)
    (s : Q ⟶ U) {τ : Q ⟶ M} (v : s ≫ t ≅ τ) (w : W ⟶ Q)
    (test : ∀ V x, let y := F(s,V).obj (F(w,V).obj x)
      ∃ c, cellAt b.inv V y = eqToHom c ≫ cellAt z.inv V y) :
    let u := whiskerLeftIso pr ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso act ψ.symm
    let ep := (α_ s h pr) ≪≫ whiskerLeftIso s b.symm ≪≫ v
    let ea := (α_ s h act) ≪≫ whiskerLeftIso s z.symm ≪≫ v
    ∃ l : τ ≫ p ≅ τ ≫ p, whiskerLeftIso w l = Iso.refl _ ∧
      ∀ {D : SchPseudofunctor.{0}} (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q),
      bigJFixed_domain_loop p pr act u (s ≫ h) τ ep ea q γ c η ↔
        c ≪≫ whiskerRightIso η γ = l ≪≫ c := by
  intro u ep ea
  obtain ⟨l,hl⟩ := bigJFixed_domain_direct p pr act u (s ≫ h) τ ep ea
  refine ⟨l,?_,@hl⟩
  have h₀ := (hl (τ ≫ p) (𝟙 B) (ρ_ _).symm l).mpr (by
    apply Iso.ext
    ext V x
    change 𝟙 _ ≫ cellAt l.hom V x = cellAt l.hom V x ≫ 𝟙 _
    erw [Category.id_comp,Category.comp_id])
  apply (bigJFixed_domain_loop_unit p pr act u (s ≫ h) τ ep ea l h₀ w).mpr
  intro V x
  let x' := F(w,V).obj x
  let y := F(s,V).obj x'
  obtain ⟨c,hc⟩ := test V x
  apply bigJFixed_domain_unit_cell ψ hi V (F(h,V).obj y) _ _ c
  change 𝟙 _ ≫ cellAt b.inv V y ≫ cellAt v.hom V x' =
    eqToHom c ≫ 𝟙 _ ≫ cellAt z.inv V y ≫ cellAt v.hom V x'
  erw [Category.id_comp,Category.id_comp,hc,Category.assoc]

end HodgeAtoms.Stack

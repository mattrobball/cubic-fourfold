module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop.api

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Unit normalization can be checked before or after passing to the
direct domain loop. -/
theorem bigJFixed_domain_loop_unit {M B Z Q : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
    (η : τ ≫ p ≅ τ ≫ p)
    (h : bigJFixed_domain_loop p pr act u j τ ep ea (τ ≫ p) (𝟙 B) (ρ_ _).symm η)
    {W : SchPseudofunctor.{0}} (w : W ⟶ Q) :
    whiskerLeftIso w η = Iso.refl _ ↔
    ∀ V x, F(p,V).map (cellAt ep.hom V (F(w,V).obj x)) =
      cellAt u.hom V (F(j,V).obj (F(w,V).obj x)) ≫ F(p,V).map (cellAt ea.hom V (F(w,V).obj x)) := by
  have eq (V y) : F(p,V).map (cellAt ep.hom V y) ≫ cellAt η.hom V y =
      cellAt u.hom V (F(j,V).obj y) ≫ F(p,V).map (cellAt ea.hom V y) := by
    have hx := (bigJFixed_domain_loop_iff ..).mp h V y
    change F(p,V).map (cellAt ep.hom V y) ≫ 𝟙 _ ≫ cellAt η.hom V y =
      cellAt u.hom V (F(j,V).obj y) ≫ F(p,V).map (cellAt ea.hom V y) ≫ 𝟙 _ at hx
    erw [Category.id_comp,Category.comp_id] at hx
    exact hx
  constructor
  · intro hη V x
    have hy : cellAt η.hom V (F(w,V).obj x) = 𝟙 _ := congrArg (fun k => cellAt k.hom V x) hη
    have hx := eq V (F(w,V).obj x)
    erw [hy,Category.comp_id] at hx
    exact hx
  · intro hu
    apply Iso.ext
    ext V x
    let y := F(w,V).obj x
    change cellAt η.hom V y = 𝟙 _
    have hi : IsIso (cellAt ep.hom V y) :=
      ⟨cellAt ep.inv V y,congrArg (fun k => cellAt k V y) ep.hom_inv_id,
        congrArg (fun k => cellAt k V y) ep.inv_hom_id⟩
    apply (cancel_epi (F(p,V).map (cellAt ep.hom V y))).mp
    erw [eq,Category.comp_id]
    exact (hu V x).symm

end HodgeAtoms.Stack

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_direct

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- A loop trivial on the section induces a normalized loop of the stable map after forgetting the gluing presentation. -/
theorem bigJFixed_normalized_lift {M B Z Q D : SchPseudofunctor.{0}}
    (p : M ⟶ B) (pr act : Z ⟶ M) (u : pr ≫ p ≅ act ≫ p)
    (j : Q ⟶ Z) (τ : Q ⟶ M) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
    (q : Q ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q)
    (h : bigJFixed_domain_loop p pr act u j τ ep ea q γ c η)
    {W : SchPseudofunctor.{0}} (w : W ⟶ Q) (hw : whiskerLeftIso w η = Iso.refl _) :
    ∃ l : τ ≫ p ≅ τ ≫ p, bigJFixed_normalized_loop p pr act u j τ ep ea w l ∧
      c ≪≫ whiskerRightIso η γ = l ≪≫ c := by
  obtain ⟨l,hl⟩ := bigJFixed_domain_direct p pr act u j τ ep ea
  have hc := (hl q γ c η).mp h
  refine ⟨l,(bigJFixed_normalized_loop_iff ..).mpr ⟨?_,@hl⟩,hc⟩
  apply Iso.ext
  apply (cancel_mono (whiskerLeftIso w c).hom).mp
  ext V x
  let y := F(w,V).obj x
  have hy : cellAt η.hom V y = 𝟙 _ := congrArg (fun k => cellAt k.hom V x) hw
  have hh := congrArg (fun k => cellAt k.hom V y) hc
  change cellAt c.hom V y ≫ F(γ,V).map (cellAt η.hom V y) =
    cellAt l.hom V y ≫ cellAt c.hom V y at hh
  change cellAt l.hom V y ≫ cellAt c.hom V y = 𝟙 _ ≫ cellAt c.hom V y
  erw [hy,CategoryTheory.Functor.map_id,Category.comp_id] at hh
  erw [Category.id_comp]
  exact hh.symm

end HodgeAtoms.Stack

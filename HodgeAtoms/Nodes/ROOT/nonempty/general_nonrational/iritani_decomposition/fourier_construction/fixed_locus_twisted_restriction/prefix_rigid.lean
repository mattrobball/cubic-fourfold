module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_loop.api
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_cell_rigidity

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor


/-- The domain loop built by gluing is the loop of the prescribed ambient
fixing cell. It suffices to check its normalization along the unit. -/
theorem bigJFixed_prefix_rigid {k : Type} [Field k] {r : ℕ}
    {Q M : StackOver (Spec (CommRingCat.of k))}
    (hM : IsDeligneMumford M.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack M) :
    let T := splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
    let W := (groupSchemeActionProduct T.X Q).X
    ∀ (w : St Q.X ⟶ St W),
      w.vcomp (actFst (G := T.X) Q.toBase) = Q.toBase.vcomp (schemeStackMap (MonObj.one (X := T.X)).left) →
      w.vcomp (groupSchemeActionProjectionPseudofunctor T.X Q) =
        Pseudofunctor.StrongTrans.id (St Q.X) →
    ∀ {B Z D : SchPseudofunctor.{0}}
      (p : St M.X ⟶ B) (_hp : ∀ V, (F(p,V)).Faithful)
      (pr act : Z ⟶ St M.X) (u : pr ≫ p ≅ act ≫ p)
      (j : St W ⟶ Z) (τ : St W ⟶ St M.X) (ep : j ≫ pr ≅ τ) (ea : j ≫ act ≅ τ)
      (q : St W ⟶ D) (γ : D ⟶ B) (c : τ ≫ p ≅ q ≫ γ) (η : q ≅ q),
    (∀ V x, F(p,V).map (cellAt ep.hom V (F(w,V).obj x)) =
      cellAt u.hom V (F(j,V).obj (F(w,V).obj x)) ≫ F(p,V).map (cellAt ea.hom V (F(w,V).obj x))) →
    whiskerLeftIso w η = Iso.refl _ →
    (∃ ea' : j ≫ act ≅ τ, bigJFixed_domain_loop p pr act u j τ ep ea' q γ c η) →
    bigJFixed_domain_loop p pr act u j τ ep ea q γ c η := by
  intro T W w hw hw' B Z D p hp pr act u j τ ep ea q γ c η hu hη hx
  obtain ⟨ea',he⟩ := hx
  have ha : ea' = ea := by
    apply torus_cell_eq_of_section (Z := M) (toBase := Q.toBase) w hw hw' hM hSep
    apply Iso.ext
    ext V x
    let y := F(w,V).obj x
    change cellAt ea'.hom V y = cellAt ea.hom V y
    apply (hp V).map_injective
    have h := (bigJFixed_domain_loop_iff ..).mp he V y
    have hy : cellAt η.hom V y = 𝟙 _ := congrArg (fun k => cellAt k.hom V x) hη
    have hy' := hu V x
    change F(p,V).map (cellAt ep.hom V y) =
      cellAt u.hom V (F(j,V).obj y) ≫ F(p,V).map (cellAt ea.hom V y) at hy'
    erw [hy,CategoryTheory.Functor.map_id,Category.comp_id,hy',Category.assoc] at h
    have hi : IsIso (cellAt c.hom V y) :=
      ⟨cellAt c.inv V y,congrArg (fun k => cellAt k V y) c.hom_inv_id,
        congrArg (fun k => cellAt k V y) c.inv_hom_id⟩
    have hj : IsIso (cellAt u.hom V (F(j,V).obj y)) :=
      ⟨cellAt u.inv V (F(j,V).obj y),congrArg (fun k => cellAt k V (F(j,V).obj y)) u.hom_inv_id,
        congrArg (fun k => cellAt k V (F(j,V).obj y)) u.inv_hom_id⟩
    apply (cancel_mono (cellAt c.hom V y)).mp
    apply (cancel_epi (cellAt u.hom V (F(j,V).obj y))).mp
    exact h.symm
  rwa [← ha]

end HodgeAtoms.Stack

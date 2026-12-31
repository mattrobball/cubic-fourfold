module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.flat_proper_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_swap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open scoped Pseudofunctor.StrongTrans
open Stack

/-- Iterated pullback of any invertible étale module agrees with pullback
along the composite. -/
@[blueprint "HodgeAtoms.trrLine_comp"]
theorem trrLine_comp {K : Type} [Field K]
    {S P X : StackOver (Spec (CommRingCat.of K))}
    (hS : IsSeparatedDMFiniteType S) (hP : IsSeparatedDMFiniteType P)
    (hX : IsSeparatedDMFiniteType X)
    (p : StackInGroupoids.Hom S.X P.X) (x : StackInGroupoids.Hom P.X X.X)
    (q : StackInGroupoids.Hom S.X X.X)
    (σ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (p.vcomp x) q))
    (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L] :
    Nonempty (rationalSectionPullbackTarget p hS.1 hP.1
        (rationalSectionPullbackTarget x hP.1 hX.1 L) ≅
      rationalSectionPullbackTarget q hS.1 hX.1 L) := by
  let h := stackFiniteLocallyFree_ofEtale_rank_one hX.1 L
  let e := Classical.choice h.choose_spec.2
  have u := rationalSectionPullbackTarget_pullback_comp_iso hS hP hX
    p x q σ h.choose
  let a := rationalSectionPullbackTarget_mapIso x hP.1 hX.1 e.symm
  let b := rationalSectionPullbackTarget_mapIso p hS.1 hP.1 a
  let c := rationalSectionPullbackTarget_mapIso q hS.1 hX.1 e
  have paste {A B C D : SheafOfModules.{1} (structureSheaf S.X.toSchPseudofunctor)}
      (i : A ≅ B) (j : Nonempty (B ≅ C)) (k : C ≅ D) : Nonempty (A ≅ D) :=
    ⟨i ≪≫ Classical.choice j ≪≫ k⟩
  exact paste b u c

/-- Transport a chosen presentation of a pulled back line along a commuting triangle. -/
@[blueprint "HodgeAtoms.trrLine_triangle"]
theorem trrLine_triangle {K : Type} [Field K]
    {S P X : StackOver (Spec (CommRingCat.of K))}
    (hS : IsSeparatedDMFiniteType S) (hP : IsSeparatedDMFiniteType P)
    (hX : IsSeparatedDMFiniteType X)
    (p : StackOver.Hom S P) (x : StackOver.Hom P X) (q : StackOver.Hom S X)
    (σ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (p.left.vcomp x.left) q.left))
    (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L]
    (N : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
    (iso : N ≅ rationalSectionPullbackTarget x.left hP.1 hX.1 L) :
    Nonempty (rationalSectionPullbackTarget p.left hS.1 hP.1 N ≅
      rationalSectionPullbackTarget q.left hS.1 hX.1 L) := by
  have cmp := @trrLine_comp K _ S P X hS hP hX p.left x.left q.left σ L hL
  let u := rationalSectionPullbackTarget_mapIso p.left hS.1 hP.1 iso
  exact ⟨u ≪≫ Classical.choice cmp⟩

/-- Capping the exterior product by a line from the first projection
acts on the first factor. -/
@[blueprint "HodgeAtoms.trrProduct_cap_left"]
theorem trrProduct_cap_left {K : Type} [Field K]
    {X Y P : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (prod : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (L : SheafOfModules.{1} (structureSheaf X.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor) L]
    (N : SheafOfModules.{1} (structureSheaf P.X.toSchPseudofunctor))
    [hN : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf P.X.toSchPseudofunctor) N]
    (iso : N ≅ rationalSectionPullbackTarget x.left hP.1 hX.1 L)
    (a b : ℤ) (α : rationalChowGroup X.X a) (β : rationalChowGroup Y.X b) :
    rationalChowReindex (show a + b - 1 = a - 1 + b by omega)
      (firstChernChowOperation P hP N (a+b)
        ((bigJFixed_chow_product hX hY hP x y prod a b).exists.choose α β)) =
    (bigJFixed_chow_product hX hY hP x y prod (a-1) b).exists.choose
      (firstChernChowOperation X hX L a α) β := by
  let F := (bigJFixed_chow_product hX hY hP x y prod a b).exists
  let G := (bigJFixed_chow_product hX hY hP x y prod (a-1) b).exists
  let c := firstChernChowOperation P hP N (a+b)
  let d := firstChernChowOperation X hX L a
  let w : a + b - 1 = a - 1 + b := by omega
  suffices h : (rationalChowReindex w).comp (c.comp (F.choose α)) = G.choose (d α) from
    LinearMap.congr_fun h β
  apply rationalChowGroup_linearMap_ext hY b
  intro J
  rw [← closedSubstackFundamentalChowClass_eq_quotient_single hY J.1 b J.2]
  obtain ⟨_, _, hS, hs, hg, hd, _⟩ :=
    bigJFixed_product_generator hY hP y x (isTwoCartesian_swap prod) J.1 b J.2
  have e := LinearMap.congr_fun (F.choose_spec.2 J.1 J.2 hS hs hg hd) α
  have e' := LinearMap.congr_fun (G.choose_spec.2 J.1 J.2 hS hs hg hd) (d α)
  simp only [LinearMap.flip_apply, LinearMap.comp_apply] at e e' ⊢
  rw [e, e']
  let r := StackOver.twoFibreProductFst y (J.1.W.inclusionOver Y)
  let S := StackOver.twoFibreProduct y (J.1.W.inclusionOver Y)
  let g : StackOver.Hom S X := show S.toOver ⟶ X.toOver from r ≫ x
  have cmp := @trrLine_triangle K _ S P X hS hP hX r x g
    ⟨@Iso.refl _ Pseudofunctor.StrongTrans.homCategory _⟩ L hL N iso
  exact trrFlatProper_cap hX hS hP g hg _ hd r hs L N cmp
    (by have := J.2.2; omega) (by have := J.2.2; omega) w α

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_paste_chart
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- A terminal polynomial bundle chart restricts to a terminal chart of the
zero section. Its projection retracts this arrow and all coordinates vanish. -/
theorem coneSpecialization_firstZero {M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {d : ℕ} {L : StackFiniteLocallyFreeModule M}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM d L)
    {U P : Scheme.{0}} [IsAffine U] [IsAffine P]
    (t : StackInGroupoids.Hom (schemeStack U) M)
    (τ : StackInGroupoids.Hom (schemeStack P) D.total)
    (k : (map D.proj).obj (schemePointObject τ) ⟶ schemePointObject t)
    (hk : Nonempty (IsTerminal (CostructuredArrow.mk k)))
    {σ : Type} [Fintype σ] (b : σ → L.carrier.val.obj (op (schemePointObject t)))
    (r : σ → Γ(P, ⊤)) :
    let u := schemePointObject t
    let e := (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
    let x := (map D.proj).obj ((map D.zero).obj u)
    ∀ (_ : ∀ a : x ⟶ u, Function.Injective (fun v : σ → Γ(U, ⊤) =>
        ∑ i, v i • (show L.carrier.val.obj (op x) from L.carrier.val.map a.op (b i))))
      (_ : ∀ γ : x ⟶ (map D.proj).obj (schemePointObject τ),
        L.carrier.val.map γ.op (D.universal.1 (op (schemePointObject τ))) =
          -(∑ i, γ.base.appTop (r i) •
            (show L.carrier.val.obj (op x) from L.carrier.val.map (γ ≫ k).op (b i)))),
      ∃ c : (map D.zero).obj u ⟶ schemePointObject τ,
        AlgebraicGeometry.IsClosedImmersion (show U ⟶ P from c.base) ∧
        Nonempty (IsTerminal (CostructuredArrow.mk c)) ∧
        (eqToHom (Functor.congr_obj e u).symm ≫ (map D.proj).map c) ≫ k = 𝟙 u ∧
        c.base ≫ k.base = 𝟙 U ∧ ∀ i, c.base.appTop (r i) = 0 := by
  intro u e x inj ev
  let χ := eqToIso e
  obtain ⟨c,hc,_⟩ := (terminal_arrow_iff k).mp hk ((map D.zero).obj u) (χ.hom.app u)
  have hb : c.base ≫ k.base = 𝟙 U := by
    refine (congrArg (fun m => m.base) hc).trans ?_
    have aux {l m : M.toSchPseudofunctor.CoGrothendieck} (h : l = m) :
        (eqToHom h).base = eqToHom (congrArg (fun k => k.base) h) := by subst h; rfl
    change ((eqToHom e).app u).base = _
    rw [CategoryTheory.eqToHom_app,aux]
    rfl
  have : IsSeparated (show P ⟶ U from k.base) := by infer_instance
  refine ⟨c,Scheme.Hom.isClosedImmersion_of_comp_eq_id c.base hb,?_,?_,hb,?_⟩
  · apply (terminal_arrow_iff c).mpr
    intro y γ
    have test (f : y ⟶ u) : (map D.zero).map f ≫ c = γ ↔
        f = χ.inv.app y ≫ (map D.proj).map γ ≫ k := by
      rw [← cancel_epi (χ.hom.app y), Iso.hom_inv_id_app_assoc]
      have hn : χ.hom.app y ≫ f =
          (map D.proj).map ((map D.zero).map f) ≫ χ.hom.app u := (χ.hom.naturality f).symm
      rw [hn, ← hc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
      exact ⟨fun eq => by rw [eq], fun eq =>
        ((terminal_arrow_iff k).mp hk ((map D.zero).obj y) ((map D.proj).map γ ≫ k)).unique eq rfl⟩
    exact (existsUnique_congr test).mpr ⟨_,rfl,fun _ h => h⟩
  · rw [Category.assoc,hc]
    exact (congrArg (· ≫ χ.hom.app u) (CategoryTheory.eqToHom_app e.symm u).symm).trans
      (χ.inv_hom_id_app u)
  · let γ := (map D.proj).map c
    have he := ev γ
    have h : (fun i => c.base.appTop (r i)) = fun _ => (0 : Γ(U, ⊤)) := by
      apply inj (γ ≫ k)
      apply neg_injective
      refine he.symm.trans ((D.universal.2 c.op).trans ?_)
      rw [D.zero_universal]
      simp
    exact congrFun h
end HodgeAtoms.Stack

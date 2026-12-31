module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- The terminal arrow of a zero-section chart may be normalized to retract
a specified projection arrow whose base retracts the chart immersion. -/
theorem coneSpecialization_zeroRetract {M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule M}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
    {R P : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack P) D.total)
    (a : StackInGroupoids.Hom (schemeStack R) M) (s : R ⟶ P)
    (cart : IsTwoCartesian a (schemeStackMap s) D.zero t)
    (x : M.toSchPseudofunctor.CoGrothendieck)
    (b : (map D.proj).obj (schemePointObject t) ⟶ x)
    (u : x.base ≅ R) (hu : u.hom ≫ s ≫ b.base = 𝟙 x.base) :
    let e := (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
    ∃ c : (map D.zero).obj x ⟶ schemePointObject t, c.base = u.hom ≫ s ∧
      Nonempty (IsTerminal (CostructuredArrow.mk c)) ∧
      (eqToHom (Functor.congr_obj e x).symm ≫ (map D.proj).map c) ≫ b = 𝟙 x := by
  intro e
  obtain ⟨c,hc,ht⟩ := cart.exists_terminal_arrow
  let y := schemePointObject a
  let E := eqToIso e.symm
  let d : y ⟶ x := E.hom.app y ≫ (map D.proj).map c ≫ b
  have eb : (E.hom.app y).base = 𝟙 y.base := by
    have aux {l m : M.toSchPseudofunctor.CoGrothendieck} (h : l = m) :
        (eqToHom h).base = eqToHom (congrArg (fun k => k.base) h) := by subst h; rfl
    change ((eqToHom e.symm).app y).base = _
    rw [CategoryTheory.eqToHom_app, aux]
    rfl
  have db : u.hom ≫ d.base = 𝟙 x.base := by
    change u.hom ≫ (E.hom.app y).base ≫ c.base ≫ b.base = _
    erw [eb, Category.id_comp, hc]
    exact hu
  obtain ⟨l,hl,hd⟩ := StackBigFlatSite.factor_over _ M.isGroupoid (𝟙 x) d u.hom db
  let k := (map D.zero).map l ≫ c
  have hk : k.base = u.hom ≫ s := by
    change l.base ≫ c.base = _
    rw [hl, hc]
  have : Mono (show x.base ⟶ (schemePointObject t).base from k.base) := by
    have h : k.base ≫ b.base = 𝟙 x.base := by rw [hk,Category.assoc,hu]
    exact mono_of_mono_fac (show k.base ≫ b.base = 𝟙 x.base from h)
  refine ⟨k,hk, terminal_arrow_of_base_eq c ht k u.symm ?_, ?_⟩
  · rw [hc,hk,Iso.symm_hom,Iso.inv_hom_id_assoc]
  · have hx : E.hom.app x = eqToHom (Functor.congr_obj e x).symm :=
      CategoryTheory.eqToHom_app e.symm x
    rw [← hx]
    unfold k
    rw [Functor.map_comp, Category.assoc, Category.assoc, ← Category.assoc (E.hom.app x)]
    have hn : E.hom.app x ≫ (map D.proj).map ((map D.zero).map l) = l ≫ E.hom.app y :=
      (E.hom.naturality l).symm
    rw [hn, Category.assoc]
    exact hd
end HodgeAtoms.Stack

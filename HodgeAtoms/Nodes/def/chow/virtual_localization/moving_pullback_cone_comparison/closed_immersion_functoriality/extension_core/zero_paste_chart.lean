module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- Pasting a closed chart with a zero-section chart preserves terminality.
The given projection retraction recovers the original chart arrow. -/
theorem coneSpecialization_zeroPasteChart {F M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule M}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
    {w : StackInGroupoids.Hom F M} {z : StackInGroupoids.Hom F D.total}
    (hz : z = w.vcomp D.zero) (B : ClosedBaseChangeChart w)
    {P : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack P) D.total)
    (c : (map D.zero).obj (schemePointObject B.t) ⟶ schemePointObject t)
    (hc : AlgebraicGeometry.IsClosedImmersion (show B.T ⟶ P from c.base))
    (ht : Nonempty (IsTerminal (CostructuredArrow.mk c)))
    (b : (map D.proj).obj (schemePointObject t) ⟶ schemePointObject B.t)
    (hb : (eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) (schemePointObject B.t)).symm ≫
        (map D.proj).map c) ≫ b = 𝟙 _) :
    let e : map z = map w ⋙ map D.zero :=
      (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w D.zero)
    ∃ d : (map z).obj B.u ⟶ schemePointObject t,
      let m := eqToHom (Functor.congr_obj e B.u).symm ≫ d
      let n := eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) ((map w).obj B.u)).symm ≫
        (map D.proj).map m
      AlgebraicGeometry.IsClosedImmersion (show B.u.base ⟶ P from d.base) ∧
      Nonempty (IsTerminal (CostructuredArrow.mk d)) ∧
      d.base = B.immersion ≫ c.base ∧
      (map D.zero).map B.arrow ≫ c = m ∧ n ≫ b = B.arrow := by
  subst z
  intro e
  let d := (map D.zero).map B.arrow ≫ c
  refine ⟨d, ?_⟩
  have hbase : (show B.u.base ⟶ P from d.base) = B.immersion ≫ c.base := rfl
  have hi : AlgebraicGeometry.IsClosedImmersion (show B.u.base ⟶ P from d.base) := by
    rw [hbase]
    infer_instance
  refine ⟨hi, ?_, hbase, (Category.id_comp d).symm, ?_⟩
  · apply (@terminal_arrow_iff F D.total (w.vcomp D.zero) B.u (schemePointObject t) d).mpr
    intro x γ
    obtain ⟨l,hl,ul⟩ := (@terminal_arrow_iff M D.total D.zero (schemePointObject B.t)
      (schemePointObject t) c).mp ht ((map w).obj x) γ
    obtain ⟨k,hk,uk⟩ := (@terminal_arrow_iff F M w B.u (schemePointObject B.t)
      B.arrow).mp B.cartesian x l
    have fac (j : x ⟶ B.u) :
        (map (w.vcomp D.zero)).map j ≫ d =
        (map D.zero).map ((map w).map j ≫ B.arrow) ≫ c := by
      have hj := Functor.congr_hom e j
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.comp_map] at hj
      dsimp only [d]
      rw [hj, Functor.map_comp, Category.assoc]
    refine ⟨k, (fac k).trans ((congrArg (fun a => (map D.zero).map a ≫ c) hk).trans hl),
      fun j hj => uk j (ul _ ?_)⟩
    exact (fac j).symm.trans hj
  · let E : map D.zero ⋙ map D.proj = 𝟭 _ :=
      (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
    have nat := (eqToHom E.symm).naturality B.arrow
    simp only [eqToHom_app, Functor.id_map, Functor.comp_map] at nat
    change (eqToHom (Functor.congr_obj E ((map w).obj B.u)).symm ≫
      (map D.proj).map (𝟙 _ ≫ d)) ≫ b = B.arrow
    rw [Category.id_comp]
    dsimp only [d]
    rw [Functor.map_comp, ← Category.assoc, ← nat, Category.assoc, Category.assoc, ← Category.assoc _ _ b,
      hb, Category.comp_id]

end HodgeAtoms

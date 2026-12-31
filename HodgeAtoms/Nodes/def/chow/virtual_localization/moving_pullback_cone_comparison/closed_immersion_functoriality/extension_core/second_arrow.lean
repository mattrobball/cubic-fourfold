module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.terminal_tower
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map map_comp_eq)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The chart arrow on the second axis and its underlying section restriction
have the same scheme map. The restriction follows the marked projection. -/
theorem coneSpecialization_secondArrow {D I V W X : StackInGroupoids.{0}}
    (i : StackInGroupoids.Hom D I) (A : StackInGroupoids.Hom I V)
    (he : IsClosedImmersion (i.vcomp A))
    (p : StackInGroupoids.Hom V X) (q : StackInGroupoids.Hom I W)
    (z : StackInGroupoids.Hom D W) (g : StackInGroupoids.Hom W X)
    (hp : A.vcomp p = q.vcomp g) (χ : map (i.vcomp q) ≅ map z)
    {C Q : Scheme.{0}} (c : StackInGroupoids.Hom (schemeStack C) D)
    (τ : StackInGroupoids.Hom (schemeStack Q) V)
    {u : X.toSchPseudofunctor.CoGrothendieck} {w : W.toSchPseudofunctor.CoGrothendieck}
    (n : (map z).obj (schemePointObject c) ⟶ w)
    (hn : Nonempty (IsTerminal (CostructuredArrow.mk n)))
    (l : (map g).obj w ⟶ u) (hl : Nonempty (IsTerminal (CostructuredArrow.mk l)))
    (k : (map p).obj (schemePointObject τ) ⟶ u)
    (hk : Nonempty (IsTerminal (CostructuredArrow.mk k))) :
    let y := schemePointObject c
    let t := (map p).obj ((map A).obj ((map i).obj y))
    let v := (map q).obj ((map i).obj y)
    ∀ (_ : (χ.inv.app y).base = 𝟙 _),
    ∃ (h : t = (map g).obj v) (a : (map (i.vcomp A)).obj y ⟶ schemePointObject τ),
      IsTwoCartesian c (schemeStackMap (show C ⟶ Q from a.base)) (i.vcomp A) τ ∧
      let ρ := (map g).map (χ.inv.app y) ≫ eqToHom h.symm
      let γ := ρ ≫ (map p).map a
      γ.base = a.base ∧ γ ≫ k = (map g).map n ≫ l := by
  intro y t v hb
  have H : map ((i.vcomp A).vcomp p) = map (i.vcomp q) ⋙ map g := by
    rw [strongTrans_vcomp_assoc, hp, ← strongTrans_vcomp_assoc]
    exact map_comp_eq _ _
  let ψ := eqToIso H ≪≫ Functor.isoWhiskerRight χ (map g) ≪≫ (eqToIso (map_comp_eq z g)).symm
  obtain ⟨a, ha, _, cart⟩ := coneSpecialization_terminalTower (i.vcomp A) he p z g ψ c τ n hn l hl k hk
  let h : t = (map g).obj v := Functor.congr_obj H y
  have hinv : ψ.inv.app y = (map g).map (χ.inv.app y) ≫ eqToHom h.symm := by
    simp only [ψ, Iso.trans_inv, Iso.symm_inv, eqToIso.hom, eqToIso.inv, NatTrans.comp_app,
      eqToHom_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app]
    rw [Category.assoc]
    exact Category.id_comp ((map g).map (χ.inv.app y) ≫ eqToHom h.symm)
  have Hbase {x x' : X.toSchPseudofunctor.CoGrothendieck} (e : x = x') :
      (eqToHom e).base = eqToHom (congrArg (fun y => y.base) e) := by subst e; rfl
  have hv : (ψ.inv.app y).base = 𝟙 _ := by
    rw [hinv, Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, Hbase,
      Pseudofunctor.CoGrothendieck.map_map_base, hb]
    exact Category.id_comp _
  refine ⟨h,a,cart,?_⟩
  intro ρ γ
  have er : ρ = ψ.inv.app y := hinv.symm
  dsimp only [γ]
  rw [er]
  constructor
  · exact (congrArg (· ≫ a.base) hv).trans (Category.id_comp _)
  · rw [Category.assoc, ha, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack

module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_pair
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option quotPrecheck false
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" G "," M "]" => groupSchemeActionProjectionPseudofunctor G M

local notation "as₀" => Pseudofunctor.StrongTrans.associator
local notation "wl" => Bicategory.whiskerLeftIso (B := SchPseudofunctor)
local notation "wr" => Bicategory.whiskerRightIso (B := SchPseudofunctor)
local notation "atV(" e "," V ")" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e V)

/-- Lift the comparison of the two marked paths to the universal curve.
The second projection is the prescribed identity of curve coordinates. -/
theorem bigJFixed_curve_translate {M B C Y T W Z : StackInGroupoids.{u}}
    (g : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (a b : T.toSchPseudofunctor ⟶ M.toSchPseudofunctor) (c : Cell[T,B;b.vcomp g,a.vcomp g])
    (m : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (u : W.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (ζ : Cell[Z,T;i.vcomp m,r.vcomp j])
    (ep : Cell[W,M;j.vcomp b,u]) (ea : Cell[W,M;j.vcomp a,u])
    (hc : (as₀ j b g).inv ≫ ep.hom ▷ g = j ◁ c.hom ≫ (as₀ j a g).inv ≫ ea.hom ▷ g) :
    let X := twoFibreProductStack g q
    let π : X.toSchPseudofunctor ⟶ M.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst g q
    let ρ : X.toSchPseudofunctor ⟶ C.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd g q
    let t := TauCeti.Stack.twoFiberProduct.iso.{u+1,u} g q
    ∀ (k l : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (d : Cell[Y,C;k.vcomp ρ,l.vcomp ρ])
      (α : Cell[Y,M;k.vcomp π,m.vcomp a]) (β : Cell[Y,M;l.vcomp π,m.vcomp b]),
      (∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : Y.toSchPseudofunctor.obj V),
        (g.app V).toFunctor.map (cellAt α.hom V z) ≫ cellAt c.inv V ((m.app V).toFunctor.obj z) ≫
          (g.app V).toFunctor.map (cellAt β.inv V z) ≫ cellAt t.hom V ((l.app V).toFunctor.obj z) =
        cellAt t.hom V ((k.app V).toFunctor.obj z) ≫ (q.app V).toFunctor.map (cellAt d.hom V z)) →
      let A := (as₀ i k π ≪≫ wl i α ≪≫ (as₀ i m a).symm ≪≫ wr ζ a ≪≫ as₀ r j a) ≪≫ wl r ea
      let P := (as₀ i l π ≪≫ wl i β ≪≫ (as₀ i m b).symm ≪≫ wr ζ b ≪≫ as₀ r j b) ≪≫ wl r ep
      ∃ e : Cell[Z,X;i.vcomp k,i.vcomp l],
        e.hom ▷ π ≫ P.hom = A.hom ∧
        e.hom ▷ ρ = (as₀ i k ρ).hom ≫ i ◁ d.hom ≫ (as₀ i l ρ).inv := by
  intro X π ρ t k l d α β ht A P
  let E := A ≪≫ P.symm
  let D := as₀ i k ρ ≪≫ wl i d ≪≫ (as₀ i l ρ).symm
  have hE : E.hom ≫ P.hom = A.hom := by
    rw [show E.hom = A.hom ≫ P.inv from rfl,Category.assoc,P.inv_hom_id,Category.comp_id]
  have he (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj V) :
      (g.app V).toFunctor.map (cellAt E.hom V x) ≫ cellAt t.hom V (((i.vcomp l).app V).toFunctor.obj x) =
        cellAt t.hom V (((i.vcomp k).app V).toFunctor.obj x) ≫ (q.app V).toFunctor.map (cellAt D.hom V x) := by
    let z := (i.app V).toFunctor.obj x
    have h₃ := bigJFixed_curve_projection g π a b c m i j r u ζ ep ea hc k l α β V x
    have hD : cellAt D.hom V x = cellAt d.hom V z := by
      change 𝟙 _ ≫ cellAt d.hom V z ≫ 𝟙 _ = _
      rw [Category.id_comp,Category.comp_id]
    rw [hD]
    refine (congrArg (fun v => v ≫ cellAt t.hom V ((l.app V).toFunctor.obj z)) h₃).trans ?_
    erw [Category.assoc,Category.assoc]
    exact ht V z
  obtain ⟨e,he₁,he₂⟩ := bigJFixed_curve_pair (Z := Z) g q (i.vcomp k) (i.vcomp l) E D he
  exact ⟨e,(congrArg (fun x => x ≫ P.hom) he₁).trans hE,he₂⟩

end HodgeAtoms

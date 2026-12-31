module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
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

/-- Components of a strictly commuting cell and its inverse are the
transports of the point along the given equality of functors. -/
theorem bigJFixed_curve_cast {A B : SchPseudofunctor.{u}} {f g : A ⟶ B} (α : f ≅ g)
    (e : f = g) (he : α = eqToIso e) (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : A.obj V) :
    cellAt α.hom V z = eqToHom (congrArg (fun t => (t.app V).toFunctor.obj z) e) ∧
    cellAt α.inv V z = eqToHom (congrArg (fun t => (t.app V).toFunctor.obj z) e.symm) := by
  subst α g
  exact ⟨rfl,rfl⟩

/-- The structure cell of an action on the universal curve, transported by
its two projection squares and the chosen strict comparison on the base. -/
theorem bigJFixed_curve_action_cell {M B C Y T : StackInGroupoids.{u}}
    {g p : StackInGroupoids.Hom M B} {q : StackInGroupoids.Hom C B}
    (ψ : Cell[M,B;g,p]) (a b : StackInGroupoids.Hom T M) (hi : a.vcomp p = b.vcomp p)
    (m : StackInGroupoids.Hom Y T) :
    let X := twoFibreProductStack g q
    let π : StackInGroupoids.Hom X M := TauCeti.Stack.twoFiberProduct.fst g q
    let ρ : StackInGroupoids.Hom X C := TauCeti.Stack.twoFiberProduct.snd g q
    let c : Cell[T,B;b.vcomp g,a.vcomp g] :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b ψ ≪≫
        eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a ψ.symm
    ∀ (k l : StackInGroupoids.Hom Y X)
      (ha : k.vcomp π = m.vcomp a) (hb : m.vcomp b = l.vcomp π) (hd : k.vcomp ρ = l.vcomp ρ)
      (α : Cell[Y,M;k.vcomp π,m.vcomp a]) (β : Cell[Y,M;l.vcomp π,m.vcomp b]),
      α = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor) (G := M.toSchPseudofunctor)) _ _ ha → β = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor) (G := M.toSchPseudofunctor)) _ _ hb.symm →
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : Y.toSchPseudofunctor.obj V),
      let y := (m.app V).toFunctor.obj z
      let t := TauCeti.Stack.twoFiberProduct.iso.{u+1,u} g q
      let x := (k.app V).toFunctor.obj z
      let w := (l.app V).toFunctor.obj z
      ∀ (h₁ : x.fst = (a.app V).toFunctor.obj y) (h₂ : x.snd = w.snd)
        (h₃ : (p.app V).toFunctor.obj ((a.app V).toFunctor.obj y) = (p.app V).toFunctor.obj w.fst),
      eqToHom (congrArg (g.app V).toFunctor.obj h₁.symm) ≫ x.iso.hom ≫
        eqToHom (congrArg (q.app V).toFunctor.obj h₂) =
        cellAt ψ.hom V ((a.app V).toFunctor.obj y) ≫ eqToHom h₃ ≫ cellAt ψ.inv V w.fst ≫ w.iso.hom →
      let d : Cell[Y,C;k.vcomp ρ,l.vcomp ρ] := eqToIso hd
      (g.app V).toFunctor.map (cellAt α.hom V z) ≫ cellAt c.inv V y ≫
        (g.app V).toFunctor.map (cellAt β.inv V z) ≫ cellAt t.hom V w =
      cellAt t.hom V x ≫ (q.app V).toFunctor.map (cellAt d.hom V z) := by
  intro X π ρ c k l ha hb hd α β hα hβ V z y t x w h₁ h₂ h₃ h d
  have hm := congrArg (fun f => (f.app V).toFunctor.obj y) hi
  have hn := congrArg (fun f => (f.app V).toFunctor.obj z) hb
  refine bigJFixed_curve_transport_point (g.app V).toFunctor (p.app V).toFunctor (q.app V).toFunctor
    (fun x => cellAt ψ.hom V x) (fun x => cellAt ψ.inv V x) h₁ hn h₂ hm h₃ _ _ h
    (cellAt α.hom V z) (cellAt β.inv V z) (cellAt d.hom V z) (cellAt c.inv V y)
    (bigJFixed_curve_cast α ha hα V z).1 (bigJFixed_curve_cast β hb.symm hβ V z).2
    (bigJFixed_curve_cast d hd rfl V z).1 ?_
  change (_ ≫ cellAt (eqToHom hi) V y) ≫ _ = _
  rw [Category.assoc, show cellAt (eqToHom hi) V y = eqToHom hm from eqToHom_strongTrans_app hi V y]
  rfl

end HodgeAtoms

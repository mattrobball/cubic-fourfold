module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_translate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace.paste.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.invariant_trace.action.api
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

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The structure cell of an action on the universal curve, transported by
its two projection squares and the chosen strict comparison on the base. -/
theorem bigJFixed_curve_at_point {M B C Y T : StackInGroupoids.{u}}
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
      ∀ (w : X.toSchPseudofunctor.obj V) (_ : (l.app V).toFunctor.obj z = w) (h₁ : x.fst = (a.app V).toFunctor.obj y) (h₂ : x.snd = w.snd)
        (h₃ : (p.app V).toFunctor.obj ((a.app V).toFunctor.obj y) = (p.app V).toFunctor.obj w.fst),
      eqToHom (congrArg (fun a => (g.app V).toFunctor.obj a) h₁.symm) ≫ x.iso.hom ≫
        eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c) h₂) =
        (ψ.hom.as.app V).toNatTrans.app ((a.app V).toFunctor.obj y) ≫ eqToHom h₃ ≫ (ψ.inv.as.app V).toNatTrans.app w.fst ≫ w.iso.hom →
      let d : Cell[Y,C;k.vcomp ρ,l.vcomp ρ] := eqToIso hd
      (g.app V).toFunctor.map (cellAt α.hom V z) ≫ cellAt c.inv V y ≫
        (g.app V).toFunctor.map (cellAt β.inv V z) ≫ cellAt t.hom V ((l.app V).toFunctor.obj z) =
      cellAt t.hom V x ≫ (q.app V).toFunctor.map (cellAt d.hom V z) := by
  intro X π ρ c k l ha hb hd α β hα hβ V z y t x w hw
  subst w
  exact bigJFixed_curve_action_cell (M := M) (B := B) (C := C) (Y := Y) (T := T)
    (q := q) ψ a b hi m k l ha hb hd α β hα hβ V z

/-- Compute the structural comparison simultaneously at every point
using the specified representative of the curve projection. -/
theorem bigJFixed_marked_structure_cell {M B C Y T : StackInGroupoids.{u}}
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
      (w : ∀ V, Y.toSchPseudofunctor.obj V → X.toSchPseudofunctor.obj V)
      (_ : ∀ V z, (l.app V).toFunctor.obj z = w V z)
      (h₁ : ∀ V z, ((k.app V).toFunctor.obj z).fst = (a.app V).toFunctor.obj ((m.app V).toFunctor.obj z))
      (h₂ : ∀ V z, ((k.app V).toFunctor.obj z).snd = (w V z).snd)
      (_ : ∀ V z,
                  let x := (k.app V).toFunctor.obj z
                  let y := (m.app V).toFunctor.obj z
                  ∃ h₃ : (p.app V).toFunctor.obj ((a.app V).toFunctor.obj y) = (p.app V).toFunctor.obj (w V z).fst,
                    eqToHom (congrArg (fun a => (g.app V).toFunctor.obj a) (h₁ V z).symm) ≫ x.iso.hom ≫
                      eqToHom (congrArg (fun c => (q.app V).toFunctor.obj c) (h₂ V z)) =
                    (ψ.hom.as.app V).toNatTrans.app ((a.app V).toFunctor.obj y) ≫ eqToHom h₃ ≫
                      (ψ.inv.as.app V).toNatTrans.app (w V z).fst ≫ (w V z).iso.hom)
      (α : Cell[Y,M;k.vcomp π,m.vcomp a]) (β : Cell[Y,M;l.vcomp π,m.vcomp b]),
      α = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor) (G := M.toSchPseudofunctor)) _ _ ha → β = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := Y.toSchPseudofunctor) (G := M.toSchPseudofunctor)) _ _ hb.symm →
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (z : Y.toSchPseudofunctor.obj V),
      let y := (m.app V).toFunctor.obj z
      let t := TauCeti.Stack.twoFiberProduct.iso.{u+1,u} g q
      let x := (k.app V).toFunctor.obj z
      let d : Cell[Y,C;k.vcomp ρ,l.vcomp ρ] := eqToIso hd
      (g.app V).toFunctor.map (cellAt α.hom V z) ≫ cellAt c.inv V y ≫
        (g.app V).toFunctor.map (cellAt β.inv V z) ≫ cellAt t.hom V ((l.app V).toFunctor.obj z) =
      cellAt t.hom V x ≫ (q.app V).toFunctor.map (cellAt d.hom V z) := by
  intro X π ρ c k l ha hb hd w hw h₁ h₂ h₃ α β hα hβ V z
  obtain ⟨e,he⟩ := h₃ V z
  exact bigJFixed_curve_at_point (M := M) (B := B) (C := C) (Y := Y) (T := T)
    (q := q) ψ a b hi m k l ha hb hd α β hα hβ V z (w V z) (hw V z) (h₁ V z) (h₂ V z) e he

end HodgeAtoms

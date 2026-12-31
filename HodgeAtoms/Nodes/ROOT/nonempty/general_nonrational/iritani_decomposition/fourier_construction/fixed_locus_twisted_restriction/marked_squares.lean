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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_paths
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

/-- The projection and the action use a common cartesian lift of the marked
curve. Both pasting equations hold for the specified base cells, and
the translation induces the strict identification over the prestable curve. -/
theorem bigJFixed_marked_squares
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {M : StackOver S} {B C : StackInGroupoids.{u}}
    {g p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : Cell[M.X,B;g,p]} {a : DmStackGroupAction (G := G) M.X M.toBase}
    {hi : a.smul.vcomp p = (pr[G,M]).vcomp p}
    (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) g p q ψ a hi) :
    let X := twoFibreProductStack g q
    let π : StackInGroupoids.Hom X M.X := TauCeti.Stack.twoFiberProduct.fst g q
    let ρ : StackInGroupoids.Hom X C := TauCeti.Stack.twoFiberProduct.snd g q
    let U : StackOver S := ⟨X, (TauCeti.Stack.twoFiberProduct.fst g q).vcomp M.toBase⟩
    let Y := (groupSchemeActionProduct G U).X
    let T := (groupSchemeActionProduct G (⟨M.X,M.toBase⟩ : StackOver S)).X
    let a₁ : T.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := a.smul
    let b₁ : T.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := pr[G,M]
    let m : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor := K.projection.onProduct
    let k : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor := K.action.smul
    let l : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor := pr[G,U]
    let c : Cell[T,B;b₁.vcomp g,a₁.vcomp g] :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b₁ ψ ≪≫
        eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a₁ ψ.symm
    let d : Cell[Y,C;k.vcomp ρ,l.vcomp ρ] := eqToIso K.smul_rho
    ∀ (sq : DmActionCartesianSquares (C := U) (M := M) K.projection)
      {Z W : StackInGroupoids.{u}}
      (j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
      (r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      (θ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (τ : W.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      (outer : Square[Z.toSchPseudofunctor; θ, r; π, τ])
      (ep : Cell[W,M.X;j.vcomp b₁,τ]) (ea : Cell[W,M.X;j.vcomp a₁,τ]),
      (Pseudofunctor.StrongTrans.associator j b₁ g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ep g).hom =
        j ◁ c.hom ≫ (Pseudofunctor.StrongTrans.associator j a₁ g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ea g).hom →
      ∃ (i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
        (sq₂ : Square[Z.toSchPseudofunctor; i, r; m, j])
        (e : Cell[Z,X;i.vcomp l,θ])
        (t : Cell[Z,X;i.vcomp k,i.vcomp l]),
        IsNodalSquarePaste (X := X) (Y := Y) (T := T) (k := l) (g := b₁) (q := m) (f := π) sq.projection sq₂ outer e ep ∧
        IsNodalSquarePaste (X := X) (Y := Y) (T := T) (k := k) (g := a₁) (q := m) (f := π) sq.action sq₂ outer (t ≪≫ e) ea ∧
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) t ρ).hom = (Pseudofunctor.StrongTrans.associator i k ρ).hom ≫ i ◁ d.hom ≫
          (Pseudofunctor.StrongTrans.associator i l ρ).inv := by
  dsimp only
  intro sq Z W j r θ τ outer ep ea hc
  exact @bigJFixed_marked_paths M.X B C (groupSchemeActionProduct G (⟨twoFibreProductStack g q,(TauCeti.Stack.twoFiberProduct.fst g q).vcomp M.toBase⟩ : StackOver S)).X (groupSchemeActionProduct G (⟨M.X,M.toBase⟩ : StackOver S)).X g p q ψ a.smul (pr[G,M]) hi K.projection.onProduct K.action.smul (pr[G,⟨twoFibreProductStack g q,(TauCeti.Stack.twoFiberProduct.fst g q).vcomp M.toBase⟩])
    K.projection.smul_hom K.projection.onProduct_snd K.smul_rho
    (fun _ z => z.snd) (fun _ _ => rfl) K.smul_fst_coord K.smul_snd_coord K.smul_iso
    sq.action sq.projection sq.action_cell sq.projection_cell Z W j r θ τ outer ep ea hc

end HodgeAtoms

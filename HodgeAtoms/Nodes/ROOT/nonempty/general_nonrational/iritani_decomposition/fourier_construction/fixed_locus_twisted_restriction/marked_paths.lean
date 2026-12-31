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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_structure_cell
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

/-- Both horizontal paths lift through a single square of the universal
curve, retaining the specified identification on the second projection. -/
theorem bigJFixed_marked_paths {M B C Y T : StackInGroupoids.{u}}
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
      (sa : Square[Y.toSchPseudofunctor; k, m; π, a])
      (sp : Square[Y.toSchPseudofunctor; l, m; π, b])
      (_ : cartesianSquareCell sa = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Y.toSchPseudofunctor) (G := M.toSchPseudofunctor)) _ _ ha)
      (_ : cartesianSquareCell sp = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Y.toSchPseudofunctor) (G := M.toSchPseudofunctor)) _ _ hb.symm),
      let d : Cell[Y,C;k.vcomp ρ,l.vcomp ρ] := eqToIso hd
      ∀ {Z W : StackInGroupoids.{u}}
      (j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
      (r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      (θ : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (τ : W.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
      (outer : Square[Z.toSchPseudofunctor; θ, r; π, τ])
      (ep : Cell[W,M;j.vcomp b,τ]) (ea : Cell[W,M;j.vcomp a,τ]),
      (Pseudofunctor.StrongTrans.associator j b g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ep g).hom =
        j ◁ c.hom ≫ (Pseudofunctor.StrongTrans.associator j a g).inv ≫ (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ea g).hom →
      ∃ (i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
        (sq₂ : Square[Z.toSchPseudofunctor; i, r; m, j])
        (e : Cell[Z,X;i.vcomp l,θ])
        (t : Cell[Z,X;i.vcomp k,i.vcomp l]),
        IsNodalSquarePaste sp sq₂ outer e ep ∧
        IsNodalSquarePaste sa sq₂ outer (t ≪≫ e) ea ∧
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) t ρ).hom = (Pseudofunctor.StrongTrans.associator i k ρ).hom ≫ i ◁ d.hom ≫
          (Pseudofunctor.StrongTrans.associator i l ρ).inv := by
  intro X π ρ c k l ha hb hd w hw h₁ h₂ h₃ sa sp hα hβ d Z W j r θ τ outer ep ea hc
  obtain ⟨i,sq₂,e,he⟩ := bigJFixed_paste_lift (Y := Y) (T := T) (X := X) (S₀ := M)
    (k := l) (q := m) sp outer ep
  obtain ⟨t,ht,ht'⟩ := bigJFixed_curve_translate (M := M) (B := B) (C := C) (Y := Y) (T := T)
    (W := W) (Z := Z) g q a b c m i j r τ (cartesianSquareCell sq₂) ep ea hc k l d
    (cartesianSquareCell sa) (cartesianSquareCell sp)
    (bigJFixed_marked_structure_cell (M := M) (B := B) (C := C) (Y := Y) (T := T) (q := q)
      ψ a b hi m k l ha hb hd w hw h₁ h₂ h₃ _ _ hα hβ)
  exact ⟨i,sq₂,e,t,he,bigJFixed_paste_action (Y := Y) (T := T) (X := X) (S₀ := M)
    (k := l) (q := m) sp sq₂ outer e ep he sa ea t ht,ht'⟩

end HodgeAtoms

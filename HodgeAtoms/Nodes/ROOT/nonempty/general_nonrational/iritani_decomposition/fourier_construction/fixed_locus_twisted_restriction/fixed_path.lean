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

/-- If the projection and action agree strictly along a family, the canonical
comparison cells agree over every strictly invariant presentation of the base. -/
theorem Stack.bigJFixed_fixed_path {M B T W : StackInGroupoids.{u}}
    {g p : StackInGroupoids.Hom M B}
    (ψ : Cell[M,B;g,p]) (a b : StackInGroupoids.Hom T M) (hi : a.vcomp p = b.vcomp p)
    (j : StackInGroupoids.Hom W T) (τ : StackInGroupoids.Hom W M)
    (hp : j.vcomp b = τ) (ha : j.vcomp a = τ) :
    let c : Cell[T,B;b.vcomp g,a.vcomp g] :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b ψ ≪≫
        eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a ψ.symm
    let ep : Cell[W,M;j.vcomp b,τ] := eqToIso hp
    let ea : Cell[W,M;j.vcomp a,τ] := eqToIso ha
    (Pseudofunctor.StrongTrans.associator j b g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ep g).hom =
      j ◁ c.hom ≫ (Pseudofunctor.StrongTrans.associator j a g).inv ≫
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ea g).hom := by
  intro c ep ea
  ext V x
  let y := (j.app V).toFunctor.obj x
  have aux {A D : Type (u+1)} [Category.{u} A] [Category.{u} D]
      (G P : A ⥤ D) (e : ∀ z, G.obj z ≅ P.obj z) {s t r : A}
      (u : s = r) (v : t = r) (w : P.obj s = P.obj t) :
      G.map (eqToHom u) =
        ((e s).hom ≫ eqToHom w ≫ (e t).inv) ≫ G.map (eqToHom v) := by
    subst s t
    simp
  change 𝟙 _ ≫ (g.app V).toFunctor.map (cellAt (eqToHom hp) V x) =
    (cellAt ψ.hom V ((b.app V).toFunctor.obj y) ≫ cellAt (eqToHom hi.symm) V y ≫
      cellAt ψ.inv V ((a.app V).toFunctor.obj y)) ≫ 𝟙 _ ≫
        (g.app V).toFunctor.map (cellAt (eqToHom ha) V x)
  have hu := congrArg (fun f => (f.app V).toFunctor.obj x) hp
  have hv := congrArg (fun f => (f.app V).toFunctor.obj x) ha
  have hw := congrArg (fun f => (f.app V).toFunctor.obj y) hi.symm
  rw [Category.id_comp,Category.id_comp,
    show cellAt (eqToHom hp) V x = eqToHom hu from eqToHom_strongTrans_app hp V x,
    show cellAt (eqToHom ha) V x = eqToHom hv from eqToHom_strongTrans_app ha V x,
    show cellAt (eqToHom hi.symm) V y = eqToHom hw from eqToHom_strongTrans_app hi.symm V y]
  exact aux (g.app V).toFunctor (p.app V).toFunctor
    (fun z => ⟨cellAt ψ.hom V z,cellAt ψ.inv V z,
      congrArg (fun m => cellAt m V z) ψ.hom_inv_id,
      congrArg (fun m => cellAt m V z) ψ.inv_hom_id⟩) hu hv hw
end HodgeAtoms

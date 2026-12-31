module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A base-change map for the pasted comparison gives the required cell over the
curve stack, with its full compatibility over the moduli of curves. -/
theorem isGammaCoherentLiftSquare_of_pasting
    {M N C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom M N) (q : StackInGroupoids.Hom C N)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (g : StackInGroupoids.Hom (schemeStack T) M)
    (h' : StackInGroupoids.Hom (schemeStack T') N)
    (γ : Cell(schemeStack T, N; g.vcomp p, (schemeStackMap i).vcomp h'))
    {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i)) :
    let U := twoFibreProductStack p q
    let πU : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let ρU : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
    let P := twoFibreProductStack πU g
    let rP : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g
    let πP : StackInGroupoids.Hom P (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g
    let Q := twoFibreProductStack q h'
    let q₁ : StackInGroupoids.Hom Q C := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h'
    let q₂ : StackInGroupoids.Hom Q (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h'
    ∀ (r : StackInGroupoids.Hom (ofAlgSpace X) P)
      (r' : StackInGroupoids.Hom (ofAlgSpace X') Q)
      (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π))
      (eπ' : Cell(ofAlgSpace X', schemeStack T'; r'.vcomp q₂, algebraicSpaceStackMap π')),
      let h₀ := (schemeStackMap i).vcomp h'
      let a := rP.vcomp ρU
      let θ : Cell(P, N; a.vcomp q, πP.vcomp h₀) :=
        Pseudofunctor.StrongTrans.associator rP ρU q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) rP
          (twoFibreProductComm.{u, u + 1} p q).symm ≪≫
        (Pseudofunctor.StrongTrans.associator rP πU p).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (twoFibreProductComm.{u, u + 1} πU g) p ≪≫
        Pseudofunctor.StrongTrans.associator πP g p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) πP γ
      let L := twoFibreProductLift.{u, u + 1, u, u + 1} q h₀ a πP θ
      let t := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h₀
      ∀ (ep : Cell(ofAlgSpace X, schemeStack T; (r.vcomp L).vcomp t, algebraicSpaceStackMap π)),
        isTwoFibreProductBaseChangeMap q h₀ h' i (Iso.refl _) π π' (r.vcomp L) r' ep eπ' j sq.w →
        ∃ eC : Cell(ofAlgSpace X, C;
          ((algebraicSpaceStackMap j).vcomp r').vcomp q₁, r.vcomp a),
          isGammaCoherentLiftSquare p q i g h' γ j π π' sq r r' eπ eπ' eC := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' h₀ a θ L t ep bc
  let b := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h₀
  let f := twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} q h₀ a πP θ
  let g₀ := twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} q h₀ a πP θ
  let J := algebraicSpaceStackMap j
  let σ : Cell(ofAlgSpace X, schemeStack T';
      (algebraicSpaceStackMap π).vcomp (schemeStackMap i), J.vcomp (algebraicSpaceStackMap π')) :=
    algebraicSpaceStackMapCompIso π (AlgSpace.ofScheme.map i) ≪≫
      eqToIso (congrArg algebraicSpaceStackMap sq.w.symm) ≪≫
      (algebraicSpaceStackMapCompIso j π').symm
  have hc := (isTwoFibreProductBaseChangeMap_iff q h₀ h' i (Iso.refl _) π π'
    (r.vcomp L) r' ep eπ' j sq.w).mp bc
  obtain ⟨e, he⟩ := hc
  let d : Cell(ofAlgSpace X, schemeStack T';
      J.vcomp (r'.vcomp q₂), ((r.vcomp L).vcomp t).vcomp (schemeStackMap i)) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) J eπ' ≪≫
      algebraicSpaceStackMapCompIso j π' ≪≫
      eqToIso (congrArg algebraicSpaceStackMap sq.w) ≪≫
      (algebraicSpaceStackMapCompIso π (AlgSpace.ofScheme.map i)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ep.symm (schemeStackMap i)
  refine ⟨Pseudofunctor.StrongTrans.associator J r' q₁ ≪≫ e ≪≫
    Pseudofunctor.StrongTrans.associator r L b ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r f, ?_⟩
  have hp := liftWitnessPasting (B := SchPseudofunctor.{u}) J r L r' a πP b t q₁ q₂
    q (schemeStackMap i) h' θ (twoFibreProductComm.{u, u + 1} q h₀)
    (twoFibreProductComm.{u, u + 1} q h') f g₀ e d (algebraicSpaceStackMap π)
    (algebraicSpaceStackMap π') eπ eπ' σ
    (by
      constructor
      intro m n
      ext W x
      exact HodgeAtoms.schemeStack_hom_subsingleton (S := T') W _ _)
    (twoFibreProductLift_comm.{u, u + 1, u, u + 1} q h₀ a πP θ)
    (by
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, Iso.refl_hom] at he
      have idw := Bicategory.whiskerLeft_id (B := SchPseudofunctor.{u})
        ((r.vcomp L).vcomp t) h₀
      erw [idw] at he
      erw [Category.comp_id (Pseudofunctor.StrongTrans.associator
        ((r.vcomp L).vcomp t) (schemeStackMap i) h').hom] at he
      exact he)
  simp only [θ, Iso.trans_hom, Bicategory.whiskerLeft_comp, Category.assoc] at hp
  exact hp

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.pasted
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_fibre_product_space_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.pullback
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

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

/-- The two given space models admit a cartesian comparison with the prescribed
commutation over the stack of curves. -/
theorem exists_gammaCoherentLiftSquare
    {M N C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom M N) (q : StackInGroupoids.Hom C N)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (g : StackInGroupoids.Hom (schemeStack T) M)
    (h' : StackInGroupoids.Hom (schemeStack T') N)
    (γ : Cell(schemeStack T, N; g.vcomp p, (schemeStackMap i).vcomp h'))
    {X X' : AlgSpace.{u}}
    (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T') :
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
      (eπ' : Cell(ofAlgSpace X', schemeStack T'; r'.vcomp q₂, algebraicSpaceStackMap π'))
      (er : Bicategory.Equivalence (ofAlgSpace X).toSchPseudofunctor P.toSchPseudofunctor)
      (er' : Bicategory.Equivalence (ofAlgSpace X').toSchPseudofunctor Q.toSchPseudofunctor),
      r = er.hom → r' = er'.hom →
      ∃ (j : X ⟶ X') (sq : IsPullback j π π' (AlgSpace.ofScheme.map i))
        (eC : Cell(ofAlgSpace X, C;
          ((algebraicSpaceStackMap j).vcomp r').vcomp q₁, r.vcomp (rP.vcomp ρU))),
        isGammaCoherentLiftSquare p q i g h' γ j π π' sq r r' eπ eπ' eC := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' er er' hr hr'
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
  have : ∀ w, (L.app w).toFunctor.IsEquivalence :=
    twoFibreProductLift_pasted_isEquivalence p q g h₀ γ
  let eL := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence L
  have hrL : r.vcomp L = (er.trans eL).hom := by
    rw [Bicategory.Equivalence.trans_hom, hr]
    rfl
  let ep : Cell(ofAlgSpace X, schemeStack T; (r.vcomp L).vcomp t, algebraicSpaceStackMap π) :=
    Pseudofunctor.StrongTrans.associator r L t ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} q h₀ a πP θ) ≪≫ eπ
  obtain ⟨j, w, ec, he⟩ := twoFibreProductSpaceBaseChange_exists q h₀ h' i
    (Iso.refl _) π π' (r.vcomp L) r' er' hr' ep eπ'
  have bc : isTwoFibreProductBaseChangeMap q h₀ h' i (Iso.refl _) π π'
      (r.vcomp L) r' ep eπ' j w :=
    (isTwoFibreProductBaseChangeMap_iff q h₀ h' i (Iso.refl _) π π'
      (r.vcomp L) r' ep eπ' j w).mpr ⟨ec, he⟩
  have sq := isPullbackOfTwoFibreBaseChange q i h' π π' (r.vcomp L) r'
    (er.trans eL) er' hrL hr' ep eπ' j w bc
  exact ⟨j, sq, isGammaCoherentLiftSquare_of_pasting p q i g h' γ j π π' sq r r' eπ eπ' ep bc⟩

end HodgeAtoms.Stack

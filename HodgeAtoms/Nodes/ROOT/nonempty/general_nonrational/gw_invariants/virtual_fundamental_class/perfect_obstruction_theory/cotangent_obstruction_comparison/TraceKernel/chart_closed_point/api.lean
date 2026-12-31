module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.lifted_chart_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.lifted_projection

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_cube.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.closed_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_chart_endpoints
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

attribute [local instance] uliftCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))

/-- The closed point of the lifted test on a chart projects to the original
curve point with its prescribed map to the moduli stack. -/
theorem traceKernel_chart_closed_point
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
      (eπ' : Cell(ofAlgSpace X', schemeStack T'; r'.vcomp q₂, algebraicSpaceStackMap π'))
      (eC : Cell(ofAlgSpace X, C;
        ((algebraicSpaceStackMap j).vcomp r').vcomp q₁, r.vcomp (rP.vcomp ρU))),
      isGammaCoherentLiftSquare p q i g h' γ j π π' sq r r' eπ eπ' eC →
    let k := r.vcomp rP
    let t := r.vcomp πP
    let θ : Cell(ofAlgSpace X, M; k.vcomp πU, t.vcomp g) :=
      Pseudofunctor.StrongTrans.associator r rP πU ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (twoFibreProductComm πU g) ≪≫ (Pseudofunctor.StrongTrans.associator r πP g).symm
    ∀ (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.hom)
      (Z : Charts X),
    let invB := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let Z' := invB.choose.functor.obj Z
    let c₀ := invB.choose_spec.choose_spec.choose_spec.choose
    let l := AlgSpace.ofScheme.preimage (Z.chart.inv ≫ c₀.app Z ≫ Z'.chart.hom)
    let a := schemeChartToBase Z (algebraicSpaceStackMap π)
    let d := schemeChartToBase Z' (algebraicSpaceStackMap π')
    let u₀ : Rep Z.U ⟶ (ofAlgSpace X).toSchPseudofunctor := Z.toX
    let R : Rep Z'.U ⟶ (ofAlgSpace X').toSchPseudofunctor := Z'.toX
    ∀ (w : a ≫ i = l ≫ d) (ea : u₀ ≫ t ≅ schemeStackMap a),
    ∃ eb : (R ≫ r') ≫ q₂ ≅ schemeStackMap d,
    let L := u₀ ≫ k
    let r₁ := R ≫ r'
    let c₁ := r₁ ≫ q₁
    let γ₁ := squareZeroLiftingCellPullback (X := M) (S := N) w p g h' γ
    let f : L ≫ πU ≅ schemeStackMap a ≫ g :=
      (α_ u₀ k πU) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u₀ θ ≪≫
      (α_ u₀ t g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ea g
    let δ : c₁ ≫ q ≅ schemeStackMap d ≫ h' :=
      (α_ r₁ q₁ q) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (twoFibreProductComm.{u,u+1} q h') ≪≫
      (α_ r₁ q₂ h').symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eb h'
    let h : Rep Z'.U ⟶ N.toSchPseudofunctor := schemeStackMap d ≫ h'
    let lZ := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} p h
    let sZ := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p h
    let θZ : lZ ≫ p ≅ (sZ ≫ c₁) ≫ q :=
      twoFibreProductComm.{u,u+1} p h ≪≫ Bicategory.whiskerLeftIso sZ δ.symm ≪≫ (α_ sZ c₁ q).symm
    let m := twoFibreProductLift.{u,u+1,u,u+1} p q lZ (sZ ≫ c₁) θZ
    let εZ := twoFibreProductLift_fstIso.{u,u+1,u,u+1} p q lZ (sZ ≫ c₁) θZ
    let P₀ := squareZeroBaseChangedPoint (X := M) (S := N) l p (schemeStackMap a ≫ g) h γ₁
    ∃ e : P₀.1 ≫ m ≅ L,
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e πU ≪≫ f =
        (α_ P₀.1 m πU) ≪≫ Bicategory.whiskerLeftIso P₀.1 εZ ≪≫ P₀.2.1 := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC hg k t θ hj Z invB Z' c₀ l a d u₀ R w ea
  obtain ⟨χ⟩ := traceKernel_lifted_chart_square j hj Z
  obtain ⟨eb⟩ := traceKernel_lifted_projection π' Z' r' q₂ eπ'
  refine ⟨eb, ?_⟩
  have H := traceKernel_chart_cube p q i g h' γ j π π' sq r r' eπ eπ' eC hg
    l a d w u₀ R χ ea eb
  exact traceKernel_closed_point (M := M) (B := N) (C := C) p q l (schemeStackMap a ≫ g)
    (schemeStackMap d ≫ h') (squareZeroLiftingCellPullback (X := M) (S := N) w p g h' γ)
    ((R ≫ r') ≫ q₁) _ (u₀ ≫ k) _ _ H

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_witness_geometry.evaluation.coherence

import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

theorem isGammaCoherentLiftSquare_point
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
    let L := twoFibreProductLift.{u, u + 1, u, u + 1} p h' g (schemeStackMap i) γ
    ∀ (W : Scheme.{u}) (s : X.obj.obj (op W)),
    let t := (⟨op W⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
    let v := (r.app t).toFunctor.obj ⟨⟨s⟩⟩
    let z := (r'.app t).toFunctor.obj ⟨⟨j.hom.app (op W) s⟩⟩
    let x := (L.app t).toFunctor.obj v.snd
    ∃ e : x.snd ≅ z.snd, Nonempty ((⟨x.fst, z.fst,
      x.iso ≪≫ (h'.app t).toFunctor.mapIso e ≪≫ z.iso.symm⟩ :
      TauCeti.Stack.twoFiberProduct.Fiber.{u + 1, u} p q (op W)) ⟶ v.fst) := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC hg L W s t v z x
  let jS := algebraicSpaceStackMap j
  let πS := algebraicSpaceStackMap π
  let π'S := algebraicSpaceStackMap π'
  let sqIso : Cell(ofAlgSpace X, schemeStack T';
      πS.vcomp (schemeStackMap i), jS.vcomp π'S) :=
    algebraicSpaceStackMapCompIso π (AlgSpace.ofScheme.map i) ≪≫
      eqToIso (congrArg algebraicSpaceStackMap sq.w.symm) ≪≫
      (algebraicSpaceStackMapCompIso j π').symm
  let s₀ := ULift.up.{u+1} (Discrete.mk s)
  let l := (eC.hom.as.app t).toNatTrans.app s₀
  let d₁ := (eπ.hom.as.app t).toNatTrans.app s₀
  let d₂ := (sqIso.hom.as.app t).toNatTrans.app s₀
  let d₃ := (eπ'.inv.as.app t).toNatTrans.app (ULift.up (Discrete.mk (j.hom.app (op W) s)))
  let A := ((schemeStackMap i).app t).toFunctor
  let H := (h'.app t).toFunctor
  let f := (p.app t).toFunctor
  let k := (q.app t).toFunctor
  let d : x.snd ⟶ z.snd := A.map d₁ ≫ d₂ ≫ d₃
  let e : x.snd ≅ z.snd := eqToIso (ULift.ext (Discrete.ext (Discrete.eq_of_hom d)))
  have he : e.hom = d := HodgeAtoms.schemeStack_hom_subsingleton (S := T') ⟨op W⟩ _ _
  refine ⟨e, twoFibrePair_of_coherence f k H v.fst x z v.iso l e ?_⟩
  have hγ := isGammaCoherentLiftSquare_apply p q i g h' γ j π π' sq r r' eπ eπ' eC hg
  have h₀ := congrArg (fun m => (m.as.app t).toNatTrans.app s₀) hγ
  change 𝟙 _ ≫ z.iso.hom ≫ 𝟙 _ =
    k.map l ≫ 𝟙 _ ≫ 𝟙 _ ≫ v.fst.iso.inv ≫ 𝟙 _ ≫ f.map v.iso.hom ≫ 𝟙 _ ≫
    x.iso.hom ≫ 𝟙 _ ≫ H.map (A.map d₁) ≫ 𝟙 _ ≫ H.map d₂ ≫ H.map d₃ ≫ H.map (𝟙 _) at h₀
  rw [he]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h₀
  unfold d
  erw [H.map_comp (A.map d₁) (d₂ ≫ d₃), H.map_comp d₂ d₃]
  exact h₀

end HodgeAtoms.Stack

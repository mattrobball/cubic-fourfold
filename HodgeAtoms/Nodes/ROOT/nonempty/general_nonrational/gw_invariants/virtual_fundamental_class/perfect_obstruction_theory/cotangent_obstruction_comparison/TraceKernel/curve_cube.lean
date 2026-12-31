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

/-- The geometric lift law implies the commutative cube used for cotangent descent. -/
theorem traceKernel_curve_cube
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
    let jS := algebraicSpaceStackMap j
    let πS := algebraicSpaceStackMap π
    let π'S := algebraicSpaceStackMap π'
    let sqIso : Cell(ofAlgSpace X, schemeStack T';
        πS.vcomp (schemeStackMap i), jS.vcomp π'S) :=
      algebraicSpaceStackMapCompIso π (AlgSpace.ofScheme.map i) ≪≫
        eqToIso (congrArg algebraicSpaceStackMap sq.w.symm) ≪≫
        (algebraicSpaceStackMapCompIso j π').symm
    let k := r.vcomp rP
    let t := r.vcomp πP
    let c := r'.vcomp q₁
    let v := r'.vcomp q₂
    let θ : Cell(ofAlgSpace X, M; k.vcomp πU, t.vcomp g) :=
      Pseudofunctor.StrongTrans.associator r rP πU ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (twoFibreProductComm πU g) ≪≫ (Pseudofunctor.StrongTrans.associator r πP g).symm
    let β : Cell(ofAlgSpace X', N; c.vcomp q, v.vcomp h') :=
      Pseudofunctor.StrongTrans.associator r' q₁ q ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r'
        (twoFibreProductComm q h') ≪≫ (Pseudofunctor.StrongTrans.associator r' q₂ h').symm
    let ε : Cell(ofAlgSpace X, C; k.vcomp ρU, jS.vcomp c) :=
      Pseudofunctor.StrongTrans.associator r rP ρU ≪≫ eC.symm ≪≫ Pseudofunctor.StrongTrans.associator jS r' q₁
    let δ : Cell(ofAlgSpace X, schemeStack T'; t.vcomp (schemeStackMap i), jS.vcomp v) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ (schemeStackMap i) ≪≫ sqIso ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) jS eπ'.symm
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ p ≪≫
        ((Pseudofunctor.StrongTrans.associator t g p) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t γ ≪≫
          (Pseudofunctor.StrongTrans.associator t (schemeStackMap i) h').symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) δ h' ≪≫ Pseudofunctor.StrongTrans.associator jS v h') =
      ((Pseudofunctor.StrongTrans.associator k πU p) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k (twoFibreProductComm p q) ≪≫
          (Pseudofunctor.StrongTrans.associator k ρU q).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ε q ≪≫
          Pseudofunctor.StrongTrans.associator jS c q) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) jS β := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC hg jS πS π'S sqIso k₀ t₀ c v₀ θ β ε δ
  apply Iso.ext
  ext ⟨W⟩ ⟨⟨s⟩⟩
  let t := (⟨W⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
  let W := W.unop
  let L := twoFibreProductLift.{u, u + 1, u, u + 1} p h' g (schemeStackMap i) γ
  let v := (r.app t).toFunctor.obj ⟨⟨s⟩⟩
  let z := (r'.app t).toFunctor.obj ⟨⟨j.hom.app (op W) s⟩⟩
  let x := (L.app t).toFunctor.obj v.snd
  let s₀ := ULift.up.{u+1} (Discrete.mk s)
  let l := (eC.hom.as.app t).toNatTrans.app s₀
  let d₁ := (eπ.hom.as.app t).toNatTrans.app s₀
  let d₂ := (sqIso.hom.as.app t).toNatTrans.app s₀
  let d₃ := (eπ'.inv.as.app t).toNatTrans.app (ULift.up (Discrete.mk (j.hom.app (op W) s)))
  let A := ((schemeStackMap i).app t).toFunctor
  let H := (h'.app t).toFunctor
  let f := (p.app t).toFunctor
  let k := (q.app t).toFunctor
  have hγ := isGammaCoherentLiftSquare_apply p q i g h' γ j π π' sq r r' eπ eπ' eC hg
  have h₀ := congrArg (fun m => (m.as.app t).toNatTrans.app s₀) hγ
  change 𝟙 _ ≫ z.iso.hom ≫ 𝟙 _ =
    k.map l ≫ 𝟙 _ ≫ 𝟙 _ ≫ v.fst.iso.inv ≫ 𝟙 _ ≫ f.map v.iso.hom ≫ 𝟙 _ ≫
    x.iso.hom ≫ 𝟙 _ ≫ H.map (A.map d₁) ≫ 𝟙 _ ≫ H.map d₂ ≫ H.map d₃ ≫ H.map (𝟙 _) at h₀
  change f.map (𝟙 _ ≫ v.iso.hom ≫ 𝟙 _) ≫ 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ ≫
    H.map (A.map d₁ ≫ d₂ ≫ d₃) ≫ 𝟙 _ =
    (𝟙 _ ≫ v.fst.iso.hom ≫ 𝟙 _ ≫ k.map (𝟙 _ ≫ (eC.inv.as.app t).toNatTrans.app s₀ ≫ 𝟙 _) ≫
       𝟙 _) ≫ 𝟙 _ ≫ z.iso.hom ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h₀ ⊢
  have hcancel : (eC.inv.as.app t).toNatTrans.app s₀ ≫ l = 𝟙 _ := by
    exact congrArg (fun m => (m.as.app t).toNatTrans.app s₀) eC.inv_hom_id
  have hc := congrArg k.map hcancel
  rw [k.map_comp, k.map_id] at hc
  rw [h₀]
  erw [H.map_comp (A.map d₁) (d₂ ≫ d₃), H.map_comp d₂ d₃,
    Category.comp_id ((eC.inv.as.app t).toNatTrans.app s₀), Category.comp_id]
  erw [Category.assoc v.fst.iso.hom, ← Category.assoc _ (k.map l), hc,
    Category.id_comp, Iso.hom_inv_id_assoc]
  rfl

end HodgeAtoms.Stack

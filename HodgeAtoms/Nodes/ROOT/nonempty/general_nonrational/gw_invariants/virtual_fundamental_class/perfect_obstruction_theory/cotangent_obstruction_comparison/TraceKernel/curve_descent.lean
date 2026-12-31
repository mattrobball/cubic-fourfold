module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- The two routes to the curve thickening agree after cancelling the invertible
universal comparison. This applies before taking conormal truncation. -/
theorem traceKernel_curve_descent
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
    let _β : Cell(ofAlgSpace X', N; c.vcomp q, v.vcomp h') :=
      Pseudofunctor.StrongTrans.associator r' q₁ q ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r'
        (twoFibreProductComm q h') ≪≫ (Pseudofunctor.StrongTrans.associator r' q₂ h').symm
    let ε : Cell(ofAlgSpace X, C; k.vcomp ρU, jS.vcomp c) :=
      Pseudofunctor.StrongTrans.associator r rP ρU ≪≫ eC.symm ≪≫ Pseudofunctor.StrongTrans.associator jS r' q₁
    let δ : Cell(ofAlgSpace X, schemeStack T'; t.vcomp (schemeStackMap i), jS.vcomp v) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ (schemeStackMap i) ≪≫ sqIso ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) jS eπ'.symm
    let hT := schemeStack_isDeligneMumford T
    let hT' := (schemeStack_isDeligneMumford T').isAlgebraicStack
    let hX := algebraicSpace_isDeligneMumford X
    let hX' := (algebraicSpace_isDeligneMumford X').isAlgebraicStack
    ∀ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (hN : IsAlgebraicStack N) (hC : IsAlgebraicStack C)
      (I : RelativeDmCotangentPresentation p) (I' : RelativeDmCotangentPresentation ρU)
      (B : RelativeDmCotangentPresentation (schemeStackMap i))
      (D : RelativeDmCotangentPresentation (algebraicSpaceStackMap j)),
      let K := I.cotangentObject hM hN
      let L := dmStackDerivedPullback k hU hX
      let bc := (RelativeDmCotangentDescent hM hU hN hC p ρU πU q
        (twoFibreProductComm p q) I I').val
      let e := (dmDerivedPullbackCompIso πU k hM hU hX).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hM hX θ).hom.app K ≫
        (dmDerivedPullbackCompIso g t hM hT hX).hom.app K
      ∀ [_hbc : IsIso bc] {V : DerivedCategory (DifferentialStackModules U)}
        (d : V ⟶ I'.cotangentObject hU hC),
        L.map (d ≫ inv bc) ≫ e ≫
          (dmStackDerivedPullback t hT hX).map
            (RelativeDmCotangentDescent hM hT hN hT' p (schemeStackMap i) g h' γ I B).val ≫
          (RelativeDmCotangentDescent hT hX hT' hX' (schemeStackMap i) jS t v δ B D).val =
        L.map d ≫ (RelativeDmCotangentDescent hU hX hC hX' ρU jS k c ε I' D).val := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC hg jS πS π'S sqIso k t c v θ β ε δ
    hT hT' hX hX' hM hU hN hC I I' B D K L bc e hbc V d
  have hc := traceKernel_curve_cube p q i g h' γ j π π' sq r r' eπ eπ' eC hg
  have H := relativeDmCotangentDescent_comp_eq_comp hM hU hT hX hN hC hT' hX'
    (f := p) (f₁ := ρU) (f₂ := schemeStackMap i) (f₃ := jS)
    (g₁ := πU) (g₂ := g) (k₁ := k) (k₂ := t)
    (h₁ := q) (h₂ := h') (l₁ := c) (l₂ := v)
    (e₁ := twoFibreProductComm p q) (e₂ := γ) (e₁' := ε) (e₂' := δ)
    θ β hc I I' B D
  dsimp only [e]
  rw [Category.assoc _ _ ((dmStackDerivedPullback t hT hX).map _ ≫ _), Category.assoc,
    ← H, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc, ← L.map_comp, Category.assoc d, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack

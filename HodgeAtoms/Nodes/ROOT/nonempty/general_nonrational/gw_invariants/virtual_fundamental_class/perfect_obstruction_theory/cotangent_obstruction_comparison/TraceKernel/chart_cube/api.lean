module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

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
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the coherent curve square to a chart of the thickening. The
resulting cell over the moduli base is the pulled lifting cell. -/
theorem traceKernel_chart_cube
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
    let k := r.vcomp rP
    let t := r.vcomp πP
    let c := r'.vcomp q₁
    let θ : Cell(ofAlgSpace X, M; k.vcomp πU, t.vcomp g) :=
      Pseudofunctor.StrongTrans.associator r rP πU ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (twoFibreProductComm πU g) ≪≫ (Pseudofunctor.StrongTrans.associator r πP g).symm
    let ε : Cell(ofAlgSpace X, C; k.vcomp ρU, jS.vcomp c) :=
      Pseudofunctor.StrongTrans.associator r rP ρU ≪≫ eC.symm ≪≫ Pseudofunctor.StrongTrans.associator jS r' q₁
    ∀ {A A' : Scheme.{u}} (l : A ⟶ A') (a : A ⟶ T) (d : A' ⟶ T')
      (w : a ≫ i = l ≫ d)
      (u₀ : Rep A ⟶ (ofAlgSpace X).toSchPseudofunctor)
      (R : Rep A' ⟶ (ofAlgSpace X').toSchPseudofunctor)
      (χ : u₀ ≫ jS ≅ schemeStackMap l ≫ R)
      (ea : u₀ ≫ t ≅ schemeStackMap a)
      (eb : (R ≫ r') ≫ q₂ ≅ schemeStackMap d),
    let I : Rep A ⟶ Rep A' := schemeStackMap l
    let L := u₀ ≫ k
    let r₁ := R ≫ r'
    let c₁ := r₁ ≫ q₁
    let γ₁ := squareZeroLiftingCellPullback (X := M) (S := N) w p g h' γ
    let f : L ≫ πU ≅ schemeStackMap a ≫ g :=
      (α_ u₀ k πU) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u₀ θ ≪≫
      (α_ u₀ t g).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ea g
    let b : L ≫ ρU ≅ I ≫ c₁ :=
      (α_ u₀ k ρU) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) u₀ ε ≪≫ (α_ u₀ jS c).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) χ c ≪≫ (α_ I R c) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) I (α_ R r' q₁).symm
    let δ : c₁ ≫ q ≅ schemeStackMap d ≫ h' :=
      (α_ r₁ q₁ q) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁ (twoFibreProductComm.{u,u+1} q h') ≪≫
      (α_ r₁ q₂ h').symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eb h'
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) f p ≪≫ γ₁ =
      (α_ L πU p) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) L (twoFibreProductComm.{u,u+1} p q) ≪≫
      (α_ L ρU q).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b q ≪≫
      (α_ I c₁ q) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) I δ := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC hg jS k t c θ ε A A' l a d w
    u₀ R χ ea eb I L r₁ c₁ γ₁ f b δ
  have hc := traceKernel_curve_cube p q i g h' γ j π π' sq r r' eπ eπ' eC hg
  let cell : schemeStackMap a ≫ schemeStackMap i ≅ I ≫ schemeStackMap d :=
    eqToIso ((schemeStackMap_comp_eq a i).symm.trans
      ((congrArg schemeStackMap w).trans (schemeStackMap_comp_eq l d)))
  let η := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ (schemeStackMap i) ≪≫
    (algebraicSpaceStackMapCompIso π (AlgSpace.ofScheme.map i) ≪≫
      eqToIso (congrArg algebraicSpaceStackMap sq.w.symm) ≪≫
      (algebraicSpaceStackMapCompIso j π').symm) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) jS eπ'.symm
  apply Iso.ext
  ext u x
  let z := (u₀.app u).toFunctor.obj x
  let y := (I.app u).toFunctor.obj x
  let z' := (R.app u).toFunctor.obj y
  let m := (k.app u).toFunctor.obj z
  let n := (r'.app u).toFunctor.obj ((jS.app u).toFunctor.obj z)
  let n' := (r'.app u).toFunctor.obj z'
  let T₀ := (t.app u).toFunctor.obj z
  let G := (g.app u).toFunctor
  let Q₀ := (q.app u).toFunctor
  let P₀ := (p.app u).toFunctor
  let H := (h'.app u).toFunctor
  let J := ((schemeStackMap i).app u).toFunctor
  let α := (ea.hom.as.app u).toNatTrans.app x
  let β := (eb.hom.as.app u).toNatTrans.app y
  let a₀ := (θ.hom.as.app u).toNatTrans.app z
  let b₀ := (ε.hom.as.app u).toNatTrans.app z
  let d₀ := (η.hom.as.app u).toNatTrans.app z
  let d₁ := (cell.hom.as.app u).toNatTrans.app x
  let K := (r'.app u).toFunctor.map ((χ.hom.as.app u).toNatTrans.app x)
  let Γ := (γ.hom.as.app u).toNatTrans
  have hv := congrArg (fun a => (a.hom.as.app u).toNatTrans.app z) hc
  change P₀.map a₀ ≫ 𝟙 _ ≫ Γ.app T₀ ≫ 𝟙 _ ≫ H.map d₀ ≫ 𝟙 _ =
    (𝟙 _ ≫ m.iso.hom ≫ 𝟙 _ ≫ Q₀.map b₀ ≫ 𝟙 _) ≫ 𝟙 _ ≫ n.iso.hom ≫ 𝟙 _ at hv
  change P₀.map (𝟙 _ ≫ a₀ ≫ 𝟙 _ ≫ G.map α) ≫ 𝟙 _ ≫ Γ.app _ ≫ 𝟙 _ ≫ H.map d₁ ≫ 𝟙 _ =
    𝟙 _ ≫ m.iso.hom ≫ 𝟙 _ ≫ Q₀.map (𝟙 _ ≫ b₀ ≫ 𝟙 _ ≫ K.fst ≫ 𝟙 _ ≫ 𝟙 _) ≫
      𝟙 _ ≫ 𝟙 _ ≫ n'.iso.hom ≫ 𝟙 _ ≫ H.map β
  have hγ := Γ.naturality α
  change P₀.map (G.map α) ≫ Γ.app _ = Γ.app T₀ ≫ H.map (J.map α) at hγ
  have hK : Q₀.map K.fst ≫ n'.iso.hom = n.iso.hom ≫ H.map K.snd := K.w
  have hbase : J.map α ≫ d₁ = d₀ ≫ K.snd ≫ β :=
    Subsingleton.elim (α := (_ : ULift.{u+1} (Discrete (u.as.unop ⟶ T'))) ⟶ _) _ _
  simp only [Category.id_comp, Category.comp_id, Category.assoc] at hv ⊢
  erw [P₀.map_comp, Q₀.map_comp, Category.assoc, Category.assoc,
    reassoc_of% hγ, reassoc_of% hK, ← H.map_comp, hbase, H.map_comp d₀ (K.snd ≫ β), H.map_comp K.snd β,
    ← reassoc_of% hv]

end HodgeAtoms.Stack

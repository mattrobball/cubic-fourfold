module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_fibre_product_space_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.lift_square_base_change

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Given coherent closed-fibre curve models and thickening lift witnesses satisfying the
`γ`-coherence squares at every affine square-zero lifting test, a morphism of lifting data
`(a, a', αg, αh', hγ)` induces compatible morphisms `c : X₁ ⟶ X₂` and `c' : X'₁ ⟶ X'₂`
satisfying the closed-fibre and thickening base-change pasting conditions. -/
theorem stableMapCotangentComparisonCurveModelMap
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (hGamma : ∀ t : SquareZeroLiftingTest p b,
      isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ
        (witnesses t).j (models t.T t.g).π (witnesses t).π' (witnesses t).sq
        (models t.T t.g).r (witnesses t).r' (models t.T t.g).eπ (witnesses t).eπ'
        (witnesses t).eC) :
    ∀ (t₁ t₂ : SquareZeroLiftingTest p b)
      (a : t₁.T.left ⟶ t₂.T.left) (a' : t₁.T' ⟶ t₂.T')
      (ha : a ≫ t₂.i = t₁.i ≫ a')
      (αg : Cell(schemeStack t₁.T.left, moduli.X; (schemeStackMap a).vcomp t₂.g.left, t₁.g.left))
      (αh' : Cell(schemeStack t₁.T', B; (schemeStackMap a').vcomp t₂.h', t₁.h'))
      (hγ : Bicategory.whiskerRight (B := SchPseudofunctor.{u}) αg.hom p ≫ t₁.γ.hom =
        (squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ).hom ≫
          Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap t₁.i) αh'.hom),
    let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let m₁ := models t₁.T t₁.g
    let w₁ := witnesses t₁
    let m₂ := models t₂.T t₂.g
    let w₂ := witnesses t₂
    ∃ (c : m₁.X ⟶ m₂.X) (c' : w₁.X' ⟶ w₂.X')
      (hc : w₁.j ≫ c' = c ≫ w₂.j)
      (hcπ : c ≫ m₂.π = m₁.π ≫ AlgSpace.ofScheme.map a)
      (hcπ' : c' ≫ w₂.π' = w₁.π' ≫ AlgSpace.ofScheme.map a')
      (hcf : c ≫ m₂.f = m₁.f),
      isTwoFibreProductBaseChangeMap πU t₁.g.left t₂.g.left a αg
        m₁.π m₂.π m₁.r m₂.r m₁.eπ m₂.eπ c hcπ ∧
      isTwoFibreProductBaseChangeMap q t₁.h' t₂.h' a' αh'
        w₁.π' w₂.π' w₁.r' w₂.r' w₁.eπ' w₂.eπ' c' hcπ' := by
  intro t₁ t₂ a a' ha αg αh' hγ
  let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let m₁ := models t₁.T t₁.g
  let w₁ := witnesses t₁
  let m₂ := models t₂.T t₂.g
  let w₂ := witnesses t₂
  obtain ⟨e₂, hr₂⟩ := spaceRep_exists_bicategoricalEquivalence
    (f := πU) (g := t₂.g.left) m₂.R m₂.X m₂.hX m₂.r m₂.hr
  obtain ⟨c, hcπ, ecE, hbase⟩ :=
    twoFibreProductSpaceBaseChange_exists (f := πU)
      (g₁ := t₁.g.left) (g₂ := t₂.g.left) (a := a) (α := αg)
      (π₁ := m₁.π) (π₂ := m₂.π) (r₁ := m₁.r) (r₂ := m₂.r)
      (e₂ := e₂) (hr₂ := hr₂) (eπ₁ := m₁.eπ) (eπ₂ := m₂.eπ)
  have hBC : isTwoFibreProductBaseChangeMap πU t₁.g.left t₂.g.left a αg
      m₁.π m₂.π m₁.r m₂.r m₁.eπ m₂.eπ c hcπ := by
    unfold isTwoFibreProductBaseChangeMap
    dsimp only
    exact ⟨ecE, hbase⟩
  have hcf : c ≫ m₂.f = m₁.f :=
    twoFibreProductSpaceBaseChange_comp_target_eq (f := πU)
      (g₁ := t₁.g.left) (g₂ := t₂.g.left) (F := F)
      (r₁ := m₁.r) (r₂ := m₂.r) (f₁ := m₁.f) (f₂ := m₂.f)
      (ef₁ := m₁.ef) (ef₂ := m₂.ef) (c := c) (ecE := ecE)
  obtain ⟨e₂', hr₂'⟩ := spaceRep_exists_bicategoricalEquivalence
    (f := q) (g := t₂.h') w₂.R' w₂.X' w₂.hX' w₂.r' w₂.hr'
  obtain ⟨c', hcπ', ecE', hbase'⟩ :=
    twoFibreProductSpaceBaseChange_exists (f := q)
      (g₁ := t₁.h') (g₂ := t₂.h') (a := a') (α := αh')
      (π₁ := w₁.π') (π₂ := w₂.π') (r₁ := w₁.r') (r₂ := w₂.r')
      (e₂ := e₂') (hr₂ := hr₂') (eπ₁ := w₁.eπ') (eπ₂ := w₂.eπ')
  have hBC' : isTwoFibreProductBaseChangeMap q t₁.h' t₂.h' a' αh'
      w₁.π' w₂.π' w₁.r' w₂.r' w₁.eπ' w₂.eπ' c' hcπ' := by
    unfold isTwoFibreProductBaseChangeMap
    dsimp only
    exact ⟨ecE', hbase'⟩
  let θ : Cell(schemeStack t₁.T.left, schemeStack t₂.T';
      (schemeStackMap a).vcomp (schemeStackMap t₂.i),
      (schemeStackMap t₁.i).vcomp (schemeStackMap a')) :=
    eqToIso ((schemeStackMap_comp_eq a t₂.i).symm.trans
      ((congrArg (fun k : t₁.T.left ⟶ t₂.T' => schemeStackMap k) ha).trans
        (schemeStackMap_comp_eq t₁.i a')))
  let ecT : Cell(ofAlgSpace m₁.X, schemeStack t₂.T.left;
      (algebraicSpaceStackMap c).vcomp
        (m₂.r.vcomp (TauCeti.Stack.twoFiberProduct.snd πU t₂.g.left)),
      (m₁.r.vcomp (TauCeti.Stack.twoFiberProduct.snd πU t₁.g.left)).vcomp
        (schemeStackMap a)) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c) m₂.eπ ≪≫
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp c.hom m₂.π.hom).symm ≪≫
      eqToIso (congrArg algebraicSpaceStackMap hcπ) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp m₁.π.hom
        (AlgSpace.ofScheme.map a).hom ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) m₁.eπ.symm (schemeStackMap a)
  let ecT' : Cell(ofAlgSpace w₁.X', schemeStack t₂.T';
      (algebraicSpaceStackMap c').vcomp
        (w₂.r'.vcomp (TauCeti.Stack.twoFiberProduct.snd q t₂.h')),
      (w₁.r'.vcomp (TauCeti.Stack.twoFiberProduct.snd q t₁.h')).vcomp
        (schemeStackMap a')) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c') w₂.eπ' ≪≫
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp c'.hom w₂.π'.hom).symm ≪≫
      eqToIso (congrArg algebraicSpaceStackMap hcπ') ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp w₁.π'.hom
        (AlgSpace.ofScheme.map a').hom ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) w₁.eπ'.symm (schemeStackMap a')
  have hγ' : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) αg p ≪≫ t₁.γ).hom =
      (Pseudofunctor.StrongTrans.associator (schemeStackMap a) t₂.g.left p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a) t₂.γ ≪≫
        (Pseudofunctor.StrongTrans.associator (schemeStackMap a) (schemeStackMap t₂.i) t₂.h').symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ t₂.h' ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap t₁.i) (schemeStackMap a') t₂.h' ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap t₁.i) αh').hom := by
    have hL : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) αg p ≪≫ t₁.γ).hom =
        Bicategory.whiskerRight (B := SchPseudofunctor.{u}) αg.hom p ≫ t₁.γ.hom := rfl
    rw [hL, hγ]
    dsimp only [squareZeroLiftingCellPullback, θ]
    simp only [Iso.trans_hom, Iso.symm_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Category.assoc]
    rfl
  have hj₁ := hGamma t₁
  unfold isGammaCoherentLiftSquare at hj₁
  dsimp only at hj₁
  have hj₂ := hGamma t₂
  unfold isGammaCoherentLiftSquare at hj₂
  dsimp only at hj₂
  let sq₁Cell : Cell(ofAlgSpace m₁.X, schemeStack t₁.T';
      (algebraicSpaceStackMap m₁.π).vcomp (schemeStackMap t₁.i),
      (algebraicSpaceStackMap w₁.j).vcomp (algebraicSpaceStackMap w₁.π')) :=
    algebraicSpaceStackMapCompIso m₁.π (AlgSpace.ofScheme.map t₁.i) ≪≫
      eqToIso (congrArg algebraicSpaceStackMap w₁.sq.w.symm) ≪≫
      (algebraicSpaceStackMapCompIso w₁.j w₁.π').symm
  let sq₂Cell : Cell(ofAlgSpace m₂.X, schemeStack t₂.T';
      (algebraicSpaceStackMap m₂.π).vcomp (schemeStackMap t₂.i),
      (algebraicSpaceStackMap w₂.j).vcomp (algebraicSpaceStackMap w₂.π')) :=
    algebraicSpaceStackMapCompIso m₂.π (AlgSpace.ofScheme.map t₂.i) ≪≫
      eqToIso (congrArg algebraicSpaceStackMap w₂.sq.w.symm) ≪≫
      (algebraicSpaceStackMapCompIso w₂.j w₂.π').symm
  have hc : w₁.j ≫ c' = c ≫ w₂.j :=
    algSpaceMap_comp_eq_of_liftSquares
      (πU := πU) (s := TauCeti.Stack.twoFiberProduct.snd p q) (p := p) (q := q)
      (κ := twoFibreProductComm p q)
      (T₁ := t₁.T.left) (T₂ := t₂.T.left) (T₁' := t₁.T') (T₂' := t₂.T')
      (a := a) (a' := a') (i₁ := t₁.i) (i₂ := t₂.i)
      (g₁ := t₁.g.left) (g₂ := t₂.g.left) (h₁' := t₁.h') (h₂' := t₂.h')
      (γ₁ := t₁.γ) (γ₂ := t₂.γ) (αg := αg) (αh' := αh') (θ := θ) (hγ := hγ')
      (X₁ := m₁.X) (X₂ := m₂.X) (W₁ := w₁.X') (W₂ := w₂.X')
      (r₁ := m₁.r) (r₂ := m₂.r) (r₁' := w₁.r') (r₂' := w₂.r')
      (e₂' := e₂') (hr₂' := hr₂')
      (π₁ := m₁.π) (π₂ := m₂.π) (π₁' := w₁.π') (π₂' := w₂.π')
      (c := c) (c' := c') (j₁ := w₁.j) (j₂ := w₂.j)
      (eE := ecE) (eT := ecT) (hc := hbase) (eE' := ecE') (eT' := ecT') (hc' := hbase')
      (eπ₁ := m₁.eπ) (eπ₁' := w₁.eπ') (sq₁ := sq₁Cell) (eC₁ := w₁.eC) (hj₁ := hj₁)
      (eπ₂ := m₂.eπ) (eπ₂' := w₂.eπ') (sq₂ := sq₂Cell) (eC₂ := w₂.eC) (hj₂ := hj₂)
  exact ⟨c, c', hc, hcπ, hcπ', hcf, hBC, hBC'⟩

end HodgeAtoms.Stack

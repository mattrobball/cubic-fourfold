module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftClassesRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.lift_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.restriction_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.lift_witness_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftComparisonSquare.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.IsomorphismClasses

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] uliftCategory _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe u

local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Compatibility of the lift bijection `evaluate` with restriction along a morphism of
square-zero lifting tests and the induced map between thickened curve models. -/
theorem stableMapCotangentComparisonLiftMap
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
    (hEval : ∀ t : SquareZeroLiftingTest p b,
      stableMapEvaluateFormula y p q b F hM hU TY t (models t.T t.g) (witnesses t)) :
    ∀ (t₁ t₂ : SquareZeroLiftingTest p b)
      (a : t₁.T.left ⟶ t₂.T.left) (a' : t₁.T' ⟶ t₂.T')
      (ha : a ≫ t₂.i = t₁.i ≫ a')
      (αg : Cell(schemeStack t₁.T.left, moduli.X;
        (schemeStackMap a).vcomp t₂.g.left, t₁.g.left))
      (αh' : Cell(schemeStack t₁.T', B; (schemeStackMap a').vcomp t₂.h', t₁.h'))
      (hγ : Bicategory.whiskerRight (B := SchPseudofunctor.{u}) αg.hom p ≫ t₁.γ.hom =
        (squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ).hom ≫
          Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap t₁.i) αh'.hom),
    ∀ (c' : (witnesses t₁).X' ⟶ (witnesses t₂).X')
      (hcπ' : c' ≫ (witnesses t₂).π' = (witnesses t₁).π' ≫ AlgSpace.ofScheme.map a')
      (hBC' : isTwoFibreProductBaseChangeMap q t₁.h' t₂.h' a' αh'
        (witnesses t₁).π' (witnesses t₂).π' (witnesses t₁).r' (witnesses t₂).r'
        (witnesses t₁).eπ' (witnesses t₂).eπ' c' hcπ'),
    let w₁ := witnesses t₁
    let w₂ := witnesses t₂
    let ρ₀ := squareZeroLiftClassesPullback ha p t₂.g.left t₂.h' t₂.γ
    let eDiag := squareZeroLiftingDiagramTwoIso t₁.i p
      ((schemeStackMap a).vcomp t₂.g.left) t₁.g.left
      ((schemeStackMap a').vcomp t₂.h') t₁.h'
      (squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ) t₁.γ
      αg αh' hγ
    let ρ := fun ℓ => liftClassesChangeDiagram
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
        (squareZeroLiftComparisonSquare t₁.i p)) eDiag (ρ₀ ℓ)
    ∀ ℓ : isomorphismClasses.obj (squareZeroLiftCategory t₂.i p
        ((t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))))
        ((t₂.h'.app ⟨op t₂.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T'))))
        (squareZeroFibreComparison t₂.i p t₂.g.left t₂.h' t₂.γ)),
      (w₁.evaluate (ρ ℓ)).val = c' ≫ (w₂.evaluate ℓ).val := by
  intro t₁ t₂ a a' ha αg αh' hγ c' hcπ' hBC' w₁ w₂ ρ₀ eDiag ρ ℓ
  let liftCat₁ := squareZeroLiftCategory t₁.i p
    ((t₁.g.left.app ⟨op t₁.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₁.T.left))))
    ((t₁.h'.app ⟨op t₁.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₁.T'))))
    (squareZeroFibreComparison t₁.i p t₁.g.left t₁.h' t₁.γ)
  let liftCat₂ := squareZeroLiftCategory t₂.i p
    ((t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))))
    ((t₂.h'.app ⟨op t₂.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T'))))
    (squareZeroFibreComparison t₂.i p t₂.g.left t₂.h' t₂.γ)
  let qℓ : Quotient (isIsomorphicSetoid liftCat₂.α) := ℓ
  let a₂ : liftCat₂.α := Quotient.out qℓ
  have hℓ : Quotient.mk (isIsomorphicSetoid liftCat₂.α) a₂ = ℓ := Quotient.out_eq qℓ
  rw [← hℓ]
  let M := moduli.X
  let D₂ := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    (squareZeroLiftComparisonSquare t₂.i p)
  let D₁ := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    (squareZeroLiftComparisonSquare t₁.i p)
  let dRestr :=
    (squareZeroLiftingDiagramRestriction ha p).obj
      ⟨(t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))),
       (t₂.h'.app ⟨op t₂.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T'))),
       squareZeroFibreComparison t₂.i p t₂.g.left t₂.h' t₂.γ⟩
  let bObj : CategoricalPullback D₁ ((Functor.const (Discrete PUnit.{1})).obj dRestr) :=
    ⟨((M.toSchPseudofunctor.map (Quiver.Hom.op a').toLoc).toFunctor).obj a₂.fst,
     a₂.snd,
     ((squareZeroLiftComparisonRestrictionIso ha p).app a₂.fst).symm ≪≫
       (squareZeroLiftingDiagramRestriction ha p).mapIso a₂.iso⟩
  let e := squareZeroLiftingDiagramEvaluationIso ha p t₂.g.left t₂.h' t₂.γ
  let a₁ : liftCat₁.α :=
    ⟨bObj.fst, bObj.snd, (bObj.iso ≪≫ e) ≪≫ eDiag⟩
  have hρ : ρ (Quotient.mk (isIsomorphicSetoid liftCat₂.α) a₂) =
      Quotient.mk (isIsomorphicSetoid liftCat₁.α) a₁ := by
    dsimp only [ρ, ρ₀, squareZeroLiftClassesPullback]
    rw [squareZeroLiftClassesRestriction_mk ha p
      ((t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))))
      ((t₂.h'.app ⟨op t₂.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T'))))
      (squareZeroFibreComparison t₂.i p t₂.g.left t₂.h' t₂.γ) a₂]
    let F₁ := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
      (squareZeroLiftComparisonSquare t₁.i p)
    exact (congrArg (liftClassesChangeDiagram F₁ eDiag)
        (Functor.isomorphismClasses_map_mk _ _)).trans
      (Functor.isomorphismClasses_map_mk _ _)
  rw [hρ]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext Vop
  apply ConcreteCategory.hom_ext
  intro x
  let V := Vop.unop
  let x' := c'.hom.app (op V) x
  let wx₁ := (w₁.r'.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk x))
  let wx₂ := (w₂.r'.app ⟨op V⟩).toFunctor.obj (ULift.up (Discrete.mk x'))
  let v₁ : V ⟶ t₁.T' := wx₁.snd.down.as
  have hvwx₂ : wx₂.snd.down.as = v₁ ≫ a' := by
    have h₁ := liftWitness_snd_eq_pi' y p q b F hM hU TY w₁ V x
    have h₂ := liftWitness_snd_eq_pi' y p q b F hM hU TY w₂ V x'
    have hc := congrArg (fun f : w₁.X' ⟶ AlgSpace.ofScheme.obj t₂.T' =>
      (f.hom.app (op V)) x) hcπ'
    have hc' : w₂.π'.hom.app (op V) x' = (w₁.π'.hom.app (op V) x) ≫ a' := by
      simpa [x', AlgSpace.ofScheme_map_hom] using hc
    calc wx₂.snd.down.as = w₂.π'.hom.app (op V) x' := by simpa using h₂
      _ = (w₁.π'.hom.app (op V) x) ≫ a' := hc'
      _ = v₁ ≫ a' := by rw [← h₁]
  rw [isTwoFibreProductBaseChangeMap_iff] at hBC'
  extract_lets rP₁ πP₁ rP₂ πP₂ cS ecT rhsCell at hBC'
  rcases hBC' with ⟨ecE', hEc'⟩
  let eC₀ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ecE' ⟨op V⟩)).app
    (ULift.up (Discrete.mk x))
  let eC : wx₁.fst ≅ wx₂.fst := eC₀.symm
  let η₁ : (p.app ⟨op t₁.T'⟩).toFunctor.obj a₁.fst ≅
      (t₁.h'.app ⟨op t₁.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₁.T'))) :=
    Functor.mapIso (CategoricalPullback.π₂
      (F := (p.app ⟨op t₁.T.left⟩).toFunctor)
      (G := (B.toSchPseudofunctor.map t₁.i.op.toLoc).toFunctor)) a₁.iso
  let η₂ : (p.app ⟨op t₂.T'⟩).toFunctor.obj a₂.fst ≅
      (t₂.h'.app ⟨op t₂.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T'))) :=
    Functor.mapIso (CategoricalPullback.π₂
      (F := (p.app ⟨op t₂.T.left⟩).toFunctor)
      (G := (B.toSchPseudofunctor.map t₂.i.op.toLoc).toFunctor)) a₂.iso
  let ept₁ : ((schemeStack t₁.T').toSchPseudofunctor.map v₁.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 t₁.T'))) ≅ wx₁.snd :=
    eqToIso (congrArg (fun u : V ⟶ t₁.T' => ULift.up (Discrete.mk u)) (Category.comp_id v₁))
  let ept₂' (v : V ⟶ t₂.T') (hv : v = wx₂.snd.down.as) :
      ((schemeStack t₂.T').toSchPseudofunctor.map (Quiver.Hom.op v).toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 t₂.T'))) ≅ wx₂.snd :=
    eqToIso (congrArg (fun u : V ⟶ t₂.T' => ULift.up (Discrete.mk u))
      ((Category.comp_id v).trans hv))
  let cell₂' := fun (v : V ⟶ t₂.T') (hv : v = wx₂.snd.down.as) =>
    (Cat.Hom.toNatIso (p.naturality (Quiver.Hom.op v).toLoc)).app a₂.fst ≪≫
      (B.toSchPseudofunctor.map (Quiver.Hom.op v).toLoc).toFunctor.mapIso η₂ ≪≫
      ((Cat.Hom.toNatIso (t₂.h'.naturality (Quiver.Hom.op v).toLoc)).app
        (ULift.up (Discrete.mk (𝟙 t₂.T')))).symm ≪≫
      (t₂.h'.app ⟨op V⟩).toFunctor.mapIso (ept₂' v hv) ≪≫ wx₂.iso.symm
  let point₂' (v : V ⟶ t₂.T') (hv : v = wx₂.snd.down.as) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj ⟨op V⟩ :=
    ⟨((M.toSchPseudofunctor.map (Quiver.Hom.op v).toLoc).toFunctor).obj a₂.fst, wx₂.fst,
      cell₂' v hv⟩
  let cell₁ := (Cat.Hom.toNatIso (p.naturality v₁.op.toLoc)).app a₁.fst ≪≫
    (B.toSchPseudofunctor.map v₁.op.toLoc).toFunctor.mapIso η₁ ≪≫
    ((Cat.Hom.toNatIso (t₁.h'.naturality v₁.op.toLoc)).app
      (ULift.up (Discrete.mk (𝟙 t₁.T')))).symm ≪≫
    (t₁.h'.app ⟨op V⟩).toFunctor.mapIso ept₁ ≪≫ wx₁.iso.symm
  let point₁ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj ⟨op V⟩ :=
    ⟨((M.toSchPseudofunctor.map v₁.op.toLoc).toFunctor).obj a₁.fst, wx₁.fst, cell₁⟩
  let point₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj ⟨op V⟩ :=
    point₂' wx₂.snd.down.as rfl
  let I₁ : (schemeStack t₁.T').toSchPseudofunctor.obj ⟨op t₁.T'⟩ :=
    ULift.up (Discrete.mk (𝟙 t₁.T'))
  let I₂ : (schemeStack t₂.T').toSchPseudofunctor.obj ⟨op t₂.T'⟩ :=
    ULift.up (Discrete.mk (𝟙 t₂.T'))
  let A := schemeStackMap a'
  let R := (B.toSchPseudofunctor.map v₁.op.toLoc).toFunctor
  let U := (t₂.h'.app ⟨op V⟩).toFunctor
  let W := ((schemeStack t₂.T').toSchPseudofunctor.map v₁.op.toLoc).toFunctor
  let d : wx₂.snd ⟶ (A.app ⟨op V⟩).toFunctor.obj wx₁.snd :=
    (ecT.hom.as.app ⟨op V⟩).toNatTrans.app (ULift.up (Discrete.mk x))
  let z := (αh'.hom.as.app ⟨op V⟩).toNatTrans
  have hc : (q.app ⟨op V⟩).toFunctor.map eC₀.hom ≫ wx₁.iso.hom =
      wx₂.iso.hom ≫ U.map d ≫ z.app wx₁.snd := by
    have h := congrArg (fun k => (k.as.app ⟨op V⟩).toNatTrans.app
      (ULift.up (Discrete.mk x))) hEc'
    let k := (ecE'.hom.as.app ⟨op V⟩).toNatTrans.app (ULift.up (Discrete.mk x))
    change (q.app ⟨op V⟩).toFunctor.map k ≫ 𝟙 _ ≫ wx₁.iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 _ ≫ wx₂.iso.hom ≫ 𝟙 _ ≫ 𝟙 _ ≫ U.map d ≫ 𝟙 _ ≫ z.app wx₁.snd at h
    simp only [eC₀, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    simpa only [Category.id_comp, Category.comp_id] using h
  let K := (αh'.hom.as.app ⟨op t₁.T'⟩).toNatTrans.app I₁
  let J := ((schemeStack t₁.T').toSchPseudofunctor.map v₁.op.toLoc).toFunctor.obj I₁
  have hα : R.map K ≫ (t₁.h'.naturality v₁.op.toLoc).inv.toNatTrans.app I₁ =
      (t₂.h'.naturality v₁.op.toLoc).inv.toNatTrans.app ((A.app ⟨op t₁.T'⟩).toFunctor.obj I₁) ≫
      U.map ((A.naturality v₁.op.toLoc).inv.toNatTrans.app I₁) ≫ z.app J := by
    have h := congrArg (fun k => k.toNatTrans.app I₁) (αh'.hom.as.naturality v₁.op.toLoc)
    change z.app J ≫ (t₁.h'.naturality v₁.op.toLoc).hom.toNatTrans.app I₁ =
      ((A.vcomp t₂.h').naturality v₁.op.toLoc).hom.toNatTrans.app I₁ ≫ R.map K at h
    erw [← Category.assoc, ← Pseudofunctor.StrongTrans.comp_naturality_inv_app]
    have square {X Y Z T : B.toSchPseudofunctor.obj ⟨op V⟩}
        (m : X ≅ Y) (n : Z ≅ T) (u : X ⟶ Z) (v : Y ⟶ T)
        (comm : u ≫ n.hom = m.hom ≫ v) : v ≫ n.inv = m.inv ≫ u := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (m.inv_comp_eq.mpr comm).symm
    exact square ((Cat.Hom.toNatIso ((A.vcomp t₂.h').naturality v₁.op.toLoc)).app I₁)
      ((Cat.Hom.toNatIso (t₁.h'.naturality v₁.op.toLoc)).app I₁) (z.app J) (R.map K) h
  let j : (A.app ⟨op t₁.T'⟩).toFunctor.obj I₁ ≅
      ((schemeStack t₂.T').toSchPseudofunctor.map a'.op.toLoc).toFunctor.obj I₂ :=
    eqToIso (congrArg (fun f : t₁.T' ⟶ t₂.T' => ULift.up (Discrete.mk f))
      ((Category.id_comp a').trans (Category.comp_id a').symm))
  have hη : η₁.hom = (p.naturality a'.op.toLoc).hom.toNatTrans.app a₂.fst ≫
      (B.toSchPseudofunctor.map a'.op.toLoc).toFunctor.map η₂.hom ≫
      (t₂.h'.naturality a'.op.toLoc).inv.toNatTrans.app I₂ ≫
      (t₂.h'.app ⟨op t₁.T'⟩).toFunctor.map j.inv ≫ K := by
    change (((((squareZeroLiftComparisonRestrictionIso ha p).inv.app a₂.fst).snd ≫
      ((squareZeroLiftingDiagramRestriction ha p).map a₂.iso.hom).snd) ≫ e.hom.snd) ≫
        (squareZeroLiftingDiagramTwoIso _ p _ _ _ _ _ _ αg αh' hγ).hom.snd) = _
    rw [squareZeroLiftComparisonRestrictionIso_inv_app_snd,
      squareZeroLiftingDiagramRestriction_map_snd, squareZeroLiftingDiagramTwoIso_hom_snd]
    simp only [Category.assoc]
    change _ ≫ _ ≫ (_ ≫ _) ≫ _ = _
    rw [Category.assoc]
    simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have aux : ∀ (v : V ⟶ t₂.T') (hv : v = wx₂.snd.down.as) (he : v = v₁ ≫ a'),
      Nonempty (point₁ ≅ point₂' v hv) := by
    intro v hv he
    subst he
    refine ⟨CategoricalPullback.mkIso
      (((Cat.Hom.toNatIso
        (M.toSchPseudofunctor.mapComp a'.op.toLoc v₁.op.toLoc)).app a₂.fst).symm)
      eC ?_⟩
    have hp := p.naturality_comp_hom_app a'.op.toLoc v₁.op.toLoc a₂.fst
    have ht := t₂.h'.naturality_comp_inv_app a'.op.toLoc v₁.op.toLoc I₂
    let m := B.toSchPseudofunctor.mapComp a'.op.toLoc v₁.op.toLoc
    have hm := NatIso.naturality_1 (Cat.Hom.toNatIso m) η₂.hom
    have hn := (t₂.h'.naturality v₁.op.toLoc).inv.toNatTrans.naturality j.inv
    have hz := z.naturality ept₁.hom
    have hd : ((schemeStack t₂.T').toSchPseudofunctor.mapComp a'.op.toLoc
        v₁.op.toLoc).inv.toNatTrans.app I₂ ≫ (ept₂' _ hv).hom ≫ d =
        W.map j.inv ≫ (A.naturality v₁.op.toLoc).inv.toNatTrans.app I₁ ≫
          (A.app ⟨op V⟩).toFunctor.map ept₁.hom := by
      exact Subsingleton.elim (α := (_ : ULift.{u + 1} (Discrete (V ⟶ t₂.T'))) ⟶ _) _ _
    have hd' := congrArg (fun k => U.map k ≫ z.app wx₁.snd) hd
    simp only [Functor.map_comp, Category.assoc] at hd'
    apply (cancel_mono ((q.app ⟨op V⟩).toFunctor.map eC₀.hom ≫ wx₁.iso.hom)).mp
    simp only [point₁, point₂', cell₂', cell₁, eC, Iso.trans_hom, Iso.symm_hom,
      Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.inv_hom_id, Category.comp_id, hc, Iso.inv_hom_id_assoc]
    erw [hp, ht, hη]
    simp only [Category.assoc, Functor.map_comp]
    erw [← Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
    erw [reassoc_of% hm, reassoc_of% hα, ← hz, reassoc_of% hn]
    erw [hd']
    rfl
  have hpointIso : point₁ ≅ point₂ :=
    (aux wx₂.snd.down.as rfl hvwx₂).some
  have he₁ := hEval t₁
  have he₂ := hEval t₂
  unfold stableMapEvaluateFormula at he₁ he₂
  have hEval₁ := he₁ a₁ V x
  have hEval₂ := he₂ a₂ V x'
  have hval : (w₁.evaluate (Quotient.mk (isIsomorphicSetoid liftCat₁.α) a₁)).val.hom.app (op V) x =
      (w₂.evaluate (Quotient.mk (isIsomorphicSetoid liftCat₂.α) a₂)).val.hom.app (op V) x' := by
    calc (w₁.evaluate (Quotient.mk (isIsomorphicSetoid liftCat₁.α) a₁)).val.hom.app (op V) x
        = ((F.app ⟨op V⟩).toFunctor.obj point₁).down.as :=
          ((congrArg (fun z => z.down.as) hEval₁).symm)
      _ = ((F.app ⟨op V⟩).toFunctor.obj point₂).down.as :=
          Pseudofunctor.ofPresheaf.eq_of_hom
            (P := yoneda.obj Y) ((F.app ⟨op V⟩).toFunctor.map hpointIso.hom)
      _ = (w₂.evaluate (Quotient.mk (isIsomorphicSetoid liftCat₂.α) a₂)).val.hom.app (op V) x' :=
          (congrArg (fun z => z.down.as) hEval₂)
  exact hval

end HodgeAtoms.Stack

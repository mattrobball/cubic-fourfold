module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.open_restriction_flat_inputs
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_restriction
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section

attribute [local instance] CategoryTheory.uliftCategory

/-- A 2-commuting square whose top map is a fibrewise equivalence and whose bottom map is the
identity morphism is 2-Cartesian. -/
theorem twoCartesianSquare_of_isFiberwiseEquiv_id
    {X Y B : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y B) (p' : StackInGroupoids.Hom X B)
    (s : StackInGroupoids.Hom X Y) (hs : s.IsFiberwiseEquiv)
    (e : (s ≫ p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅
      p' ≫ (𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor)) :
    ∃ sq : TwoCartesianSquare p (𝟙 B.toSchPseudofunctor : StackInGroupoids.Hom B B),
      sq.apex = X.toSchPseudofunctor ∧ HEq sq.fst s ∧ HEq sq.snd p' ∧ HEq sq.comm e := by
  refine ⟨{
    isGroupoidValued_source := Y.isGroupoid
    isGroupoidValued_target := B.isGroupoid
    isGroupoidValued_base := B.isGroupoid
    apex := X.toSchPseudofunctor
    fst := s
    snd := p'
    comm := e
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  let F := (p.app ⟨b⟩).toFunctor
  let G := ((𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor).app ⟨b⟩).toFunctor
  let sf := (s.app ⟨b⟩).toFunctor
  let p'f := (p'.app ⟨b⟩).toFunctor
  let et : sf ⋙ F ≅ p'f ⋙ G := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨b⟩)
  let Φ : ↑(X.toSchPseudofunctor.obj ⟨b⟩) ⥤ CategoricalPullback F G :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback F G
      (X.toSchPseudofunctor.obj ⟨b⟩)).obj
      { fst := sf, snd := p'f, iso := et }
  let Ψ : ↑(Y.toSchPseudofunctor.obj ⟨b⟩) ⥤ CategoricalPullback F G :=
    { obj := fun y => ⟨y, F.obj y, Iso.refl (F.obj y)⟩
      map := fun {y₁ y₂} f =>
        { fst := f
          snd := F.map f
          w := (Category.comp_id _).trans (Category.id_comp _).symm }
      map_id := fun y => by apply CategoricalPullback.hom_ext <;> simp
      map_comp := fun f g => by apply CategoricalPullback.hom_ext <;> simp }
  have : Ψ.Faithful :=
    { map_injective := fun {_ _} {_ _} h => congrArg CategoricalPullback.Hom.fst h }
  have : Ψ.Full :=
    { map_surjective := fun {y₁ y₂} f =>
        ⟨f.fst, CategoricalPullback.hom_ext rfl (by
          have hw := f.w
          dsimp [Ψ] at hw
          exact (Category.comp_id _).symm.trans (hw.trans (Category.id_comp _)))⟩ }
  have : Ψ.EssSurj :=
    { mem_essImage := fun z =>
        ⟨z.fst, ⟨CategoricalPullback.mkIso (Iso.refl z.fst) z.iso (by
          show F.map (𝟙 z.fst) ≫ z.iso.hom = (Iso.refl (F.obj z.fst)).hom ≫ G.map z.iso.hom
          rw [F.map_id, Category.id_comp]
          exact (Category.id_comp _).symm)⟩⟩ }
  have : Ψ.IsEquivalence := {}
  have : sf.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff s).mp hs b.unop
  have : (sf ⋙ Ψ).IsEquivalence := inferInstance
  have hIso : sf ⋙ Ψ ≅ Φ :=
    NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl (sf.obj x)) (et.app x)
        (by
          show F.map (𝟙 (sf.obj x)) ≫ (et.app x).hom =
            (Iso.refl (F.obj (sf.obj x))).hom ≫ G.map (et.app x).hom
          rw [F.map_id, Category.id_comp]
          exact (Category.id_comp _).symm))
      (by
        intro x₁ x₂ f
        apply CategoricalPullback.hom_ext
        · simp [Ψ, Φ, CategoricalPullback.mkIso,
            CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback]
        · simp only [Functor.comp_map, CategoricalPullback.comp_snd, Ψ, Φ,
            CategoricalPullback.mkIso,
            CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback]
          exact et.hom.naturality f)
  exact Functor.isEquivalence_of_iso hIso

end

attribute [local instance] smallEtaleHasDerivedCategory

/-- Given a fibrewise equivalence `s : L ⟶ Y` over `M'` (with `δ : s ≫ j' ≅ kL` and `kL`
representable étale), a relative perfect obstruction theory `N` on `Y` pulled back from `N_glob`
on `M'` with a marked cone witness `w`, there exist a pulled-back relative perfect obstruction
theory `D` on `L` and a marked cone witness `v` for `D` such that `D` is a pullback of `N_glob`
along `kL` and pushing the relative Behrend–Fantechi virtual class of `(D, v)` forward along `s`
recovers the class of `(N, w)`. -/
@[blueprint "forgetting_equiv_sum"]
theorem forgettingEquivSum
    {K : Type} [Field K]
    {M' Y L B' : StackOver (Spec (CommRingCat.of K))} {b' : ℤ} {r₁ r₀ : ℕ}
    (hM' : IsSeparatedDMFiniteType M')
    (hY : IsSeparatedDMFiniteType Y)
    (hL : IsSeparatedDMFiniteType L)
    (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p' : StackInGroupoids.Hom M'.X B'.X)
    (j' : StackOver.Hom Y M') (kL : StackOver.Hom L M') (s : StackOver.Hom L Y)
    (hwY : (j'.left ≫ p' : Y.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) ≫ B'.toBase =
      Y.toBase)
    (hwL : (kL.left ≫ p' : L.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) ≫ B'.toBase =
      L.toBase)
    (hsEquiv : s.left.IsFiberwiseEquiv)
    (hsProper : IsProperMorphismDMStacks hL hY s)
    (hsFlat : IsFlatMorphismDMStacks s.left)
    (hsPure : IsPureRelativeDimensionDMStacks s.left 0)
    (hkLEtale : IsRepresentableWith (HoldsViaSome @Etale) kL.left)
    (δ : (s.left ≫ j'.left : L.X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor) ≅ kL.left)
    (N_glob : RelativePerfectObstructionTheory p' hM'.1 hB'.1)
    (N : RelativePerfectObstructionTheory
      (j'.left ≫ p' : Y.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) hY.1 hB'.1)
    (pullN : N_glob.Pullback N j'.left
      (𝟙 B'.X.toSchPseudofunctor : B'.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor)
      (ρ_ (j'.left ≫ p' : Y.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor)).symm)
    (w : BehrendFantechiConeWitness hY hB'
      (Over.homMk (j'.left ≫ p' : Y.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) hwY)
      N r₁ r₀) :
    ∃ (D : RelativePerfectObstructionTheory
        (kL.left ≫ p' : L.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) hL.1 hB'.1)
      (v : BehrendFantechiConeWitness hL hB'
        (Over.homMk (kL.left ≫ p' : L.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) hwL)
        D r₁ r₀),
      Nonempty (N_glob.Pullback D kL.left
        (𝟙 B'.X.toSchPseudofunctor : B'.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor)
        (ρ_ (kL.left ≫ p' : L.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor)).symm) ∧
      chowProperPushforward K (b' + (r₀ : ℤ) - (r₁ : ℤ)) hL hY s hsProper
        (behrendFantechiVirtualClass hL hB'
          (Over.homMk (kL.left ≫ p' : L.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) hwL) D v) =
        behrendFantechiVirtualClass hY hB'
          (Over.homMk (j'.left ≫ p' : Y.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) hwY)
          N w := by
  let pY : StackOver.Hom Y B' :=
    Over.homMk (j'.left ≫ p' : Y.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) hwY
  let pL : StackOver.Hom L B' :=
    Over.homMk (kL.left ≫ p' : L.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor) hwL
  obtain ⟨R, hR_ge, hR_le, hR_f1, hR_f0, _eTerm, c, _hc_eq, hR_ranks⟩ :=
    N.exists_pulledBackResolution_termwise (hX' := hL.1) s.left
  let LkL := dmStackDerivedPullback kL.left hM'.1 hL.1
  let Lj' := dmStackDerivedPullback j'.left hM'.1 hY.1
  let Ls := dmStackDerivedPullback s.left hY.1 hL.1
  let cJS := dmDerivedPullbackCompIso j'.left s.left hM'.1 hY.1 hL.1
  let δtwoInv := dmEtaleDerivedTwoMorphism hM'.1 hL.1 δ.symm
  let QNglob := DerivedCategory.Q.obj N_glob.resolution
  let W : LkL.obj QNglob ≅ Ls.obj (DerivedCategory.Q.obj N.resolution) :=
    δtwoInv.app QNglob ≪≫ cJS.app QNglob ≪≫ Ls.mapIso pullN.comparison
  let mL : LkL.obj QNglob ≅ DerivedCategory.Q.obj R := W ≪≫ c
  obtain ⟨D, hDR, hDranks_iff, pullL, hcompL⟩ :=
    N_glob.exists_etaleRestrictionResolution kL.left hkLEtale R hR_ge hR_le hR_f1 hR_f0 mL
  have hDranks : D.HasRanks r₁ r₀ := (hDranks_iff r₁ r₀).1 (hR_ranks r₁ r₀ w.geometry.ranks)
  let s1 : L.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := s.left
  let j1 : Y.X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor := j'.left
  let k1 : L.X.toSchPseudofunctor ⟶ M'.X.toSchPseudofunctor := kL.left
  let p1 : M'.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor := p'
  let idB : B'.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor := 𝟙 B'.X.toSchPseudofunctor
  let fY : Y.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor := j1 ≫ p1
  let fL : L.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor := k1 ≫ p1
  let e_s : s1 ≫ fY ≅ fL ≫ idB :=
    (α_ s1 j1 p1).symm ≪≫ Bicategory.whiskerRightIso δ p1 ≪≫ (ρ_ fL).symm
  have hCompat : N.IsBaseChangeCompatible D s1 idB e_s := by
    let LN := N_glob.presentation.cotangentObject hM'.1 hB'.1
    let NglobToN :=
      (RelativeDmCotangentDescent hM'.1 hY.1 hB'.1 hB'.1 p1 fY j1 idB
        (ρ_ fY).symm N_glob.presentation N.presentation).val
    let NtoD :=
      (RelativeDmCotangentDescent hY.1 hL.1 hB'.1 hB'.1 fY fL s1 idB
        e_s N.presentation D.presentation).val
    let NglobToD :=
      (RelativeDmCotangentDescent hM'.1 hL.1 hB'.1 hB'.1 p1 fL k1 idB
        (ρ_ fL).symm N_glob.presentation D.presentation).val
    let eR : DerivedCategory.Q.obj R ≅ DerivedCategory.Q.obj D.resolution :=
      eqToIso (congrArg DerivedCategory.Q.obj hDR.symm)
    let cD : Ls.obj (DerivedCategory.Q.obj N.resolution) ≅ DerivedCategory.Q.obj D.resolution :=
      c ≪≫ eR
    have hmEq : pullL.comparison = mL ≪≫ eR := by
      have aux : ∀ {R' : CochainComplex _ ℤ} (h : R' = R)
          (cmp : LkL.obj QNglob ≅ DerivedCategory.Q.obj R'),
          HEq cmp mL → cmp = mL ≪≫ eqToIso (congrArg DerivedCategory.Q.obj h.symm) := by
        rintro _ rfl cmp hc
        rw [eq_of_heq hc]
        exact (Iso.trans_refl _).symm
      exact aux hDR pullL.comparison hcompL
    have hmComm : (mL ≪≫ eR).hom ≫ D.morphism = LkL.map N_glob.morphism ≫ NglobToD := by
      have h := pullL.commutes
      rw [hmEq] at h
      exact h
    let eComp : (s1 ≫ j1) ≫ p1 ≅ fL ≫ (idB ≫ idB) :=
      (α_ s1 j1 p1) ≪≫
        Bicategory.whiskerLeftIso s1 (ρ_ fY).symm ≪≫
        (α_ s1 fY idB).symm ≪≫
        Bicategory.whiskerRightIso e_s idB ≪≫
        (α_ fL idB idB)
    have hcellCoh :
        Bicategory.whiskerRightIso δ p1 ≪≫ (ρ_ fL).symm =
          eComp ≪≫ Bicategory.whiskerLeftIso fL (λ_ idB) := by
      apply Iso.ext
      simp only [eComp, Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
      have h1 : s1 ◁ (ρ_ fY).inv ≫ (α_ s1 fY idB).inv = (ρ_ (s1 ≫ fY)).inv := by
        bicategory
      have h2 : (ρ_ (fL ≫ idB)).inv ≫ (α_ fL idB idB).hom ≫ fL ◁ (λ_ idB).hom =
          𝟙 (fL ≫ idB) := by
        bicategory
      have hnat := Bicategory.rightUnitor_inv_naturality e_s.hom
      have h0 : (δ.hom ▷ p1) ≫ (ρ_ fL).inv = (α_ s1 j1 p1).hom ≫ e_s.hom := by
        change (δ.hom ▷ p1) ≫ (ρ_ fL).inv =
          (α_ s1 j1 p1).hom ≫ (α_ s1 j1 p1).inv ≫ (δ.hom ▷ p1) ≫ (ρ_ fL).inv
        exact (Iso.hom_inv_id_assoc (α_ s1 j1 p1) _).symm
      have hstep1 : (α_ s1 j1 p1).hom ≫ e_s.hom =
          (α_ s1 j1 p1).hom ≫ (e_s.hom ≫ 𝟙 (fL ≫ idB)) :=
        congrArg ((α_ s1 j1 p1).hom ≫ ·) (Category.comp_id e_s.hom).symm
      have hstep2 : (α_ s1 j1 p1).hom ≫ (e_s.hom ≫ 𝟙 (fL ≫ idB)) =
          (α_ s1 j1 p1).hom ≫ (e_s.hom ≫
            ((ρ_ (fL ≫ idB)).inv ≫ (α_ fL idB idB).hom ≫ fL ◁ (λ_ idB).hom)) :=
        congrArg (fun t => (α_ s1 j1 p1).hom ≫ (e_s.hom ≫ t)) h2.symm
      have hstep3 : (α_ s1 j1 p1).hom ≫ (e_s.hom ≫
            ((ρ_ (fL ≫ idB)).inv ≫ (α_ fL idB idB).hom ≫ fL ◁ (λ_ idB).hom)) =
          (α_ s1 j1 p1).hom ≫
            (((ρ_ (s1 ≫ fY)).inv ≫ (e_s.hom ▷ idB)) ≫
              (α_ fL idB idB).hom ≫ fL ◁ (λ_ idB).hom) := by
        simp only [Category.assoc]
        rw [reassoc_of% hnat]
      have hstep4 : (α_ s1 j1 p1).hom ≫
            (((ρ_ (s1 ≫ fY)).inv ≫ (e_s.hom ▷ idB)) ≫
              (α_ fL idB idB).hom ≫ fL ◁ (λ_ idB).hom) =
          ((α_ s1 j1 p1).hom ≫ s1 ◁ (ρ_ fY).inv ≫ (α_ s1 fY idB).inv ≫
            e_s.hom ▷ idB ≫ (α_ fL idB idB).hom) ≫ fL ◁ (λ_ idB).hom := by
        rw [← h1]
        simp only [Category.assoc]
      exact h0.trans (hstep1.trans (hstep2.trans (hstep3.trans hstep4)))
    have hDescComp := relativeDmCotangentDescent_comp hM'.1 hY.1 hL.1 hB'.1 hB'.1 hB'.1
      (f := p1) (f' := fY) (f'' := fL)
      (g := j1) (h := idB) (g' := s1) (h' := idB)
      (e := (ρ_ fY).symm) (e' := e_s)
      N_glob.presentation N.presentation D.presentation
    have hDescBot := relativeDmCotangentDescent_val_congr_bottom
      (hX := hM'.1) (hX' := hL.1) (hS := hB'.1) (hS' := hB'.1)
      (f := p1) (f' := fL) (g := s1 ≫ j1) (h := idB ≫ idB) (h' := idB)
      (e := eComp)
      (e' := eComp ≪≫ Bicategory.whiskerLeftIso fL (λ_ idB))
      (β := λ_ idB)
      N_glob.presentation D.presentation rfl
    have hDescLeft := relativeDmCotangentDescent_val_congr_left
      (hX := hM'.1) (hX' := hL.1) (hS := hB'.1) (hS' := hB'.1)
      (f := p1) (f' := fL) (g := s1 ≫ j1) (g' := k1) (h := idB)
      (e := eComp ≪≫ Bicategory.whiskerLeftIso fL (λ_ idB))
      (e' := (ρ_ fL).symm)
      (α := δ) N_glob.presentation D.presentation hcellCoh
    have hTwoInv : δtwoInv.hom.app LN ≫ (dmEtaleDerivedTwoMorphism hM'.1 hL.1 δ).hom.app LN =
        𝟙 (LkL.obj LN) :=
      (dmEtaleDerivedTwoMorphism_trans_app hM'.1 hL.1 δ.symm δ LN).symm.trans
        ((congrArg (fun x => (dmEtaleDerivedTwoMorphism hM'.1 hL.1 x).hom.app LN)
          (Iso.symm_self_id δ)).trans
          (dmEtaleDerivedTwoMorphism_refl_app hM'.1 hL.1 k1 LN))
    have hDescCore : NglobToD = δtwoInv.hom.app LN ≫ cJS.hom.app LN ≫ Ls.map NglobToN ≫ NtoD := by
      have hmid : (dmEtaleDerivedTwoMorphism hM'.1 hL.1 δ).hom.app LN ≫ NglobToD =
          cJS.hom.app LN ≫ Ls.map NglobToN ≫ NtoD :=
        hDescLeft.trans (hDescBot.symm.trans hDescComp)
      exact (Category.id_comp NglobToD).symm.trans
        ((congrArg (· ≫ NglobToD) hTwoInv.symm).trans
          ((Category.assoc _ _ _).trans (congrArg (δtwoInv.hom.app LN ≫ ·) hmid)))
    have hnatδ : δtwoInv.hom.app QNglob ≫
        (dmStackDerivedPullback (s1 ≫ j1) hM'.1 hL.1).map N_glob.morphism =
        LkL.map N_glob.morphism ≫ δtwoInv.hom.app LN :=
      (δtwoInv.hom.naturality N_glob.morphism).symm
    have hnatC : cJS.hom.app QNglob ≫ Ls.map (Lj'.map N_glob.morphism) =
        (dmStackDerivedPullback (s1 ≫ j1) hM'.1 hL.1).map N_glob.morphism ≫
          cJS.hom.app LN :=
      (cJS.hom.naturality N_glob.morphism).symm
    have hW_hom : W.hom = (δtwoInv.hom.app QNglob ≫ cJS.hom.app QNglob) ≫
        Ls.map pullN.comparison.hom := by
      change δtwoInv.hom.app QNglob ≫ (cJS.hom.app QNglob ≫ Ls.map pullN.comparison.hom) = _
      exact (Category.assoc _ _ _).symm
    have hR : W.hom ≫ (Ls.map N.morphism ≫ NtoD) = LkL.map N_glob.morphism ≫ NglobToD := by
      have h1 : Ls.map pullN.comparison.hom ≫ (Ls.map N.morphism ≫ NtoD) =
          Ls.map (Lj'.map N_glob.morphism) ≫ (Ls.map NglobToN ≫ NtoD) := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ NtoD) ((CategoryTheory.Functor.map_comp Ls _ _).symm.trans
            ((congrArg Ls.map pullN.commutes).trans
              (CategoryTheory.Functor.map_comp Ls _ _)))).trans
            (Category.assoc _ _ _))
      have h2 : cJS.hom.app QNglob ≫ Ls.map (Lj'.map N_glob.morphism) ≫ (Ls.map NglobToN ≫ NtoD) =
          (dmStackDerivedPullback (s1 ≫ j1) hM'.1 hL.1).map N_glob.morphism ≫
            (cJS.hom.app LN ≫ Ls.map NglobToN ≫ NtoD) := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hnatC).trans (Category.assoc _ _ _))
      have h3 : δtwoInv.hom.app QNglob ≫
            ((dmStackDerivedPullback (s1 ≫ j1) hM'.1 hL.1).map N_glob.morphism ≫
              (cJS.hom.app LN ≫ Ls.map NglobToN ≫ NtoD)) =
          LkL.map N_glob.morphism ≫ NglobToD := by
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) hnatδ).trans
            ((Category.assoc _ _ _).trans
              (congrArg (LkL.map N_glob.morphism ≫ ·) hDescCore.symm)))
      exact (congrArg (· ≫ _) hW_hom).trans
        ((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (δtwoInv.hom.app QNglob ≫ ·)
              ((congrArg (cJS.hom.app QNglob ≫ ·) h1).trans h2)).trans h3)))
    have hLhs : W.hom ≫ (cD.hom ≫ D.morphism) = LkL.map N_glob.morphism ≫ NglobToD :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ D.morphism) (Category.assoc _ _ _).symm).trans hmComm)
    refine ⟨cD, (cancel_epi W.hom).mp (hLhs.trans hR.symm)⟩
  have hConeL : D.ConeHypotheses hL hB' pL r₁ r₀ :=
    D.coneHypotheses_of_hasRanks hL hB' pL hDranks
  obtain ⟨v⟩ := relativeBehrendFantechiConePresentation hL hB' pL D hConeL
  obtain ⟨sq_s, hsqA, hsqF, hsqS, hsqC⟩ :=
    twoCartesianSquare_of_isFiberwiseEquiv_id pY.left pL.left s.left hsEquiv e_s
  have hFB := behrendFantechiVirtualClass_flatBaseChange (K := K)
    (X := Y) (X' := L) (B := B') (B' := B') (b := b') (b' := b') (r₁ := r₁) (r₀ := r₀) (s := 0)
    hY hL hB' hB' pY pL s (𝟙 (StackOver.toOver B')) e_s
    sq_s hsqA hsqF hsqS hsqC
    identity_isRepresentableWith_flat hsFlat hsPure (by omega)
    N D hCompat w v
  have hPush := chowProperPushforward_flatPullback_of_equiv hL hY s hsEquiv hsProper hsFlat hsPure
    (b' + (r₀ : ℤ) - (r₁ : ℤ)) (behrendFantechiVirtualClass hY hB' pY N w)
  refine ⟨D, v, ⟨pullL⟩, ?_⟩
  rw [← hFB]
  exact hPush

end HodgeAtoms.Stack

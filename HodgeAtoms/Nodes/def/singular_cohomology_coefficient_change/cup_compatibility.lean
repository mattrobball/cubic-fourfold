module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
@[expose] public section
open CategoryTheory MonoidalCategory
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- Coefficient change preserves the Alexander–Whitney cup product in singular cohomology. -/
@[blueprint "def.singular_cohomology_coefficient_change.cup_compatibility"]
theorem singularCoefficientChange_cup (T : TopCat.{0}) :
    let EU : ∀ (k : Type) [CommRing k] (n : ℕ),
        T.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
          (ModuleCat.of k (ULift.{0} k)) n ≅
        T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
      fun k _ n => (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (HodgeAtoms.singularCochainULiftIso k T).1
    let change : ∀ {k k' : Type} [CommRing k] [CommRing k'],
        (k →+* k') → (n : ℕ) →
        T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n →
        T.singularCohomology (ModuleCat.of k' k') k' (ModuleCat.of k' k') n :=
      fun {k k'} _ _ ψ n a =>
        (EU k' n).hom ((HodgeAtoms.singularCoefficientChange ψ T).1.2 n ((EU k n).inv a))
    let cup : ∀ (k : Type) [CommRing k] (p q : ℕ),
        T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p →
        T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q →
        T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (p + q) :=
      fun k _ p q a b => T.singularCup k (MonoidalCategory.leftUnitor (ModuleCat.of k k)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of k k)).hom p q (p + q) rfl a b
    ∀ {k k' : Type} [CommRing k] [CommRing k'] (ψ : k →+* k') (p q : ℕ)
      (a : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
      (b : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q),
      change ψ (p + q) (cup k p q a b) =
        cup k' p q (change ψ p a) (change ψ q b) := by
  intro EU change cup k k' _ _ ψ p q a b
  let R := ModuleCat.restrictScalars.{0} ψ
  let B := ModuleCat.of k k
  let BU := ModuleCat.of k (ULift.{0} k)
  let B' := ModuleCat.of k' k'
  let BU' := ModuleCat.of k' (ULift.{0} k')
  let D := T.singularCochainComplex B k B
  let DU := T.singularCochainComplex BU k BU
  let D' := T.singularCochainComplex B' k' B'
  let DU' := T.singularCochainComplex BU' k' BU'
  let Ek : DU ≅ D := (HodgeAtoms.singularCochainULiftIso k T).1
  let Ek' : DU' ≅ D' := (HodgeAtoms.singularCochainULiftIso k' T).1
  let c : DU ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj DU' :=
    (HodgeAtoms.singularCoefficientChange ψ T).1.1
  let Φ : D ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj D' :=
    Ek.inv ≫ c ≫ (R.mapHomologicalComplex (ComplexShape.up ℕ)).map Ek'.hom
  have hchange : ∀ (n : ℕ) (x : T.singularCohomology B k B n),
      change ψ n x =
        (HomologicalComplex.homologyMap Φ n ≫ ((D'.sc n).mapHomologyIso R).hom) x := by
    intro n x
    have hnat :
        HomologicalComplex.homologyMap
            ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map Ek'.hom) n ≫
          ((D'.sc n).mapHomologyIso R).hom =
        ((DU'.sc n).mapHomologyIso R).hom ≫
          R.map (HomologicalComplex.homologyMap Ek'.hom n) :=
      ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} k') (ComplexShape.up ℕ) n).map
          Ek'.hom) R
    have hcomp :
        HomologicalComplex.homologyMap Φ n ≫ ((D'.sc n).mapHomologyIso R).hom =
          HomologicalComplex.homologyMap Ek.inv n ≫
            (HodgeAtoms.singularCoefficientChange ψ T).1.2 n ≫
              R.map (HomologicalComplex.homologyMap Ek'.hom n) := by
      rw [(HodgeAtoms.singularCoefficientChange ψ T).2.2 n]
      simp only [Φ, HomologicalComplex.homologyMap_comp, Category.assoc, hnat]
      rfl
    rw [hcomp]
    rfl
  have hπ_iso : ∀ (n : ℕ),
      ((D'.sc n).map R).homologyπ ≫ ((D'.sc n).mapHomologyIso R).hom =
        ((D'.sc n).mapCyclesIso R).hom ≫ R.map (D'.sc n).homologyπ := by
    intro n
    set S := D'.sc n
    set hl := S.homologyData.left
    have e1 := hl.mapHomologyIso_eq R
    have e2 := hl.mapCyclesIso_eq R
    rw [e1, e2]
    change (S.map R).homologyπ ≫ ((hl.map R).homologyIso.hom ≫ R.map hl.homologyIso.inv) =
      ((hl.map R).cyclesIso.hom ≫ R.map hl.cyclesIso.inv) ≫ R.map S.homologyπ
    have h1 : (S.map R).homologyπ ≫ (hl.map R).homologyIso.hom =
        (hl.map R).cyclesIso.hom ≫ (hl.map R).π :=
      ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom _ _
    have h3 : R.map hl.π ≫ R.map hl.homologyIso.inv =
        R.map hl.cyclesIso.inv ≫ R.map S.homologyπ := by
      rw [← R.map_comp, ← R.map_comp,
        ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
    rw [← Category.assoc, h1, Category.assoc]
    exact (congrArg ((hl.map R).cyclesIso.hom ≫ ·) h3).trans (Category.assoc _ _ _).symm
  let mapCyc (n : ℕ) (z : D.cycles n) : D'.cycles n :=
    (((D'.sc n).mapCyclesIso R).hom) (HomologicalComplex.cyclesMap Φ n z)
  have hchange_π : ∀ (n : ℕ) (z : D.cycles n),
      change ψ n (D.homologyπ n z) = D'.homologyπ n (mapCyc n z) := by
    intro n z
    rw [hchange n]
    have h : D.homologyπ n ≫ HomologicalComplex.homologyMap Φ n ≫
          ((D'.sc n).mapHomologyIso R).hom =
        HomologicalComplex.cyclesMap Φ n ≫ ((D'.sc n).mapCyclesIso R).hom ≫
          R.map (D'.homologyπ n) := by
      rw [HomologicalComplex.homologyπ_naturality_assoc]
      exact congrArg (HomologicalComplex.cyclesMap Φ n ≫ ·) (hπ_iso n)
    exact ConcreteCategory.congr_hom h z
  have hmapCyc_i : ∀ (n : ℕ) (z : D.cycles n),
      (D'.iCycles n) (mapCyc n z) = (Φ.f n) ((D.iCycles n) z) := by
    intro n z
    have hi : ((D'.sc n).mapCyclesIso R).hom ≫ R.map (D'.iCycles n) =
        ((R.mapHomologicalComplex (ComplexShape.up ℕ)).obj D').iCycles n :=
      ShortComplex.mapCyclesIso_hom_iCycles (D'.sc n) R
    have h : HomologicalComplex.cyclesMap Φ n ≫ ((D'.sc n).mapCyclesIso R).hom ≫
          R.map (D'.iCycles n) = D.iCycles n ≫ Φ.f n := by
      rw [hi]
      exact HomologicalComplex.cyclesMap_i Φ n
    exact ConcreteCategory.congr_hom h z
  have hΦ_val : ∀ (n : ℕ) (f : ((TopCat.toSSet.obj T).chainComplex B).X n ⟶ B)
      (σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk n))),
      TauCeti.cochainValuesEquiv k' B' (TopCat.toSSet.obj T) n ((Φ.f n) f) σ =
        ψ (TauCeti.cochainValuesEquiv k B (TopCat.toSSet.obj T) n f σ) := by
    intro n f σ
    let g : ((TopCat.toSSet.obj T).chainComplex BU).X n ⟶ BU := (Ek.inv.f n) f
    let h : ((TopCat.toSSet.obj T).chainComplex BU').X n ⟶ BU' := (c.f n) g
    have hfg : (Ek.hom.f n) g = f := by
      have hinv : Ek.inv.f n ≫ Ek.hom.f n = 𝟙 _ := by
        rw [← HomologicalComplex.comp_f, Ek.inv_hom_id]; rfl
      exact ConcreteCategory.congr_hom hinv f
    have h1 : (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj T) σ ≫ f).hom 1 =
        ((SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj T) σ ≫ g).hom (ULift.up 1)).down := by
      rw [← hfg]
      exact (HodgeAtoms.singularCochainULiftIso k T).2 n g σ
    have h2 : ((SSet.ιChainComplex (R := BU') (TopCat.toSSet.obj T) σ ≫ h).hom
          (ULift.up 1)).down =
        ψ ((SSet.ιChainComplex (R := BU) (TopCat.toSSet.obj T) σ ≫ g).hom (ULift.up 1)).down :=
      (HodgeAtoms.singularCoefficientChange ψ T).2.1 n g σ
    have h3 : (SSet.ιChainComplex (R := B') (TopCat.toSSet.obj T) σ ≫
          ((Ek'.hom.f n) h : ((TopCat.toSSet.obj T).chainComplex B').X n ⟶ B')).hom 1 =
        ((SSet.ιChainComplex (R := BU') (TopCat.toSSet.obj T) σ ≫ h).hom (ULift.up 1)).down :=
      (HodgeAtoms.singularCochainULiftIso k' T).2 n h σ
    have hΦeq : ((Φ.f n) f : ((TopCat.toSSet.obj T).chainComplex B').X n ⟶ B') = (Ek'.hom.f n) h :=
      rfl
    have hlhs : TauCeti.cochainValuesEquiv k' B' (TopCat.toSSet.obj T) n ((Φ.f n) f) σ =
        (SSet.ιChainComplex (R := B') (TopCat.toSSet.obj T) σ ≫
          ((Ek'.hom.f n) h : ((TopCat.toSSet.obj T).chainComplex B').X n ⟶ B')).hom 1 :=
      (congrArg (fun x => TauCeti.cochainValuesEquiv k' B' (TopCat.toSSet.obj T) n x σ) hΦeq).trans
        (TauCeti.cochainValuesEquiv_apply k' B' (TopCat.toSSet.obj T) n ((Ek'.hom.f n) h) σ)
    have hrhs : TauCeti.cochainValuesEquiv k B (TopCat.toSSet.obj T) n f σ =
        (SSet.ιChainComplex (R := B) (TopCat.toSSet.obj T) σ ≫ f).hom 1 := by
      rw [TauCeti.cochainValuesEquiv_apply]
      rfl
    rw [hlhs, hrhs, h3, h2, h1]
  have hΦ_cup : ∀ (f : ((TopCat.toSSet.obj T).chainComplex B).X p ⟶ B)
      (g : ((TopCat.toSSet.obj T).chainComplex B).X q ⟶ B),
      ((Φ.f (p + q))
          (TauCeti.ChainComplex.cupCochain k (T.alexanderWhitneyDiagonal (λ_ B).inv) (λ_ B).hom
            p q (p + q) rfl f g) :
          ((TopCat.toSSet.obj T).chainComplex B').X (p + q) ⟶ B') =
        TauCeti.ChainComplex.cupCochain k' (T.alexanderWhitneyDiagonal (λ_ B').inv) (λ_ B').hom
          p q (p + q) rfl ((Φ.f p) f) ((Φ.f q) g) := by
    intro f g
    apply (TauCeti.cochainValuesEquiv k' B' (TopCat.toSSet.obj T) (p + q)).injective
    funext σ
    rw [hΦ_val (p + q),
      TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal T k p q (p + q) rfl f g σ,
      map_mul,
      TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal T k' p q (p + q) rfl
        ((Φ.f p) f) ((Φ.f q) g) σ,
      hΦ_val p f, hΦ_val q g]
  obtain ⟨za, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective D p a
  obtain ⟨zb, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective D q b
  have hcup_l :
      T.singularCup k (λ_ B).inv (λ_ B).hom p q (p + q) rfl (D.homologyπ p za) (D.homologyπ q zb) =
        D.homologyπ (p + q)
          (TauCeti.ChainComplex.cupCycles k (T.alexanderWhitneyDiagonal (λ_ B).inv) (λ_ B).hom
            p q (p + q) rfl za zb) :=
    TopCat.singularCup_homologyπ T k (λ_ B).inv (λ_ B).hom p q (p + q) rfl za zb
  have hcup_r :
      T.singularCup k' (λ_ B').inv (λ_ B').hom p q (p + q) rfl
          (D'.homologyπ p (mapCyc p za)) (D'.homologyπ q (mapCyc q zb)) =
        D'.homologyπ (p + q)
          (TauCeti.ChainComplex.cupCycles k' (T.alexanderWhitneyDiagonal (λ_ B').inv) (λ_ B').hom
            p q (p + q) rfl (mapCyc p za) (mapCyc q zb)) :=
    TopCat.singularCup_homologyπ T k' (λ_ B').inv (λ_ B').hom p q (p + q) rfl
      (mapCyc p za) (mapCyc q zb)
  have hic_l :
      D.iCycles (p + q)
          (TauCeti.ChainComplex.cupCycles k (T.alexanderWhitneyDiagonal (λ_ B).inv) (λ_ B).hom
            p q (p + q) rfl za zb) =
        TauCeti.ChainComplex.cupCochain k (T.alexanderWhitneyDiagonal (λ_ B).inv) (λ_ B).hom
          p q (p + q) rfl (D.iCycles p za) (D.iCycles q zb) :=
    TauCeti.ChainComplex.iCycles_cupCycles (T.alexanderWhitneyDiagonal (λ_ B).inv) (λ_ B).hom
      p q (p + q) rfl za zb
  have hic_r :
      D'.iCycles (p + q)
          (TauCeti.ChainComplex.cupCycles k' (T.alexanderWhitneyDiagonal (λ_ B').inv) (λ_ B').hom
            p q (p + q) rfl (mapCyc p za) (mapCyc q zb)) =
        TauCeti.ChainComplex.cupCochain k' (T.alexanderWhitneyDiagonal (λ_ B').inv) (λ_ B').hom
          p q (p + q) rfl (D'.iCycles p (mapCyc p za)) (D'.iCycles q (mapCyc q zb)) :=
    TauCeti.ChainComplex.iCycles_cupCycles (T.alexanderWhitneyDiagonal (λ_ B').inv) (λ_ B').hom
      p q (p + q) rfl (mapCyc p za) (mapCyc q zb)
  change change ψ (p + q)
      (T.singularCup k (λ_ B).inv (λ_ B).hom p q (p + q) rfl (D.homologyπ p za) (D.homologyπ q zb)) =
    T.singularCup k' (λ_ B').inv (λ_ B').hom p q (p + q) rfl
      (change ψ p (D.homologyπ p za)) (change ψ q (D.homologyπ q zb))
  rw [hcup_l, hchange_π, hchange_π, hchange_π, hcup_r]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [hmapCyc_i, hic_l, hic_r, hmapCyc_i, hmapCyc_i]
  exact hΦ_cup _ _

end HodgeAtoms


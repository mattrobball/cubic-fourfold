module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Algebra of normalized coordinates: a normalized map between duals comes from
`[v : 1]`. Step of `HodgeAtoms.centerSectionTranslationNormalization`. -/
@[blueprint "iritani_center_section_translation_normalization_algebra"]
theorem HodgeAtoms.centerSectionTranslationNormalizationAlgebra
    {Z : Scheme.{0}} (N : Z.Modules)
    (hN : Scheme.Modules.isFiniteLocallyFree Z N)
    (q : SheafOfModules.dual (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶
      SheafOfModules.dual (𝟙_ Z.Modules))
    (hq : (MonoidalClosed.pre
        (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶ 𝟙_ Z.Modules)).app
        (𝟙_ Z.Modules) ≫ q = 𝟙 _) :
    ∃ v : (𝟙_ Z.Modules) ⟶ N,
      q = (MonoidalClosed.pre
        (biprod.lift v (𝟙 (𝟙_ Z.Modules)) :
          (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)).app (𝟙_ Z.Modules) := by
  have hOflf : Scheme.Modules.isFiniteLocallyFree Z (𝟙_ Z.Modules) :=
    (Scheme.Modules.isFiniteLocallyFree Z).prop_unit
  have hSflf : Scheme.Modules.isFiniteLocallyFree Z
      (N ⊞ 𝟙_ Z.Modules : Z.Modules) := by
    have hprod : Scheme.Modules.isFiniteLocallyFree Z
        (N ⨯ 𝟙_ Z.Modules : Z.Modules) :=
      (Scheme.Modules.isFiniteLocallyFree Z).prop_prod N (𝟙_ Z.Modules) hN hOflf
    exact CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (CategoryTheory.Limits.biprod.isoProd N (𝟙_ Z.Modules)).symm hprod
  have hdualOflf : Scheme.Modules.isFiniteLocallyFree Z
      ((ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules)) :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual
      ⟨𝟙_ Z.Modules, hOflf⟩).property
  set q' : ((ihom (N ⊞ 𝟙_ Z.Modules : Z.Modules)).obj (𝟙_ Z.Modules)) ⟶
      ((ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules)) := q with hq'def
  have hq' : (MonoidalClosed.pre
        (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶
          𝟙_ Z.Modules)).app (𝟙_ Z.Modules) ≫ q' = 𝟙 _ := hq
  set eO := (Scheme.Modules.isFiniteLocallyFree Z).ι.mapIso
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso
      ⟨𝟙_ Z.Modules, hOflf⟩) with heOdef
  set eS := (Scheme.Modules.isFiniteLocallyFree Z).ι.mapIso
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso
      ⟨N ⊞ 𝟙_ Z.Modules, hSflf⟩) with heSdef
  set eDualO := (Scheme.Modules.isFiniteLocallyFree Z).ι.mapIso
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso
      ⟨(ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules), hdualOflf⟩) with heDualOdef
  have heO : eO.hom = TauCeti.doubleDualMap (𝟙_ Z.Modules) := by
    rw [heOdef, CategoryTheory.Functor.mapIso_hom]
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso_hom_hom
      ⟨𝟙_ Z.Modules, hOflf⟩
  have heS : eS.hom =
      TauCeti.doubleDualMap (N ⊞ 𝟙_ Z.Modules : Z.Modules) := by
    rw [heSdef, CategoryTheory.Functor.mapIso_hom]
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso_hom_hom
      ⟨N ⊞ 𝟙_ Z.Modules, hSflf⟩
  have heDualO : eDualO.hom =
      TauCeti.doubleDualMap ((ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules)) := by
    rw [heDualOdef, CategoryTheory.Functor.mapIso_hom]
    exact TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.evalIso_hom_hom
      ⟨(ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules), hdualOflf⟩
  have hnat : ∀ {A B : Z.Modules} (f : A ⟶ B),
      f ≫ TauCeti.doubleDualMap B =
        TauCeti.doubleDualMap A ≫
          (MonoidalClosed.pre ((MonoidalClosed.pre f).app (𝟙_ Z.Modules))).app
            (𝟙_ Z.Modules) :=
    fun f ↦ TauCeti.doubleDualMap_naturality f
  set w : (𝟙_ Z.Modules) ⟶ (N ⊞ 𝟙_ Z.Modules : Z.Modules) :=
    eO.hom ≫ (MonoidalClosed.pre q').app (𝟙_ Z.Modules) ≫ eS.inv with hwdef
  have hwdd : w ≫ TauCeti.doubleDualMap (N ⊞ 𝟙_ Z.Modules : Z.Modules) =
      TauCeti.doubleDualMap (𝟙_ Z.Modules) ≫
        (MonoidalClosed.pre q').app (𝟙_ Z.Modules) := by
    rw [← heS, ← heO]
    simp [hwdef, Category.assoc]
  have hcomp : (MonoidalClosed.pre q').app (𝟙_ Z.Modules) ≫
        (MonoidalClosed.pre ((MonoidalClosed.pre
          (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶
            𝟙_ Z.Modules)).app (𝟙_ Z.Modules))).app (𝟙_ Z.Modules) =
      𝟙 _ := by
    have h1 := congrArg (fun α => α.app (𝟙_ Z.Modules))
      (MonoidalClosed.pre_map ((MonoidalClosed.pre
        (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶
          𝟙_ Z.Modules)).app (𝟙_ Z.Modules)) q')
    rw [hq'] at h1
    simpa using h1.symm
  have hwsnd : w ≫ biprod.snd = 𝟙 (𝟙_ Z.Modules) := by
    apply (cancel_mono eO.hom).mp
    calc (w ≫ biprod.snd) ≫ eO.hom
        = (w ≫ TauCeti.doubleDualMap (N ⊞ 𝟙_ Z.Modules : Z.Modules)) ≫
            (MonoidalClosed.pre ((MonoidalClosed.pre
              (biprod.snd : (N ⊞ 𝟙_ Z.Modules : Z.Modules) ⟶
                𝟙_ Z.Modules)).app (𝟙_ Z.Modules))).app (𝟙_ Z.Modules) := by
          rw [Category.assoc, heO, hnat biprod.snd, ← Category.assoc]
      _ = TauCeti.doubleDualMap (𝟙_ Z.Modules) := by
          rw [hwdd, Category.assoc, hcomp]; simp
      _ = 𝟙 (𝟙_ Z.Modules) ≫ eO.hom := by rw [heO]; simp
  have hw : w = biprod.lift (w ≫ biprod.fst) (𝟙 (𝟙_ Z.Modules)) := by
    calc w = w ≫ (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) := by
          rw [biprod.total]; simp
      _ = (w ≫ biprod.fst) ≫ biprod.inl + (w ≫ biprod.snd) ≫ biprod.inr := by
          rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc]
      _ = (w ≫ biprod.fst) ≫ biprod.inl + biprod.inr := by
          rw [hwsnd]; simp
      _ = biprod.lift (w ≫ biprod.fst) (𝟙 (𝟙_ Z.Modules)) := by
          rw [biprod.lift_eq]; simp
  have hΦq : (MonoidalClosed.pre q').app (𝟙_ Z.Modules) =
      (MonoidalClosed.pre ((MonoidalClosed.pre w).app (𝟙_ Z.Modules))).app
        (𝟙_ Z.Modules) := by
    apply (cancel_epi eO.hom).mp
    rw [heO, ← hwdd, hnat w]
  have hfinal : q' ≫ TauCeti.doubleDualMap
        ((ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules)) =
      (MonoidalClosed.pre w).app (𝟙_ Z.Modules) ≫
        TauCeti.doubleDualMap ((ihom (𝟙_ Z.Modules)).obj (𝟙_ Z.Modules)) := by
    have h1 := hnat q'
    have h2 := hnat ((MonoidalClosed.pre w).app (𝟙_ Z.Modules))
    have h3 := congrArg
      (fun t => (MonoidalClosed.pre t).app (𝟙_ Z.Modules)) hΦq
    rw [h3] at h1
    exact h1.trans h2.symm
  have hΦw : (MonoidalClosed.pre w).app (𝟙_ Z.Modules) = q' := by
    apply (cancel_mono eDualO.hom).mp
    rw [heDualO]
    exact hfinal.symm
  refine ⟨w ≫ biprod.fst, ?_⟩
  rw [← hw]
  exact hΦw.symm

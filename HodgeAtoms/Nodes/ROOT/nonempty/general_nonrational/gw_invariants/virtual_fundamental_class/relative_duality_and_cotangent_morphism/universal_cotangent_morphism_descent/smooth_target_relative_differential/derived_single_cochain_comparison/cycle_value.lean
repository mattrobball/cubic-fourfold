module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

/-!
# The value on cycles of a map out of a derived functor

Let `K₁` be a complex whose cohomology is concentrated in degrees at most `d`, and let a map out of
the derived image of `K₁` be given by a cochain map `n`. On the class of a cycle of `K₁` in degree
`d`, the induced map on degree `d` cohomology is the class of the image of the cycle under `n`.
No exactness of the underlying functor is needed.
-/

public section

open CategoryTheory HomologicalComplex

namespace HodgeAtoms

section Single

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- The class of a cycle, as the map on cohomology induced by the map from the one-degree complex
which the cycle defines. -/
theorem singleHomology_map_mkHomFromSingle (d : ℤ) {K : CochainComplex A ℤ} {M : A}
    (φ : M ⟶ K.X d) (hφ : ∀ k, (ComplexShape.up ℤ).Rel d k → φ ≫ K.d d k = 0) :
    (DerivedCategory.singleFunctorCompHomologyFunctorIso A d).inv.app M ≫
        (DerivedCategory.homologyFunctor A d).map
          (DerivedCategory.Q.map (show (CochainComplex.singleFunctor A d).obj M ⟶ K from
            mkHomFromSingle φ hφ)) ≫
        (DerivedCategory.homologyFunctorFactors A d).hom.app K =
      K.liftCycles φ (d + 1) (by simp) (hφ _ (by simp)) ≫ K.homologyπ d := by
  let g : (single A (ComplexShape.up ℤ) d).obj M ⟶ K := mkHomFromSingle φ hφ
  have hσ : (DerivedCategory.singleFunctorCompHomologyFunctorIso A d).inv.app M ≫
      (DerivedCategory.homologyFunctorFactors A d).hom.app
        ((CochainComplex.singleFunctor A d).obj M) =
      (singleObjHomologySelfIso (ComplexShape.up ℤ) d M).inv := by
    have h : (DerivedCategory.singleFunctorCompHomologyFunctorIso A d).hom.app M =
        (DerivedCategory.homologyFunctorFactors A d).hom.app
          ((CochainComplex.singleFunctor A d).obj M) ≫
          (singleObjHomologySelfIso (ComplexShape.up ℤ) d M).hom := by
      simp [DerivedCategory.singleFunctorCompHomologyFunctorIso]
    refine (cancel_mono (singleObjHomologySelfIso (ComplexShape.up ℤ) d M).hom).1 ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg _ h.symm).trans ?_
    refine (Iso.inv_hom_id_app _ M).trans ?_
    exact (Iso.inv_hom_id _).symm
  have hnat : (DerivedCategory.homologyFunctor A d).map (DerivedCategory.Q.map g) ≫
      (DerivedCategory.homologyFunctorFactors A d).hom.app K =
      (DerivedCategory.homologyFunctorFactors A d).hom.app
        ((CochainComplex.singleFunctor A d).obj M) ≫ homologyMap g d :=
    (DerivedCategory.homologyFunctorFactors A d).hom.naturality g
  have hcyc : (singleObjCyclesSelfIso (ComplexShape.up ℤ) d M).inv ≫ cyclesMap g d =
      K.liftCycles φ (d + 1) (by simp) (hφ _ (by simp)) := by
    refine (cancel_mono (K.iCycles d)).1 ?_
    rw [Category.assoc, cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc, liftCycles_i]
    simp [g]
  refine (congrArg _ hnat).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ homologyMap g d) hσ).trans ?_
  rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality,
    ← Category.assoc, hcyc]

/-- A map between two one-degree complexes is determined by its map on cohomology. -/
theorem singleFunctor_hom_ext_homology (d : ℤ) {M N : A}
    {f g : (DerivedCategory.singleFunctor A d).obj M ⟶ (DerivedCategory.singleFunctor A d).obj N}
    (h : (DerivedCategory.homologyFunctor A d).map f =
      (DerivedCategory.homologyFunctor A d).map g) : f = g := by
  obtain ⟨f, rfl⟩ := (DerivedCategory.singleFunctor A d).map_surjective f
  obtain ⟨g, rfl⟩ := (DerivedCategory.singleFunctor A d).map_surjective g
  have e := DerivedCategory.singleFunctorCompHomologyFunctorIso A d
  exact congrArg _ (((NatIso.naturality_1 e f).symm.trans
    (congrArg (fun k => e.inv.app M ≫ k ≫ e.hom.app N) h)).trans (NatIso.naturality_1 e g))

end Single

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) (d : ℤ)
    {K₁ : CochainComplex A ℤ} {K₂ : CochainComplex B ℤ}
    (n : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁ ⟶ K₂)

/-- The image of the cycles in degree `d` under a cochain map again consists of cycles. -/
theorem map_iCycles_comp_d (k : ℤ) :
    (F.map (K₁.iCycles d) ≫ n.f d) ≫ K₂.d d k = 0 := by
  have h := n.comm d k
  refine (Category.assoc _ _ _).trans ((congrArg _ h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  have h2 : F.map (K₁.iCycles d) ≫
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁).d d k = 0 :=
    (F.map_comp _ _).symm.trans ((congrArg F.map (K₁.iCycles_d d k)).trans (F.map_zero _ _))
  rw [h2, Limits.zero_comp]

/-- The comparison map on one-degree complexes, followed by the map given by the images of cycles,
is the derived image of the inclusion of the cycles followed by the comparison and the cochain
map. -/
theorem derivedSingleCochainComparison_cycles :
    L.map (DerivedCategory.Q.map (show (CochainComplex.singleFunctor A d).obj (K₁.cycles d) ⟶ K₁
        from mkHomFromSingle (K₁.iCycles d) (fun k _ => K₁.iCycles_d d k))) ≫
        α.app K₁ ≫ DerivedCategory.Q.map n =
      derivedSingleCochainComparison F L α d (K₁.cycles d) ≫
        DerivedCategory.Q.map (show (CochainComplex.singleFunctor B d).obj
          (F.obj (K₁.cycles d)) ⟶ K₂ from
          mkHomFromSingle (F.map (K₁.iCycles d) ≫ n.f d)
            (fun k _ => map_iCycles_comp_d F d n k)) := by
  let ι : (single A (ComplexShape.up ℤ) d).obj (K₁.cycles d) ⟶ K₁ :=
    mkHomFromSingle (K₁.iCycles d) (fun k _ => K₁.iCycles_d d k)
  let ζ : (single B (ComplexShape.up ℤ) d).obj (F.obj (K₁.cycles d)) ⟶ K₂ :=
    mkHomFromSingle (F.map (K₁.iCycles d) ≫ n.f d) (fun k _ => map_iCycles_comp_d F d n k)
  have hζ : (singleMapHomologicalComplex F (ComplexShape.up ℤ) d).inv.app (K₁.cycles d) ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map ι ≫ n = ζ := by
    refine from_single_hom_ext ?_
    simp only [comp_f, singleMapHomologicalComplex_inv_app_self, ζ, mkHomFromSingle_f,
      Category.assoc]
    refine congrArg _ ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ n.f d) ?_)
    refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
    simp [ι]
  have hc : (F.mapHomologicalComplex (ComplexShape.up ℤ)).map ι ≫ n =
      (singleMapHomologicalComplex F (ComplexShape.up ℤ) d).hom.app (K₁.cycles d) ≫ ζ := by
    rw [← hζ, Iso.hom_inv_id_app_assoc]
  have hα : L.map (DerivedCategory.Q.map ι) ≫ α.app K₁ =
      α.app ((CochainComplex.singleFunctor A d).obj (K₁.cycles d)) ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map ι) :=
    α.naturality ι
  rw [derivedSingleCochainComparison_eq_public]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ DerivedCategory.Q.map n) hα).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg _ ?_
  exact (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map hc).trans (DerivedCategory.Q.map_comp _ _))

/-- **Value on cycles.** Suppose the degree `d` cohomology of the derived image of `K₁` is
identified with the image of the degree `d` cohomology of `K₁` by the comparison on one-degree
complexes. Then the map on cohomology given by a cochain map `n` sends the class of a cycle of `K₁`
to the class of its image under `n`. -/
@[blueprint "derived_functor_map_value_on_cycles"]
theorem derivedFunctor_map_value_on_cycles
    (q : DerivedCategory.Q.obj K₁ ⟶ (DerivedCategory.singleFunctor A d).obj
      ((DerivedCategory.homologyFunctor A d).obj (DerivedCategory.Q.obj K₁)))
    (hq : (DerivedCategory.homologyFunctor A d).map q ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso A d).hom.app _ = 𝟙 _)
    (t : (DerivedCategory.homologyFunctor B d).obj (L.obj (DerivedCategory.Q.obj K₁)) ≅
      F.obj ((DerivedCategory.homologyFunctor A d).obj (DerivedCategory.Q.obj K₁)))
    (ht : t.hom = (DerivedCategory.homologyFunctor B d).map
        (L.map q ≫ derivedSingleCochainComparison F L α d _) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso B d).hom.app _)
    [Epi ((DerivedCategory.homologyFunctor B d).map
      (derivedSingleCochainComparison F L α d (K₁.cycles d)))] :
    F.map (K₁.homologyπ d ≫ (DerivedCategory.homologyFunctorFactors A d).inv.app K₁) ≫ t.inv ≫
        (DerivedCategory.homologyFunctor B d).map (α.app K₁ ≫ DerivedCategory.Q.map n) ≫
          (DerivedCategory.homologyFunctorFactors B d).hom.app K₂ =
      K₂.liftCycles (F.map (K₁.iCycles d) ≫ n.f d) (d + 1) (by simp)
        (map_iCycles_comp_d F d n (d + 1)) ≫ K₂.homologyπ d := by
  let HA := DerivedCategory.homologyFunctor A d
  let HB := DerivedCategory.homologyFunctor B d
  let SA := DerivedCategory.singleFunctor A d
  let SB := DerivedCategory.singleFunctor B d
  let σA := DerivedCategory.singleFunctorCompHomologyFunctorIso A d
  let σB := DerivedCategory.singleFunctorCompHomologyFunctorIso B d
  let sc := derivedSingleCochainComparison F L α d
  let m : SA.obj (K₁.cycles d) ⟶ DerivedCategory.Q.obj K₁ :=
    DerivedCategory.Q.map (show (CochainComplex.singleFunctor A d).obj (K₁.cycles d) ⟶ K₁
        from mkHomFromSingle (K₁.iCycles d) (fun k _ => K₁.iCycles_d d k))
  let ζ : SB.obj (F.obj (K₁.cycles d)) ⟶ DerivedCategory.Q.obj K₂ :=
    DerivedCategory.Q.map (show (CochainComplex.singleFunctor B d).obj
      (F.obj (K₁.cycles d)) ⟶ K₂ from
      mkHomFromSingle (F.map (K₁.iCycles d) ≫ n.f d) (fun k _ => map_iCycles_comp_d F d n k))
  let μ := α.app K₁ ≫ DerivedCategory.Q.map n
  have hm : L.map m ≫ μ = sc (K₁.cycles d) ≫ ζ := derivedSingleCochainComparison_cycles F L α d n
  let z : K₁.cycles d ⟶ HA.obj (DerivedCategory.Q.obj K₁) := σA.inv.app (K₁.cycles d) ≫ HA.map m
  have hz : z = K₁.homologyπ d ≫ (DerivedCategory.homologyFunctorFactors A d).inv.app K₁ := by
    have h1 := singleHomology_map_mkHomFromSingle d (K₁.iCycles d) (fun k _ => K₁.iCycles_d d k)
    have h2 : K₁.liftCycles (K₁.iCycles d) (d + 1) (by simp) (K₁.iCycles_d d _) =
        𝟙 (K₁.cycles d) := by
      refine (cancel_mono (K₁.iCycles d)).1 ?_
      rw [liftCycles_i, Category.id_comp]
    rw [h2, Category.id_comp] at h1
    refine (cancel_mono ((DerivedCategory.homologyFunctorFactors A d).hom.app K₁)).1 ?_
    refine (Category.assoc _ _ _).trans (h1.trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact ((congrArg (K₁.homologyπ d ≫ ·) ((DerivedCategory.homologyFunctorFactors A d).inv_hom_id_app K₁)).trans
      (Category.comp_id _)).symm
  have hmq : m ≫ q = SA.map z := by
    refine singleFunctor_hom_ext_homology d ?_
    refine (cancel_mono (σA.hom.app _)).1 ?_
    have h1 : HA.map (SA.map z) ≫ σA.hom.app _ = σA.hom.app _ ≫ z := σA.hom.naturality z
    refine (congrArg (· ≫ σA.hom.app _) (HA.map_comp m q)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg _ hq).trans ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ h1.symm)
    exact (Iso.hom_inv_id_app_assoc σA _ _).symm
  have hkey : HB.map (sc (K₁.cycles d)) ≫ σB.hom.app _ ≫ F.map z = HB.map (L.map m) ≫ t.hom := by
    have h2 : L.map (SA.map z) ≫ sc _ = sc _ ≫ SB.map (F.map z) :=
      derivedSingleCochainComparison_naturality_public F L α d z
    have h3 : HB.map (SB.map (F.map z)) ≫ σB.hom.app _ = σB.hom.app _ ≫ F.map z :=
      σB.hom.naturality (F.map z)
    have h4 : L.map m ≫ L.map q ≫ sc _ = sc _ ≫ SB.map (F.map z) := by
      rw [← h2, ← hmq, L.map_comp, Category.assoc]
    rw [ht]
    refine (congrArg _ h3.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ σB.hom.app _) ?_
    exact (HB.map_comp _ _).symm.trans ((congrArg HB.map h4.symm).trans (HB.map_comp _ _))
  have hval : F.map z ≫ t.inv ≫ HB.map μ = σB.inv.app _ ≫ HB.map ζ := by
    refine (cancel_epi (σB.hom.app (F.obj (K₁.cycles d)))).1 ?_
    refine Eq.trans ?_ (Iso.hom_inv_id_app_assoc σB _ _).symm
    refine (cancel_epi (HB.map (sc (K₁.cycles d)))).1 ?_
    have h5 := congrArg (· ≫ t.inv ≫ HB.map μ) hkey
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at h5
    refine h5.trans ?_
    exact (HB.map_comp _ _).symm.trans ((congrArg HB.map hm).trans (HB.map_comp _ _))
  rw [← hz]
  have h6 := singleHomology_map_mkHomFromSingle d (F.map (K₁.iCycles d) ≫ n.f d)
    (fun k _ => map_iCycles_comp_d F d n k)
  refine Eq.trans ?_ h6
  have h7 := congrArg (· ≫ (DerivedCategory.homologyFunctorFactors B d).hom.app K₂) hval
  simp only [Category.assoc] at h7
  exact h7

end HodgeAtoms

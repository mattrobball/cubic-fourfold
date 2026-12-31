module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.horizontal_differential
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.flasque_edge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.retained_summand_api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_top_sections_comparison_components
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.smooth_sheaf
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.smooth_integration
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.total_period.period_identity
import Mathlib.Algebra.Homology.ConcreteCategory
import Other.AlgebraicGeometry.Cohomology.SupportHypercohomology
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory Opposite TopologicalSpace
open ComplexShape (embeddingUpNatAdd embeddingUpNat embeddingUpIntGE)
open HomologicalComplex HomologicalComplex₂
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

local notation "Up" => ComplexShape.up ℕ

/-- A quasi-isomorphism of complexes induces an injection on hypercohomology. -/
private theorem hypercohomologyMap_injective_of_quasiIso
    (X : Over (Spec (CommRingCat.of ℂ)))
    {B B' : CochainComplex (AnalyticAdditiveSheaf X) ℤ} (f : B ⟶ B') [QuasiIso f] (n : ℤ) :
    Function.Injective (hypercohomologyMap X f n) := by
  letI : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
  haveI : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 inferInstance
  intro x y h
  apply (hypercohomologyAddEquivDerived X B n).injective
  have h' := congrArg (hypercohomologyAddEquivDerived X B' n) h
  rw [hypercohomologyAddEquivDerived_naturality, hypercohomologyAddEquivDerived_naturality] at h'
  exact (cancel_mono ((DerivedCategory.Q.map f)⟦n⟧')).1 h'

/-- A global cycle of `F` whose image under integration has the class of a given
hypercohomology class of `A` gives a lift of that class to `F`. -/
private theorem exists_hypercohomology_lift
    (X : Over (Spec (CommRingCat.of ℂ))) [IsIntegral X.left] [Smooth X.hom]
    {F A S : CochainComplex (AnalyticAdditiveSheaf X) ℤ} [CochainComplex.IsStrictlyGE S 0]
    (i : F ⟶ A) (τ : A ⟶ S) [QuasiIso τ] (flS : ∀ m, (S.X m).IsFlasque) (n : ℤ)
    (a : ℍ^n(X; A))
    (zF : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) F).X n)
    (hzF : ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) F).d n
      (n + 1)).hom zF = 0)
    (ha : ∀ z : (TopCat.Sheaf.globalSectionsComplexInt
          (TopCat.of (ComplexPoint X)) S).cycles n,
        (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) S).iCycles n z =
            (τ.f n).hom.app (op ⊤) ((i.f n).hom.app (op ⊤) zF) →
          hypercohomologyAddEquivGlobalSections X S 0 flS n (hypercohomologyMap X τ n a) =
            (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) S).homologyπ n z) :
    ∃ ζ : ℍ^n(X; F), a = hypercohomologyMap X i n ζ := by
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let 𝒢 := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  letI : 𝒢.Additive :=
    (fun (Z : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z).Additive)) T
  let Γ := 𝒢.mapHomologicalComplex (ComplexShape.up ℤ)
  let A₀ := TopCat.Sheaf.integerConstantSingleComplex (TopCat.of (ComplexPoint X))
  let ev := TopCat.Sheaf.homComplexSingleIntegerIsoGlobalSections (TopCat.of (ComplexPoint X)) F
  let w₀ := (ev.inv.f n) zF
  have hw₀ : CochainComplex.HomComplex.δ n (n + 1) w₀ = 0 :=
    (ConcreteCategory.congr_hom (ev.inv.comm n (n + 1)) zF).trans
      ((congrArg (ev.inv.f (n + 1)) hzF).trans (map_zero _))
  let wF : CochainComplex.HomComplex.Cocycle A₀ F n :=
    CochainComplex.HomComplex.Cocycle.mk w₀ (n + 1) rfl hw₀
  let hd := CochainComplex.HomComplex.leftHomologyData A₀ F n
  let cyc := hd.cyclesIso.inv wF
  have hcyc : (CochainComplex.HomComplex A₀ F).iCycles n cyc = w₀ :=
    ConcreteCategory.congr_hom hd.cyclesIso_inv_comp_iCycles wF
  have hπF : (CochainComplex.HomComplex.homologyAddEquiv A₀ F n).symm
        (CochainComplex.HomComplex.CohomologyClass.mk wF) =
      (CochainComplex.HomComplex A₀ F).homologyπ n cyc :=
    ConcreteCategory.congr_hom hd.π_comp_homologyIso_inv wF
  refine ⟨Localization.SmallShiftedHom.mk (analyticQuasiIsomorphisms X)
    ((constantIntegerSheafComplexIntIsoSingle X).hom ≫
      CochainComplex.HomComplex.Cocycle.equivHomShift.symm wF), ?_⟩
  apply hypercohomologyMap_injective_of_quasiIso X τ n
  apply (hypercohomologyAddEquivGlobalSections X S 0 flS n).injective
  -- The global cycle representing the image of the witness.
  let cF := HomologicalComplex.cyclesMap ev.hom n cyc
  let cA := HomologicalComplex.cyclesMap (Γ.map i) n cF
  let z := HomologicalComplex.cyclesMap (Γ.map τ) n cA
  have hcF : (Γ.obj F).iCycles n cF = zF := by
    have h1 : (Γ.obj F).iCycles n cF =
        ev.hom.f n ((CochainComplex.HomComplex A₀ F).iCycles n cyc) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ev.hom n) cyc
    rw [h1, hcyc]
    exact ConcreteCategory.congr_hom
      (congrArg (fun k => HomologicalComplex.Hom.f k n) ev.inv_hom_id) zF
  have hcA : (Γ.obj A).iCycles n cA = (Γ.map i).f n zF := by
    have h1 : (Γ.obj A).iCycles n cA = (Γ.map i).f n ((Γ.obj F).iCycles n cF) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (Γ.map i) n) cF
    rw [h1, hcF]
  have hz : (Γ.obj S).iCycles n z = (Γ.map τ).f n ((Γ.map i).f n zF) := by
    have h1 : (Γ.obj S).iCycles n z = (Γ.map τ).f n ((Γ.obj A).iCycles n cA) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (Γ.map τ) n) cA
    rw [h1, hcA]
  refine (ha z hz).trans ?_
  rw [cocycleClass_hypercohomologyMap, cocycleClass_hypercohomologyMap,
    hypercohomologyAddEquivGlobalSections_cocycleClass, cocycleEval_postcomp,
    cocycleEval_postcomp]
  have hF : HomologicalComplex.homologyMap ev.hom n
        ((CochainComplex.HomComplex.homologyAddEquiv A₀ F n).symm
          (CochainComplex.HomComplex.CohomologyClass.mk wF)) =
      (Γ.obj F).homologyπ n cF := by
    rw [hπF]
    exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ev.hom n) cyc
  refine Eq.symm ?_
  refine (congrArg (fun y => HomologicalComplex.homologyMap (Γ.map τ) n
    (HomologicalComplex.homologyMap (Γ.map i) n y)) hF).trans ?_
  refine (congrArg (HomologicalComplex.homologyMap (Γ.map τ) n)
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (Γ.map i) n) cF)).trans ?_
  exact ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (Γ.map τ) n) cA

/-- Integration of the section of one summand of the total complex is the sheafified
integration cochain of its form. -/
private theorem integration_of_summand_section {d : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
          ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
          ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
          ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b)))
    (q p : ℕ) (sK : ((K.X q).X p).obj.obj (op (⊤ : Opens Y)))
    (φ : TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) Y ℂ (p + q))
    (htform : (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat (TopCat.of Y) =>
        ↥(F'.obj.obj (op (⊤ : Opens Y)))) (hObj p q)) sK).val =
      TauCeti.SmoothForm.mpullback (Subtype.val : ↥(⊤ : Opens Y) → Y)
        (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := (⊤ : Opens Y))) φ) :
    ((dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal).f ((p + q : ℕ) : ℤ)).hom.app
        (op ⊤)
      ((K.ιTotal Up q p (p + q) (by dsimp; omega) ≫
        ((K.total Up).extendXIso embeddingUpNat (i := p + q) (i' := ((p + q : ℕ) : ℤ))
          (ComplexShape.embeddingUpNat_f _)).inv).hom.app (op ⊤) sK) =
    (((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso embeddingUpNat
        (i := p + q) (i' := ((p + q : ℕ) : ℤ)) (ComplexShape.embeddingUpNat_f _)).inv.hom.app
          (op ⊤))
      (((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of Y))
          AddCommGrpCat).unit.app (smoothCochainPresheaf (d := d) (Y := Y) (p + q))).app (op ⊤)
        ((TauCeti.integrationCochain (R := ℂ)
          (TauCeti.SmoothForm.mpullback (Subtype.val : ↥(⊤ : Opens Y) → Y)
            (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := ⊤)) φ).val).hom)) := by
  have hτι : (K.ιTotal Up q p (p + q) (by dsimp; omega) ≫
        ((K.total Up).extendXIso embeddingUpNat (i := p + q) (i' := ((p + q : ℕ) : ℤ))
          (ComplexShape.embeddingUpNat_f _)).inv) ≫
        (dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal).f ((p + q : ℕ) : ℤ) =
      dolbeaultIntegrationComponent K hObj q p ≫
        ((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso
          embeddingUpNat (i := p + q) (i' := ((p + q : ℕ) : ℤ))
            (ComplexShape.embeddingUpNat_f _)).inv := by
    have h1 := dolbeaultTotalIntegrationInt_f K hObj hVertical hHorizontal (p + q)
    have h2 := ι_dolbeaultTotalIntegrationNat_f K hObj hVertical hHorizontal q p (p + q)
      (Nat.add_comm q p)
    rw [h1, Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    rw [← Category.assoc]
    erw [h2]
    rw [eqToHom_refl, Category.comp_id]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun k => k.hom) hτι) (op ⊤)) sK).trans ?_
  refine congrArg (((smoothCochainSheafComplexNat (d := d) (Y := Y)).extendXIso embeddingUpNat
    (i := p + q) (i' := ((p + q : ℕ) : ℤ)) (ComplexShape.embeddingUpNat_f _)).inv.hom.app
      (op ⊤)) ?_
  refine (dolbeaultIntegrationComponent_app K hObj q p ⊤ sK).trans ?_
  exact congrArg (fun (θ : TauCeti.SmoothForm 𝓘(ℝ, Fin d → ℂ) ↥(⊤ : Opens Y) ℂ (p + q)) =>
    ((sheafificationAdjunction
      (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).unit.app
        (smoothCochainPresheaf (d := d) (Y := Y) (p + q))).app (op ⊤)
          (TauCeti.integrationCochain (R := ℂ) θ.val).hom) htform

/-- A section of one summand killed by both bicomplex differentials is killed by the total
differential. -/
private theorem map_ιTotal_total_d_eq_zero {C : Type*} [Category C] [Preadditive C]
    (G : C ⥤ AddCommGrpCat.{0}) [G.Additive] (K : HomologicalComplex₂ C Up Up) [K.HasTotal Up]
    (q p n : ℕ) (h : q + p = n) (s : G.obj ((K.X q).X p))
    (h1 : (G.map ((K.d q (q + 1)).f p)).hom s = 0)
    (h2 : (G.map ((K.X q).d p (p + 1))).hom s = 0) :
    (G.map (K.ιTotal Up q p n h ≫ (K.total Up).d n (n + 1))).hom s = 0 := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq K _ (ComplexShape.up_mk q (q + 1) rfl) p (n + 1)
      (by dsimp; omega),
    HomologicalComplex₂.d₂_eq K _ q (ComplexShape.up_mk p (p + 1) rfl) (n + 1)
      (by dsimp; omega)]
  simp [ComplexShape.ε₁, ComplexShape.ε₂, ComplexShape.ε_up_ℕ, Units.smul_def,
    Functor.map_add, Functor.map_zsmul, h1, h2]

/-- A section killed by a differential stays killed after extending the complex. -/
private theorem map_extend_d_eq_zero {C : Type*} [Category C] [Preadditive C] [Limits.HasZeroObject C]
    (G : C ⥤ AddCommGrpCat.{0}) [G.Additive] {ι ι' : Type*} {c : ComplexShape ι}
    {c' : ComplexShape ι'} (M : HomologicalComplex C c) (e : c.Embedding c') (i j : ι) (i' j' : ι')
    (hi : e.f i = i') (hj : e.f j = j') {Z : C} (f : Z ⟶ M.X i) (y : G.obj Z)
    (h : (G.map (f ≫ M.d i j)).hom y = 0) :
    (G.map ((f ≫ (M.extendXIso e hi).inv) ≫ (M.extend e).d i' j')).hom y = 0 := by
  have h' : (f ≫ (M.extendXIso e hi).inv) ≫ (M.extend e).d i' j' =
      (f ≫ M.d i j) ≫ (M.extendXIso e hj).inv := by
    rw [HomologicalComplex.extend_d_eq M e hi hj]
    simp
  rw [h', G.map_comp]
  change (G.map _).hom ((G.map _).hom y) = 0
  rw [h, map_zero]

/-- A closed form of type `(p,q)` gives a global section of the `(q,p)` term of a Dolbeault
bicomplex which is killed by both differentials. -/
private theorem exists_summand_section {d : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    (K : HomologicalComplex₂ (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y)) Up Up)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
          ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
          ((dolbeaultSheafComplex (E := Fin d → ℂ) Y a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
          ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y a b)))
    (p q : ℕ) (φ : TauCeti.complexClosedForms 𝓘(ℝ, Fin d → ℂ) Y (p + q))
    (hType : TauCeti.SmoothForm.IsOfType φ.val
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) Y) p q) :
    ∃ sK : ((K.X q).X p).obj.obj (op (⊤ : Opens Y)),
      (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
          ↥(F'.obj.obj (op (⊤ : Opens Y)))) (hObj p q)) sK).val =
        TauCeti.SmoothForm.mpullback (Subtype.val : ↥(⊤ : Opens Y) → Y)
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := (⊤ : Opens Y))) φ.val ∧
      ((K.d q (q + 1)).f p).hom.app (op (⊤ : Opens Y)) sK = 0 ∧
      ((K.X q).d p (p + 1)).hom.app (op (⊤ : Opens Y)) sK = 0 := by
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) Y
  let I := sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
  let D := fun a => dolbeaultSheafComplex (E := Fin d → ℂ) Y a
  -- A closed form of type (p,q) is killed by both ∂ and ∂̄.
  have hclosed : TauCeti.mextDerivₗ 𝓘(ℝ, Fin d → ℂ) (p + q) φ.val = 0 := by
    exact (TauCeti.mem_complexClosedForms _ _).mp φ.property
  have hdel : J.del φ.val = 0 := by
    rw [hType.del_eq, hclosed]
    simp
  have hdelBar : J.delBar φ.val = 0 := by
    rw [hType.delBar_eq, hclosed]
    simp
  -- (2a) The global section of the `(K.X q).X p` summand corresponding to `φ`.
  have hSection :
      ∃ sK : ((K.X q).X p).obj.obj (Opposite.op (⊤ : Opens Y)),
        ∀ (x : Y) (v : Fin (p + q) → (Fin d → ℂ)),
          (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
            ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) (hObj p q)) sK).val.val
              ⟨x, trivial⟩ v = φ.val.val x v := by
    obtain ⟨eTop, heTop⟩ :=
      dolbeaultTopSectionsComparisonComponents (E := Fin d → ℂ) Y p
    have hTypeMem : φ.val ∈ (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        (Fin d → ℂ) Y).typeForms p q :=
      ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) Y).mem_typeForms
        p q φ.val).2 hType
    let formElem : (TauCeti.dolbeaultComplex (Fin d → ℂ) Y ℂ p).X q :=
      (TauCeti.dolbeaultComplexXIso (E := Fin d → ℂ) (M := Y) (F := ℂ) p q).inv
        ⟨φ.val, hTypeMem⟩
    let sG := (eTop q).inv formElem
    refine ⟨cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
      ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) (hObj p q)).symm sG, ?_⟩
    intro x v
    have hcast : cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
        ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) (hObj p q))
        (cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
          ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) (hObj p q)).symm sG) = sG := by
      simp [cast_cast]
    rw [hcast]
    have hpoint := heTop q sG x v
    have hhom : (eTop q).hom sG = formElem := by
      simp [sG]
    rw [hhom] at hpoint
    have hform : (TauCeti.dolbeaultComplexXIso (E := Fin d → ℂ) (M := Y) (F := ℂ)
        p q).hom formElem = ⟨φ.val, hTypeMem⟩ := by
      simp [formElem]
    rw [hform] at hpoint
    exact hpoint.symm
  obtain ⟨sK, hsK⟩ := hSection
  -- Transport of `HEq` morphism identities along object equalities, and its
  -- applied form on sections over the terminal open.
  have hEqOfHEq : ∀ {A A' B B' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y)} (hA : A = A') (hB : B = B')
      (f : A ⟶ B) (g : A' ⟶ B'), HEq f g →
      f = eqToHom hA ≫ g ≫ eqToHom hB.symm := by
    intro A A' B B' hA hB f g hfg
    subst hA
    subst hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq hfg
  have hAppOfHEq : ∀ {A A' B B' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y)} (hA : A = A') (hB : B = B')
      (f : A ⟶ B) (g : A' ⟶ B') (hfg : HEq f g)
      (s : A.obj.obj (Opposite.op (⊤ : Opens Y)))
      (t : A'.obj.obj (Opposite.op (⊤ : Opens Y))),
      t = cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
        ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) hA) s →
      f.hom.app (Opposite.op (⊤ : Opens Y)) s =
        cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
          ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) hB).symm
          (g.hom.app (Opposite.op (⊤ : Opens Y)) t) := by
    intro A A' B B' hA hB f g hfg s t ht
    subst hA
    subst hB
    rw [ht, eq_of_heq hfg]
    rfl
  -- The section `sK` transported to the Dolbeault side, as a type-`(p,q)` form
  -- on the terminal open; it is the restriction of `φ`.
  set t := cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
    ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) (hObj p q)) sK with ht_def
  let ξ : ↥((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
      ↥(⊤ : Opens Y)).typeForms (F := ℂ) p q) := t
  have htform : ξ.val = TauCeti.SmoothForm.mpullback (Subtype.val : ↥(⊤ : Opens Y) → Y)
      (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := (⊤ : Opens Y))) φ.val := by
    ext x v
    rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.mpullback_subtype_val_apply]
    exact hsK x.val v
  have hcast0 : ∀ {A A' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y)} (h : A = A'),
      cast (congrArg (fun F' : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of Y) =>
        ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) h)
        (0 : ↥(A.obj.obj (Opposite.op (⊤ : Opens Y)))) =
      (0 : ↥(A'.obj.obj (Opposite.op (⊤ : Opens Y)))) := by
    intro A A' h
    subst h
    rfl
  -- Vanishing of the two differentials applied to `sK`, in `K`-form.
  have hVertK : ((K.d q (q + 1)).f p).hom.app (Opposite.op (⊤ : Opens Y)) sK = 0 := by
    have h1 := hAppOfHEq (hObj p q) (hObj p (q + 1)) _ _ (hVertical p q) sK t rfl
    rw [h1]
    have h2 : ((I.map ((D p).d q (q + 1))).hom.app (Opposite.op (⊤ : Opens Y))) t = 0 := by
      change ((D p).d q (q + 1)).hom.app (Opposite.op (⊤ : Opens Y)) ξ = 0
      rw [dolbeaultSheafComplex_d]
      change (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
        ↥(⊤ : Opens Y)).delBarType (F := ℂ) p q ξ = 0
      apply Subtype.ext
      rw [TauCeti.SmoothAlmostComplexStructure.coe_delBarType, htform,
        ← (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
          ↥(⊤ : Opens Y)).mpullback_delBar
          (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := (⊤ : Opens Y)))
          (TauCeti.isPseudoholomorphic_ofComplexManifold_subtype_val (E := Fin d → ℂ) (⊤ : Opens Y)) φ.val, hdelBar]
      simp
    rw [h2]
    exact hcast0 (hObj p (q + 1)).symm
  have hHorizK : ((K.X q).d p (p + 1)).hom.app (Opposite.op (⊤ : Opens Y)) sK = 0 := by
    have h1 := hAppOfHEq (hObj p q) (hObj (p + 1) q) _ _ (hHorizontal p q) sK t rfl
    rw [h1]
    have h2 : ((I.map ((-1 : ℤ) ^ q • dolbeaultSheafHorizontalDifferential
        (E := Fin d → ℂ) Y p q)).hom.app (Opposite.op (⊤ : Opens Y))) t = 0 := by
      have h3 : (dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y p q).hom.app
          (Opposite.op (⊤ : Opens Y)) ξ = 0 := by
        rw [eq_of_heq (dolbeaultSheafHorizontalDifferential_app (E := Fin d → ℂ) Y ⊤ p q)]
        change dolbeaultHorizontalOnOpen (E := Fin d → ℂ) Y ⊤ p q ξ = 0
        apply Subtype.ext
        rw [dolbeaultHorizontalOnOpen_apply, htform,
          ← (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ)
            ↥(⊤ : Opens Y)).mpullback_del
            (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin d → ℂ)) (U := (⊤ : Opens Y)))
            (TauCeti.isPseudoholomorphic_ofComplexManifold_subtype_val (E := Fin d → ℂ) (⊤ : Opens Y)) φ.val, hdel]
        simp only [map_zero, ZeroMemClass.coe_zero]
      change (((-1 : ℤ) ^ q • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y p q).hom.app
        (Opposite.op (⊤ : Opens Y))) ξ = 0
      rw [show (((-1 : ℤ) ^ q • dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y p q).hom.app
          (Opposite.op (⊤ : Opens Y))) ξ =
          (-1 : ℤ) ^ q • ((dolbeaultSheafHorizontalDifferential (E := Fin d → ℂ) Y p q).hom.app
            (Opposite.op (⊤ : Opens Y)) ξ) from rfl, h3]
      simp
    rw [h2]
    exact hcast0 (hObj (p + 1) q).symm
  exact ⟨sK, htform, hVertK, hHorizK⟩

/-- A global cycle of `F` carried by `i` to the section of the `(q,p)` summand given by a
closed form lifts the de Rham comparison class of that form. -/
private theorem exists_lift_of_summand_section
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    [IsManifold 𝓘(ℝ, Fin (dim X.left) → ℂ) ∞ (ComplexPoint X)]
    [T2Space (ComplexPoint X)] [SigmaCompactSpace (ComplexPoint X)]
    (K : HomologicalComplex₂ (AnalyticAdditiveSheaf X) Up Up) (p q : ℕ)
    (α : ∀ a, holomorphicDeRhamSheaf X (dim X.left) a ⟶
      (sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
          ((dolbeaultSheafComplex (E := Fin (dim X.left) → ℂ) (ComplexPoint X) a).X 0))
    (η : holomorphicDeRhamComplex X (dim X.left) ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)
    (hObj : ∀ a b, (K.X b).X a =
      (sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).obj
          ((dolbeaultSheafComplex (E := Fin (dim X.left) → ℂ) (ComplexPoint X) a).X b))
    (hVertical : ∀ a b, HEq ((K.d b (b + 1)).f a)
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
          ((dolbeaultSheafComplex (E := Fin (dim X.left) → ℂ) (ComplexPoint X) a).d b (b + 1))))
    (hHorizontal : ∀ a b, HEq ((K.X b).d a (a + 1))
      ((sheafCompose (Opens.grothendieckTopology (TopCat.of (ComplexPoint X)))
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map
          ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential
            (E := Fin (dim X.left) → ℂ) (ComplexPoint X) a b)))
    (hAt : ∀ a, HEq (η.f a) (α a))
    (hChart : ∀ a (U : Opens (TopCat.of (ComplexPoint X))) (z : U)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X (dim X.left) (op U)) a)
      (y : Fin (dim X.left) → ℂ), y ∈ chartSectionDomain X (dim X.left) (op U) z.val →
      y ∈ (extChartAt 𝓘(ℝ, Fin (dim X.left) → ℂ) z).target →
        let s := ((holomorphicDeRhamSheafificationUnit X (dim X.left)).f a).app (op U)
          (Submodule.Quotient.mk θ)
        TauCeti.RoughForm.inChartAt (((α a).hom.app (op U) s).val.val) z y =
          (chartEvaluation X (dim X.left) (op U) z.val a θ y).restrictScalars ℝ)
    (hRows : ∀ a, QuasiIso (K.rowCoaugmentation η hη a))
    {F : CochainComplex (AnalyticAdditiveSheaf X) ℤ} (i : F ⟶ (K.total Up).extend embeddingUpNat)
    (φ : TauCeti.complexClosedForms 𝓘(ℝ, Fin (dim X.left) → ℂ) (ComplexPoint X) (p + q))
    (sK : ((K.X q).X p).obj.obj (op (⊤ : Opens (ComplexPoint X))))
    (htform : (cast (congrArg (fun F' : AnalyticAdditiveSheaf.{0} X =>
        ↥(F'.obj.obj (op (⊤ : Opens (ComplexPoint X))))) (hObj p q)) sK).val =
      TauCeti.SmoothForm.mpullback (Subtype.val : ↥(⊤ : Opens (ComplexPoint X)) → ComplexPoint X)
        (contMDiff_subtypeVal (I := 𝓘(ℝ, Fin (dim X.left) → ℂ))
          (U := (⊤ : Opens (ComplexPoint X)))) φ.val)
    (zF : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) F).X
      ((p + q : ℕ) : ℤ))
    (hCycleF : ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X)) F).d
      ((p + q : ℕ) : ℤ) (((p + q : ℕ) : ℤ) + 1)).hom zF = 0)
    (hzF : (i.f ((p + q : ℕ) : ℤ)).hom.app (op ⊤) zF =
      (K.ιTotal Up q p (p + q) (by dsimp; omega) ≫
        ((K.total Up).extendXIso embeddingUpNat (i := p + q) (i' := ((p + q : ℕ) : ℤ))
          (ComplexShape.embeddingUpNat_f _)).inv).hom.app (op ⊤) sK) :
    ∃ ζ : ℍ^((p + q : ℕ) : ℤ)(X; F),
      hypercohomologyMap X (extendMap (K.totalCoaugmentation η hη) embeddingUpNat)
          ((p + q : ℕ) : ℤ) (singularToDeRhamComparison X (p + q)
            (complexDeRhamComparison 𝓘(ℝ, Fin (dim X.left) → ℂ) (ComplexPoint X) (p + q)
              (TauCeti.complexDeRhamCohomology.mk
                𝓘(ℝ, Fin (dim X.left) → ℂ) (p + q) φ))) =
        hypercohomologyMap X i ((p + q : ℕ) : ℤ) ζ := by
  letI : ∀ U : Opens (ComplexPoint X), ParacompactSpace U := fun U => openParacompactSpace X U
  letI : SmoothOfRelativeDimension (dim X.left) X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  haveI : IsManifold 𝓘(ℂ, Fin (dim X.left) → ℂ) ω (ComplexPoint X) := inferInstance
  have flS : ∀ m : ℤ, ((smoothCochainSheafComplexInt
      (d := dim X.left) (Y := ComplexPoint X)).X m).IsFlasque :=
    fun m => smoothCochainSheafInt_isFlasque m
  haveI : CochainComplex.IsStrictlyGE
      (smoothCochainSheafComplexInt (d := dim X.left) (Y := ComplexPoint X)) 0 := inferInstance
  haveI : QuasiIso (dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal) :=
    dolbeaultTotalIntegrationInt_quasiIso K hObj hVertical hHorizontal η hη α hAt hChart hRows
  have hτc := dolbeaultTotalIntegrationInt_comp_constantsToHolomorphicDeRham
    K hObj hVertical hHorizontal η hη α hAt hChart
  have hx := integration_of_summand_section K hObj hVertical hHorizontal q p sK φ.val htform
  refine exists_hypercohomology_lift X i
    (dolbeaultTotalIntegrationInt K hObj hVertical hHorizontal) flS _ _ zF hCycleF
    (fun z hz => smoothType_periodIdentity X (p + q) φ _
      (extendMap (K.totalCoaugmentation η hη) embeddingUpNat) _ hτc flS _ rfl z
      (hz.trans ?_))
  rw [hzF]
  exact hx

/-- The normalized comparison class of a closed smooth form of type `(p,q)`
comes from the retained smooth total in degree `p+q`. -/
@[blueprint "smooth_type_native_total_period"]
theorem smoothType_nativeTotalPeriod
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    [IsManifold 𝓘(ℝ, Fin (dim X.left) → ℂ) ∞ (ComplexPoint X)] (p q : ℕ)
    (K : HomologicalComplex₂ (AnalyticAdditiveSheaf X) Up Up) :
    let Y := ComplexPoint X
    let d := dim X.left
    let I := sheafCompose (Opens.grothendieckTopology (TopCat.of Y))
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
    let D := fun a => dolbeaultSheafComplex (E := Fin d → ℂ) Y a
    ∀ (α : ∀ a, holomorphicDeRhamSheaf X d a ⟶ I.obj ((D a).X 0))
      (η : holomorphicDeRhamComplex X d ⟶ K.X 0)
      (hη : η ≫ K.d 0 1 = 0),
      (∀ a b, (K.X b).X a = I.obj ((D a).X b)) →
      (∀ a b, HEq ((K.d b (b + 1)).f a) (I.map ((D a).d b (b + 1)))) →
      (∀ a b, HEq ((K.X b).d a (a + 1))
        (I.map ((-1 : ℤ) ^ b • dolbeaultSheafHorizontalDifferential
          (E := Fin d → ℂ) Y a b))) →
      (∀ a, HEq (η.f a) (α a)) →
      (∀ a (U : Opens (TopCat.of Y)) (z : U)
        (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op U)) a)
        (y : Fin d → ℂ), y ∈ chartSectionDomain X d (op U) z.val →
        y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target →
          let s := ((holomorphicDeRhamSheafificationUnit X d).f a).app (op U)
            (Submodule.Quotient.mk θ)
          TauCeti.RoughForm.inChartAt (((α a).hom.app (op U) s).val.val) z y =
            (chartEvaluation X d (op U) z.val a θ y).restrictScalars ℝ) →
      (∀ a, QuasiIso (K.rowCoaugmentation η hη a)) →
      let e := embeddingUpIntGE (p : ℤ)
      let eNat := embeddingUpNatAdd p
      let L : HomologicalComplex₂ (AnalyticAdditiveSheaf X) Up Up :=
        (eNat.restrictionFunctor (AnalyticAdditiveSheaf X) |>.mapHomologicalComplex Up).obj K
      let F := (L.total Up).extend e
      let A := (K.total Up).extend embeddingUpNat
      ∀ (i : F ⟶ A),
        (∀ b j n (h : ComplexShape.π Up Up Up (b, j) = n)
          (hn : embeddingUpNat.f (eNat.f n) = e.f n),
          ∃ h' : ComplexShape.π Up Up Up (b, eNat.f j) = eNat.f n,
            L.ιTotal Up b j n h ≫ (extendXIso (L.total Up) e (i := n) rfl).inv ≫
                i.f (e.f n) ≫ ((K.total Up).extendXIso embeddingUpNat hn).hom =
              K.ιTotal Up b (eNat.f j) (eNat.f n) h') →
        ∀ ξ ∈ (deRhamClass (E := Fin d → ℂ) Y).2 p q,
          ∃ ζ : ℍ^((p + q : ℕ) : ℤ)(X; F),
            hypercohomologyMap X (extendMap (K.totalCoaugmentation η hη) embeddingUpNat)
                ((p + q : ℕ) : ℤ) (singularToDeRhamComparison X (p + q) ξ) =
              hypercohomologyMap X i ((p + q : ℕ) : ℤ) ζ := by
  intro Y d I D α η hη hObj hVertical hHorizontal hAt hChart hRows e eNat L F A i hi ξ hξ
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin d → ℂ) Y
  let Gcmp := complexDeRhamComparison 𝓘(ℝ, Fin d → ℂ) Y (p + q)
  rw [deRhamClass_snd_eq_map_hodgePiece] at hξ
  change ξ ∈ (TauCeti.complexDeRhamCohomology.hodgePiece J (p + q) p q).map Gcmp at hξ
  obtain ⟨c, hc, rfl⟩ := hξ
  obtain ⟨φ, hType, rfl⟩ := (TauCeti.complexDeRhamCohomology.mem_hodgePiece_iff J rfl c).mp hc
  obtain ⟨hπ, hn, h', hcomp⟩ := retainedSummand_ιTotal_type_form K p q i hi
  letI : SmoothOfRelativeDimension (dim X.left) X.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.left) X.hom)
  haveI : IsManifold 𝓘(ℂ, Fin (dim X.left) → ℂ) ω (ComplexPoint X) := inferInstance
  -- On the (q,p) summand the total differential is the outer differential plus
  -- (-1)^q times the inner differential. Do not import
  -- StacksFrontier.AlgebraicGeometry.DeRham.DiffOpBoxTotal: it redeclares
  -- ComplexShape.ε_up_ℕ, already defined in TauCeti.Algebra.Homology.ComplexShape.Signs.
  let T : TopCat.{0} := TopCat.of Y
  let 𝒢 := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  letI : 𝒢.Additive :=
    (fun (Z : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z).Additive)) T
  let Γc : CochainComplex (AnalyticAdditiveSheaf X) ℤ → CochainComplex AddCommGrpCat.{0} ℤ :=
    fun B => TopCat.Sheaf.globalSectionsComplexInt T B
  let nZ : ℤ := (p + q : ℕ)
  have hDeg : e.f q = nZ := by
    rw [ComplexShape.embeddingUpIntGE_f]
    exact (Nat.cast_add p q).symm
  obtain ⟨sK, htform, hVertK, hHorizK⟩ :=
    exists_summand_section (d := dim X.left) (Y := ComplexPoint X) K hObj hVertical hHorizontal
      p q φ hType
  have hObjL : (K.X q).X p = (L.X q).X 0 := by
    show (K.X q).X p = (K.X q).X ((embeddingUpNatAdd p).f 0)
    congr 1
    simp [ComplexShape.embeddingUpNatAdd_f]
  obtain ⟨sL, hsL⟩ : ∃ sL : ((L.X q).X 0).obj.obj (Opposite.op (⊤ : Opens Y)),
      sL = (eqToHom hObjL).hom.app (Opposite.op (⊤ : Opens Y)) sK := ⟨_, rfl⟩
  -- The same vanishing in `L`-form (restriction along `embeddingUpNatAdd p`).
  have h0p : (embeddingUpNatAdd p).f 0 = p := by
    simp only [ComplexShape.embeddingUpNatAdd_f]
    omega
  have h1p : (embeddingUpNatAdd p).f 1 = p + 1 := by
    simp only [ComplexShape.embeddingUpNatAdd_f]
    omega
  have hcastEq : ∀ {A B : AnalyticAdditiveSheaf.{0} X} (h : A = B)
      (s : ↥(A.obj.obj (Opposite.op (⊤ : Opens Y)))),
      (eqToHom h).hom.app (Opposite.op (⊤ : Opens Y)) s =
        cast (congrArg (fun F' : AnalyticAdditiveSheaf.{0} X =>
          ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) h) s := by
    intro A B h s
    subst h
    rfl
  have hcast_id : ∀ {α : Type} (h : α = α) (x : α), cast h x = x := by
    intro α h x
    cases h
    rfl
  have hsKp : cast (congrArg (fun a => ↥(((K.X q).X a).obj.obj
      (Opposite.op (⊤ : Opens Y)))) h0p) sL = sK := by
    rw [hsL, hcastEq, cast_cast]
    exact hcast_id _ _
  have hTrans : ∀ {A B : ℕ → AnalyticAdditiveSheaf.{0} X} {a b : ℕ} (h : a = b)
      (φ : ∀ a, A a ⟶ B a) (s : ↥((A a).obj.obj (Opposite.op (⊤ : Opens Y)))),
      (φ a).hom.app (Opposite.op (⊤ : Opens Y)) s =
        cast (congrArg (fun a' => ↥((B a').obj.obj (Opposite.op (⊤ : Opens Y)))) h).symm
          ((φ b).hom.app (Opposite.op (⊤ : Opens Y))
            (cast (congrArg (fun a' => ↥((A a').obj.obj (Opposite.op (⊤ : Opens Y)))) h) s)) := by
    intro A B a b h φ s
    subst h
    rfl
  have hcast0idx : ∀ {A : ℕ → AnalyticAdditiveSheaf.{0} X} {a b : ℕ} (h : a = b),
      cast (congrArg (fun a' => ↥((A a').obj.obj (Opposite.op (⊤ : Opens Y)))) h)
        (0 : ↥((A a).obj.obj (Opposite.op (⊤ : Opens Y)))) =
      (0 : ↥((A b).obj.obj (Opposite.op (⊤ : Opens Y)))) := by
    intro A a b h
    subst h
    rfl
  have hVert : ((L.d q (q + 1)).f 0).hom.app (Opposite.op (⊤ : Opens Y)) sL = 0 := by
    change ((K.d q (q + 1)).f ((embeddingUpNatAdd p).f 0)).hom.app
      (Opposite.op (⊤ : Opens Y)) sL = 0
    rw [hTrans h0p (fun a => (K.d q (q + 1)).f a) sL, hsKp, hVertK]
    exact hcast0idx h0p.symm
  have hHoriz : ((L.X q).d 0 1).hom.app (Opposite.op (⊤ : Opens Y)) sL = 0 := by
    change (((K.X q).restriction (embeddingUpNatAdd p)).d 0 1).hom.app
      (Opposite.op (⊤ : Opens Y)) sL = 0
    rw [HomologicalComplex.restriction_d_eq (K.X q) (embeddingUpNatAdd p) h0p h1p]
    have hhomIso : ∀ {A B : AnalyticAdditiveSheaf.{0} X} (h : A = B)
        (s : ↥(A.obj.obj (Opposite.op (⊤ : Opens Y))))
        (t : ↥(B.obj.obj (Opposite.op (⊤ : Opens Y)))),
        t = cast (congrArg (fun F' : AnalyticAdditiveSheaf.{0} X =>
          ↥(F'.obj.obj (Opposite.op (⊤ : Opens Y)))) h) s →
        (eqToHom h).hom.app (Opposite.op (⊤ : Opens Y)) s = t := by
      intro A B h s t ht
      subst h
      rw [ht]
      rfl
    have hhom : ((HomologicalComplex.restrictionXIso (K.X q) (embeddingUpNatAdd p) h0p).hom).hom.app
        (Opposite.op (⊤ : Opens Y)) sL = sK :=
      hhomIso (congrArg (K.X q).X h0p) sL sK hsKp.symm
    simp [hhom, hHorizK]
  -- (2b) The F-cycle: push `sK` by `ιTotal` at `(q, 0)` and `extendXIso.inv`.
  let ιF : (K.X q).X p ⟶ F.X nZ :=
    eqToHom hObjL ≫ L.ιTotal Up q 0 q (Nat.add_zero q) ≫
      (extendXIso (L.total Up) e (i := q) rfl).inv
  let zF : (Γc F).X nZ := (𝒢.map ιF).hom sK
  have hCycleF : ((Γc F).d nZ (nZ + 1)).hom zF = 0 := by
    have hDeg1 : e.f (q + 1) = nZ + 1 := by
      show e.f (q + 1) = ((p + q : ℕ) : ℤ) + 1
      rw [ComplexShape.embeddingUpIntGE_f]
      push_cast
      ring
    have h1 := map_ιTotal_total_d_eq_zero 𝒢 L q 0 q (Nat.add_zero q) sL hVert hHoriz
    have h2 := map_extend_d_eq_zero 𝒢 (L.total Up) e q (q + 1) nZ (nZ + 1) hDeg hDeg1
      (L.ιTotal Up q 0 q (Nat.add_zero q)) sL h1
    have h3 : zF = (𝒢.map (L.ιTotal Up q 0 q (Nat.add_zero q) ≫
        (extendXIso (L.total Up) e (i := q) rfl).inv)).hom sL := by
      rw [hsL]
      show (𝒢.map (eqToHom hObjL ≫ L.ιTotal Up q 0 q (Nat.add_zero q) ≫
        (extendXIso (L.total Up) e (i := q) rfl).inv)).hom sK = _
      rw [Functor.map_comp]
      rfl
    rw [h3]
    rw [Functor.map_comp] at h2
    exact h2
  -- The image cycle in A, via `hcomp`: the `(q, p)` summand inclusion.
  let ιA : (K.X q).X p ⟶ A.X nZ :=
    K.ιTotal Up q p (p + q) (by simp [add_comm]) ≫
      ((K.total Up).extendXIso embeddingUpNat (by
        rw [ComplexShape.embeddingUpNat_f])).inv
  let zA : (Γc A).X nZ := (𝒢.map ιA).hom sK
  have hCycleA : ((Γc A).d nZ (nZ + 1)).hom zA = 0 := by
    have hDegA : embeddingUpNat.f (p + q) = nZ := by
      rw [ComplexShape.embeddingUpNat_f]
    have hDegA1 : embeddingUpNat.f (p + q + 1) = nZ + 1 := by
      show embeddingUpNat.f (p + q + 1) = ((p + q : ℕ) : ℤ) + 1
      rw [ComplexShape.embeddingUpNat_f]
      push_cast
      ring
    have h1 := map_ιTotal_total_d_eq_zero 𝒢 K q p (p + q) (Nat.add_comm q p) sK hVertK hHorizK
    have h2 := map_extend_d_eq_zero 𝒢 (K.total Up) embeddingUpNat (p + q) (p + q + 1) nZ (nZ + 1)
      hDegA hDegA1 (K.ιTotal Up q p (p + q) (Nat.add_comm q p)) sK h1
    rw [Functor.map_comp] at h2
    exact h2
  -- (a) The morphism identity `ιF ≫ i.f nZ = ιA` from `hcomp`, after rewriting
  -- `eNat.f 0 = p` and `eNat.f q = p + q` in `hcomp`.
  have hEqId : ∀ f : (L.X q).X 0 ⟶ A.X nZ, eqToHom hObjL ≫ f =
      cast (congrArg (fun G : AnalyticAdditiveSheaf.{0} X => G ⟶ A.X nZ) hObjL.symm) f := by
    have hgen : ∀ {G H : AnalyticAdditiveSheaf.{0} X} (h : G = H) (g : H ⟶ A.X nZ),
        eqToHom h ≫ g =
          cast (congrArg (fun G : AnalyticAdditiveSheaf.{0} X => G ⟶ A.X nZ) h.symm) g := by
      intro G H h g
      subst h
      simp
    intro f
    exact hgen hObjL f
  have hTrans2 : ∀ {G G' H H' : AnalyticAdditiveSheaf.{0} X} (hG : G = G') (hH : H = H')
      (f : G ⟶ H) (g : G' ⟶ H'), HEq f g →
      cast (congrArg₂ (fun G H => G ⟶ H) hG hH) f = g := by
    intro G G' H H' hG hH f g hfg
    subst hG
    subst hH
    cases hfg
    rfl
  have hzι : ιF ≫ i.f nZ = ιA := by
    have e2 : eNat.f q = p + q := by
      show ((embeddingUpNatAdd p).f q) = p + q
      rw [ComplexShape.embeddingUpNatAdd_f, Nat.add_comm]
    have key : L.ιTotal Up q 0 q hπ ≫
        ((extendXIso (L.total Up) e (i := q) rfl).inv ≫ i.f nZ) =
        K.ιTotal Up q (eNat.f 0) (eNat.f q) h' ≫
          ((K.total Up).extendXIso embeddingUpNat hn).inv := by
      have hcc := congrArg (· ≫ ((K.total Up).extendXIso embeddingUpNat hn).inv) hcomp
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hcc
      exact hcc
    have hHEqfg : HEq (K.ιTotal Up q (eNat.f 0) (eNat.f q) h' ≫
        ((K.total Up).extendXIso embeddingUpNat hn).inv)
        (K.ιTotal Up q p (p + q) (by dsimp; omega) ≫
          ((K.total Up).extendXIso embeddingUpNat (by
            rw [ComplexShape.embeddingUpNat_f])).inv) := by
      have hgen5 : ∀ {a a' n n' : ℕ} (ha : a = a') (hnn : n = n') {b : ℕ}
          (h₁ : ComplexShape.π Up Up Up (b, a) = n) (h₂ : ComplexShape.π Up Up Up (b, a') = n')
          (h₃ : embeddingUpNat.f n = e.f q) (h₄ : embeddingUpNat.f n' = nZ),
          HEq (K.ιTotal Up b a n h₁ ≫ ((K.total Up).extendXIso embeddingUpNat h₃).inv)
            (K.ιTotal Up b a' n' h₂ ≫ ((K.total Up).extendXIso embeddingUpNat h₄).inv) := by
        intro a a' n n' ha hnn b h₁ h₂ h₃ h₄
        subst ha
        subst hnn
        exact HEq.rfl
      exact hgen5 h0p e2 h' _ hn _
    show (eqToHom hObjL ≫ L.ιTotal Up q 0 q (Nat.add_zero q) ≫
        (extendXIso (L.total Up) e (i := q) rfl).inv) ≫ i.f nZ =
      K.ιTotal Up q p (p + q) (by dsimp; omega) ≫
        ((K.total Up).extendXIso embeddingUpNat (by
          rw [ComplexShape.embeddingUpNat_f])).inv
    simp only [Category.assoc]
    rw [key]
    exact (hEqId _).trans (hTrans2 (congrArg (K.X q).X h0p) (congrArg A.X hDeg) _ _ hHEqfg)
  have hzMap : (𝒢.map (i.f nZ)).hom zF = zA := by
    have hcomp' : (𝒢.map (ιF ≫ i.f nZ)).hom sK = (𝒢.map (i.f nZ)).hom zF := by
      show (𝒢.map (ιF ≫ i.f nZ)).hom sK = (𝒢.map (i.f nZ)).hom ((𝒢.map ιF).hom sK)
      rw [Functor.map_comp]
      rfl
    rw [← hcomp', hzι]
  -- The Hom-complex class of zF is the witness ζ. Its image under i is the
  -- total class of φ, which the coaugmentation identifies with
  -- singularToDeRhamComparison of the smooth de Rham class.
  exact exists_lift_of_summand_section X K p q α η hη hObj hVertical hHorizontal hAt hChart hRows
    i φ sK htform zF hCycleF hzMap

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Relative
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso

public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HodgeAtoms

/-- Change of coefficient ring in relative singular cohomology along a ring homomorphism
`φ : k →+* k'`, for a pair `P`: the map of relative cochain complexes from `ULift k`-valued to
`k'`-valued cochains, applying `φ` to the value on every ambient singular simplex, together with
the induced `k`-linear maps on relative singular cohomology. -/
noncomputable def singularRelativeCoefficientChange {k k' : Type} [CommRing k] [CommRing k']
    (φ : k →+* k') (P : TopPair.{0}) :
    let R := ModuleCat.restrictScalars.{0} φ
    let B := ModuleCat.of k (ULift.{0} k)
    let B' := ModuleCat.of k' k'
    let D := P.singularCochainComplex B k B
    let D' := P.singularCochainComplex B' k' B'
    { p : (D ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj D') ×
        (∀ n, P.singularCohomology B k B n ⟶ R.obj (P.singularCohomology B' k' B' n)) //
      (∀ (n : ℕ) (f : (P.singularChainComplex B).X n ⟶ B)
          (σ : (TopCat.toSSet.obj P.fst) _⦋n⦌),
        (((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σ ≫
            (P.singularChainComplexπ B').f n) ≫
          ((p.1.f n).hom f : (P.singularChainComplex B').X n ⟶ B')).hom 1 =
          φ ((((TopCat.toSSet.obj P.fst).ιChainComplex (R := B) σ ≫
            (P.singularChainComplexπ B).f n) ≫ f).hom (ULift.up 1)).down) ∧
      (∀ n, p.2 n = HomologicalComplex.homologyMap p.1 n ≫ ((D'.sc n).mapHomologyIso R).hom) } := by
  intro R B B' D D'
  let Q := TopPair.toSSetPair.obj P
  let C := P.singularChainComplex B
  let C' := P.singularChainComplex B'
  let CL := Q.right.chainComplex B
  let CL' := Q.right.chainComplex B'
  let ι : ∀ {n : ℕ}, Q.right _⦋n⦌ → (B ⟶ CL.X n) :=
    fun σ => SSet.ιChainComplex (R := B) Q.right σ
  let ι' : ∀ {n : ℕ}, Q.right _⦋n⦌ → (B' ⟶ CL'.X n) :=
    fun σ => SSet.ιChainComplex (R := B') Q.right σ
  have ext' : ∀ (n : ℕ) (h h' : CL'.X n ⟶ B'),
      (∀ σ, (ι' σ ≫ h).hom 1 = (ι' σ ≫ h').hom 1) → h = h' := by
    intro n h h' H
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    exact LinearMap.ext_ring (H σ)
  let hom0L : ∀ n : ℕ, (CL.X n ⟶ B) → (CL'.X n ⟶ B') := fun n f =>
    Sigma.desc (fun σ : Q.right _⦋n⦌ =>
      ModuleCat.ofHom (LinearMap.mulRight k' (φ ((ι σ ≫ f).hom (ULift.up 1)).down)))
  have hom0L_val : ∀ (n : ℕ) (f : CL.X n ⟶ B) (σ : Q.right _⦋n⦌),
      ((ι' σ ≫ hom0L n f).hom 1) = φ ((ι σ ≫ f).hom (ULift.up 1)).down := by
    intro n f σ
    have h : ι' σ ≫ hom0L n f =
        ModuleCat.ofHom (LinearMap.mulRight k' (φ ((ι σ ≫ f).hom (ULift.up 1)).down)) :=
      Sigma.ι_comp_desc _ _
    rw [h]
    exact one_mul _
  have hom0L_add : ∀ (n : ℕ) (f f' : CL.X n ⟶ B), hom0L n (f + f') = hom0L n f + hom0L n f' := by
    intro n f f'
    apply ext'
    intro σ
    rw [hom0L_val]
    simp only [Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply, hom0L_val]
    change φ (((ι σ ≫ f).hom (ULift.up 1)).down + ((ι σ ≫ f').hom (ULift.up 1)).down) =
      φ ((ι σ ≫ f).hom (ULift.up 1)).down + φ ((ι σ ≫ f').hom (ULift.up 1)).down
    exact map_add φ _ _
  have hom0L_smul : ∀ (n : ℕ) (q : k) (f : CL.X n ⟶ B), hom0L n (q • f) = φ q • hom0L n f := by
    intro n q f
    apply ext'
    intro σ
    rw [hom0L_val]
    simp only [Linear.comp_smul, ModuleCat.hom_smul, LinearMap.smul_apply, hom0L_val,
      smul_eq_mul]
    change φ (q * ((ι σ ≫ f).hom (ULift.up 1)).down) =
      φ q * φ ((ι σ ≫ f).hom (ULift.up 1)).down
    exact map_mul φ _ _
  have keyL : ∀ (i : ℕ) (f : CL.X i ⟶ B),
      CL'.d (i + 1) i ≫ hom0L i f = hom0L (i + 1) (CL.d (i + 1) i ≫ f) := by
    intro i f
    apply ext'
    intro σ
    have d : ι σ ≫ CL.d (i + 1) i =
        ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ι (Q.right.δ j σ) :=
      SSet.ιChainComplex_d Q.right B σ
    have d' : ι' σ ≫ CL'.d (i + 1) i =
        ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ι' (Q.right.δ j σ) :=
      SSet.ιChainComplex_d Q.right B' σ
    rw [← Category.assoc, hom0L_val, ← Category.assoc, d, d',
      Preadditive.sum_comp, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    symm
    change φ (ULift.moduleEquiv (R := k) (∑ x : Fin (i + 2),
        (-1 : ℤ) ^ x.val • (ι (Q.right.δ x σ) ≫ f).hom (ULift.up 1))) =
      ∑ x : Fin (i + 2), (-1 : ℤ) ^ x.val •
        (ι' (Q.right.δ x σ) ≫ hom0L i f).hom 1
    simp only [map_sum, map_zsmul, ULift.moduleEquiv_apply, hom0L_val]
  have vanish : ∀ (n : ℕ) (f : C.X n ⟶ B),
      (SSet.chainComplexMap Q.hom B').f n ≫ hom0L n ((Q.chainComplexπ B).f n ≫ f) = 0 := by
    intro n f
    apply SSet.chainComplex_hom_ext
    intro τ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hι : ∀ {l : Type} [CommRing l] (R' : ModuleCat l), ∀ {m : ℕ} (τ' : Q.left _⦋m⦌),
        (Q.left.ιChainComplex (R := R') τ') ≫ (SSet.chainComplexMap Q.hom R').f m =
          Q.right.ιChainComplex (R := R') ((ConcreteCategory.hom
            (Q.hom.app (Opposite.op (SimplexCategory.mk m)))) τ') := by
      intro R' m τ'
      simp [SSet.chainComplexMap]
    have hπ : Q.right.ιChainComplex (R := B) ((ConcreteCategory.hom
          (Q.hom.app (Opposite.op (SimplexCategory.mk n)))) τ) ≫
        (Q.chainComplexπ B).f n = 0 := by
      rw [← hι B τ, Category.assoc, SSetPair.chainComplex_condition_f]
      simp
    show (((Q.left.ιChainComplex (R := B') τ ≫ (SSet.chainComplexMap Q.hom B').f n) ≫
        hom0L n ((Q.chainComplexπ B).f n ≫ f)).hom 1) = ((Q.left.ιChainComplex
          (R := B') τ ≫ 0).hom 1)
    rw [hι B' τ]
    change ((ι' ((ConcreteCategory.hom (Q.hom.app (Opposite.op (SimplexCategory.mk n)))) τ) ≫
        hom0L n ((Q.chainComplexπ B).f n ≫ f)).hom 1) = 0
    rw [hom0L_val]
    have e2 : ((ι ((ConcreteCategory.hom (Q.hom.app (Opposite.op (SimplexCategory.mk n)))) τ) ≫
        ((Q.chainComplexπ B).f n ≫ f)).hom (ULift.up 1)).down = 0 := by
      rw [← Category.assoc, hπ]
      simp
    rw [e2, map_zero]
  let hom0 : ∀ n : ℕ, (C.X n ⟶ B) → (C'.X n ⟶ B') := fun n f =>
    (Q.isColimitCokernelCoforkChainComplexX B' n).desc
      (CokernelCofork.ofπ (hom0L n ((Q.chainComplexπ B).f n ≫ f)) (vanish n f))
  have hom0_desc : ∀ (n : ℕ) (f : C.X n ⟶ B),
      (Q.chainComplexπ B').f n ≫ hom0 n f =
        hom0L n ((Q.chainComplexπ B).f n ≫ f) := by
    intro n f
    exact (Q.isColimitCokernelCoforkChainComplexX B' n).fac _ WalkingParallelPair.one
  have hom0_val : ∀ (n : ℕ) (f : C.X n ⟶ B) (σ : Q.right _⦋n⦌),
      (((ι' σ ≫ (Q.chainComplexπ B').f n) ≫ hom0 n f).hom 1) =
        φ ((((ι σ ≫ (Q.chainComplexπ B).f n) ≫ f).hom (ULift.up 1)).down) := by
    intro n f σ
    rw [Category.assoc, hom0_desc, hom0L_val, ← Category.assoc]
  have hom0_add : ∀ (n : ℕ) (f f' : C.X n ⟶ B), hom0 n (f + f') = hom0 n f + hom0 n f' := by
    intro n f f'
    apply (cancel_epi ((Q.chainComplexπ B').f n)).mp
    calc (Q.chainComplexπ B').f n ≫ hom0 n (f + f')
        = hom0L n ((Q.chainComplexπ B).f n ≫ (f + f')) := hom0_desc n (f + f')
      _ = hom0L n ((Q.chainComplexπ B).f n ≫ f) + hom0L n ((Q.chainComplexπ B).f n ≫ f') := by
          rw [Preadditive.comp_add, hom0L_add]
      _ = (Q.chainComplexπ B').f n ≫ (hom0 n f + hom0 n f') := by
          rw [Preadditive.comp_add, hom0_desc, hom0_desc]
  have hom0_smul : ∀ (n : ℕ) (q : k) (f : C.X n ⟶ B), hom0 n (q • f) = φ q • hom0 n f := by
    intro n q f
    apply (cancel_epi ((Q.chainComplexπ B').f n)).mp
    calc (Q.chainComplexπ B').f n ≫ hom0 n (q • f)
        = hom0L n ((Q.chainComplexπ B).f n ≫ (q • f)) := hom0_desc n (q • f)
      _ = hom0L n (q • ((Q.chainComplexπ B).f n ≫ f)) := by rw [Linear.comp_smul]
      _ = φ q • hom0L n ((Q.chainComplexπ B).f n ≫ f) := hom0L_smul n q _
      _ = (Q.chainComplexπ B').f n ≫ (φ q • hom0 n f) := by
          rw [Linear.comp_smul, hom0_desc]
  have key : ∀ (i : ℕ) (f : C.X i ⟶ B),
      C'.d (i + 1) i ≫ hom0 i f = hom0 (i + 1) (C.d (i + 1) i ≫ f) := by
    intro i f
    apply (cancel_epi ((Q.chainComplexπ B').f (i + 1))).mp
    calc (Q.chainComplexπ B').f (i + 1) ≫ (C'.d (i + 1) i ≫ hom0 i f)
        = ((Q.chainComplexπ B').f (i + 1) ≫ C'.d (i + 1) i) ≫ hom0 i f :=
          (Category.assoc ..).symm
      _ = (CL'.d (i + 1) i ≫ (Q.chainComplexπ B').f i) ≫ hom0 i f := by
          rw [(Q.chainComplexπ B').comm (i + 1) i]
      _ = CL'.d (i + 1) i ≫ hom0L i ((Q.chainComplexπ B).f i ≫ f) := by
          rw [Category.assoc, hom0_desc]
      _ = hom0L (i + 1) (CL.d (i + 1) i ≫ ((Q.chainComplexπ B).f i ≫ f)) :=
          keyL i ((Q.chainComplexπ B).f i ≫ f)
      _ = hom0L (i + 1) ((Q.chainComplexπ B).f (i + 1) ≫ (C.d (i + 1) i ≫ f)) := by
          have e : CL.d (i + 1) i ≫ ((Q.chainComplexπ B).f i ≫ f) =
              (Q.chainComplexπ B).f (i + 1) ≫ (C.d (i + 1) i ≫ f) := by
            rw [← Category.assoc, ← (Q.chainComplexπ B).comm (i + 1) i, Category.assoc]
          rw [e]
      _ = (Q.chainComplexπ B').f (i + 1) ≫ hom0 (i + 1) (C.d (i + 1) i ≫ f) :=
          (hom0_desc (i + 1) (C.d (i + 1) i ≫ f)).symm
  let comp : ∀ n : ℕ, D.X n ⟶ R.obj (D'.X n) := fun n =>
    letI : Module k (D'.X n) := Module.compHom _ φ
    let L : (C.X n ⟶ B) →ₗ[k] D'.X n :=
      { toFun := hom0 n
        map_add' := hom0_add n
        map_smul' := fun q f => by rw [hom0_smul]; rfl }
    ModuleCat.ofHom L
  let c : D ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj D' :=
    { f := comp
      comm' := by
        intro i j hij
        have hij' : i + 1 = j := hij
        subst hij'
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change C'.d (i + 1) i ≫ hom0 i f = hom0 (i + 1) (C.d (i + 1) i ≫ f)
        exact key i f }
  exact ⟨(c, fun n => HomologicalComplex.homologyMap c n ≫ ((D'.sc n).mapHomologyIso R).hom),
    fun n f σ => hom0_val n f σ, fun n => rfl⟩

/-- Relative coefficient change commutes with pullback along a map of pairs, on cochains and on
cohomology. -/
theorem singularRelativeCoefficientChange_naturality {k k' : Type} [CommRing k] [CommRing k']
    (φ : k →+* k') {P P' : TopPair.{0}} (g : P ⟶ P') :
    let R := ModuleCat.restrictScalars.{0} φ
    let B := ModuleCat.of k (ULift.{0} k)
    let B' := ModuleCat.of k' k'
    TopPair.singularCochainComplexMap (R := B) (k := k) (M := B) g ≫
        (singularRelativeCoefficientChange φ P).1.1 =
      (singularRelativeCoefficientChange φ P').1.1 ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (TopPair.singularCochainComplexMap (R := B') (k := k') (M := B') g) ∧
    ∀ n : ℕ, TopPair.singularCohomologyMap (R := B) (k := k) (M := B) g n ≫
        (singularRelativeCoefficientChange φ P).1.2 n =
      (singularRelativeCoefficientChange φ P').1.2 n ≫
        R.map (TopPair.singularCohomologyMap (R := B') (k := k') (M := B') g n) := by
  intro R B B'
  have hco : TopPair.singularCochainComplexMap (R := B) (k := k) (M := B) g ≫
        (singularRelativeCoefficientChange φ P).1.1 =
      (singularRelativeCoefficientChange φ P').1.1 ≫
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (TopPair.singularCochainComplexMap (R := B') (k := k') (M := B') g) := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply (cancel_epi ((P.singularChainComplexπ B').f n)).mp
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have eL : (((TopPair.toSSetPair.obj P).right.ιChainComplex (R := B') σ ≫
        (P.singularChainComplexπ B').f n ≫
        (((TopPair.singularCochainComplexMap (R := B) (k := k) (M := B) g ≫
          (singularRelativeCoefficientChange φ P).1.1).f n).hom f)).hom 1) =
        φ ((((TopPair.toSSetPair.obj P).right.ιChainComplex (R := B) σ ≫
          (P.singularChainComplexπ B).f n) ≫
          ((TopPair.singularCochainComplexMap (R := B) (k := k) (M := B) g).f n).hom f).hom
            (ULift.up 1)).down := by
      have h1 : (((TopPair.singularCochainComplexMap (R := B) (k := k) (M := B) g ≫
            (singularRelativeCoefficientChange φ P).1.1).f n).hom f) =
          ((singularRelativeCoefficientChange φ P).1.1.f n).hom
            (((TopPair.singularCochainComplexMap (R := B) (k := k) (M := B) g).f n).hom f) := rfl
      rw [h1]
      exact (congrArg (fun m : B' ⟶ B' => m.hom 1)
        (Category.assoc _ _ _).symm).trans
        ((singularRelativeCoefficientChange φ P).2.1 n _ σ)
    have eR : (((TopPair.toSSetPair.obj P).right.ιChainComplex (R := B') σ ≫
        (P.singularChainComplexπ B').f n ≫
        ((((singularRelativeCoefficientChange φ P').1.1 ≫
          (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (TopPair.singularCochainComplexMap (R := B') (k := k') (M := B') g)).f n).hom f)).hom 1) =
        φ ((((TopPair.toSSetPair.obj P').right.ιChainComplex (R := B)
          ((ConcreteCategory.hom ((TopCat.toSSet.map (TopPair.Hom.fst g)).app
            (Opposite.op (SimplexCategory.mk n)))) σ) ≫
          (P'.singularChainComplexπ B).f n) ≫ f).hom (ULift.up 1)).down := by
      have h1 : ((((singularRelativeCoefficientChange φ P').1.1 ≫
            (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (TopPair.singularCochainComplexMap (R := B') (k := k') (M := B') g)).f n).hom f) =
          ((TopPair.singularCochainComplexMap (R := B') (k := k') (M := B') g).f n).hom
            (((singularRelativeCoefficientChange φ P').1.1.f n).hom f) := rfl
      rw [h1, ← Category.assoc]
      have h2 : (((TopPair.toSSetPair.obj P).right.ιChainComplex (R := B') σ ≫
            (P.singularChainComplexπ B').f n) ≫
          ((TopPair.singularCochainComplexMap (R := B') (k := k') (M := B') g).f n).hom
            (((singularRelativeCoefficientChange φ P').1.1.f n).hom f)) =
          (((TopPair.toSSetPair.obj P').right.ιChainComplex (R := B')
            ((ConcreteCategory.hom ((TopCat.toSSet.map (TopPair.Hom.fst g)).app
              (Opposite.op (SimplexCategory.mk n)))) σ) ≫
            (P'.singularChainComplexπ B').f n) ≫
            (((singularRelativeCoefficientChange φ P').1.1.f n).hom f)) := by
        have h3 : ((TopPair.singularCochainComplexMap (R := B') (k := k') (M := B') g).f n).hom
              (((singularRelativeCoefficientChange φ P').1.1.f n).hom f) =
            (TopPair.singularChainComplexMap g B').f n ≫
              (((singularRelativeCoefficientChange φ P').1.1.f n).hom f) := rfl
        rw [h3]
        exact (Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) ((Category.assoc _ _ _).trans
            (TopPair.ιChainComplex_singularChainComplexπ_f_singularChainComplexMap_f g B' σ)))
      rw [h2]
      exact (singularRelativeCoefficientChange φ P').2.1 n _ _
    rw [eL, eR]
    congr 2
    have h3 : ((TopPair.singularCochainComplexMap (R := B) (k := k) (M := B) g).f n).hom f =
        (TopPair.singularChainComplexMap g B).f n ≫ f := rfl
    have h4 : (((TopPair.toSSetPair.obj P).right.ιChainComplex (R := B) σ ≫
          (P.singularChainComplexπ B).f n) ≫
          (TopPair.singularChainComplexMap g B).f n) =
        ((TopPair.toSSetPair.obj P').right.ιChainComplex (R := B)
          ((ConcreteCategory.hom ((TopCat.toSSet.map (TopPair.Hom.fst g)).app
            (Opposite.op (SimplexCategory.mk n)))) σ) ≫
          (P'.singularChainComplexπ B).f n) := by
      rw [Category.assoc]
      exact TopPair.ιChainComplex_singularChainComplexπ_f_singularChainComplexMap_f g B σ
    rw [h3, ← Category.assoc, h4]
  refine ⟨hco, fun n => ?_⟩
  have hnat := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat k') (ComplexShape.up ℕ) n).map
      (TopPair.singularCochainComplexMap (R := B') (k := k') (M := B') g)) R
  simp only [TopPair.singularCohomologyMap,
    (singularRelativeCoefficientChange φ P).2.2 n,
    (singularRelativeCoefficientChange φ P').2.2 n]
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hco,
    HomologicalComplex.homologyMap_comp,
    Category.assoc (HomologicalComplex.homologyMap
      (singularRelativeCoefficientChange φ P').1.1 n)]
  exact congrArg _ hnat

/-- Relative coefficient change commutes with the forget-supports map `π`, after transporting the
absolute coefficient change from the `ULift` model to the regular model. -/
theorem singularRelativeCoefficientChange_singularCohomologyπ {k k' : Type} [CommRing k]
    [CommRing k'] (φ : k →+* k') (P : TopPair.{0}) (n : ℕ) :
    let R := ModuleCat.restrictScalars.{0} φ
    let B := ModuleCat.of k (ULift.{0} k)
    let B' := ModuleCat.of k' k'
    P.singularCohomologyπ B k B n ≫
        ((singularCoefficientChange φ P.fst).1.2 n ≫
          R.map ((HomologicalComplex.homologyFunctor (ModuleCat k') (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso k' P.fst).1).hom) =
      (singularRelativeCoefficientChange φ P).1.2 n ≫ R.map (P.singularCohomologyπ B' k' B' n) := by
  intro R B B'
  have hcπ : (((P.singularCochainComplexShortComplex B k B).f ≫
        (singularCoefficientChange φ P.fst).1.1) ≫
      (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (singularCochainULiftIso k' P.fst).1.hom) =
    (singularRelativeCoefficientChange φ P).1.1 ≫
      (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (P.singularCochainComplexShortComplex B' k' B').f := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have eπ : (((P.singularCochainComplexShortComplex B k B).f).f m).hom f =
        (P.singularChainComplexπ B).f m ≫ f := rfl
    have eπ' : (((P.singularCochainComplexShortComplex B' k' B').f).f m).hom
          (((singularRelativeCoefficientChange φ P).1.1.f m).hom f) =
        (P.singularChainComplexπ B').f m ≫
          (((singularRelativeCoefficientChange φ P).1.1.f m).hom f) := rfl
    have eL : (((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σ ≫
        ((((P.singularCochainComplexShortComplex B k B).f ≫
            (singularCoefficientChange φ P.fst).1.1) ≫
          (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (singularCochainULiftIso k' P.fst).1.hom).f m).hom f).hom 1) =
        φ ((((TopCat.toSSet.obj P.fst).ιChainComplex (R := B) σ ≫
            (P.singularChainComplexπ B).f m) ≫ f).hom (ULift.up 1)).down := by
      have h1 : ((((P.singularCochainComplexShortComplex B k B).f ≫
              (singularCoefficientChange φ P.fst).1.1) ≫
            (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (singularCochainULiftIso k' P.fst).1.hom).f m).hom f =
          ((singularCochainULiftIso k' P.fst).1.hom.f m).hom
            (((singularCoefficientChange φ P.fst).1.1.f m).hom ((((P.singularCochainComplexShortComplex B k B).f).f m).hom f)) := rfl
      rw [h1, eπ]
      exact ((singularCochainULiftIso k' P.fst).2 m _ σ).trans
        (((singularCoefficientChange φ P.fst).2.1 m _ σ).trans
          (congrArg φ (congrArg (fun t : B ⟶ B => (t.hom (ULift.up 1)).down)
            (Category.assoc _ _ _).symm)))
    have eR : (((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σ ≫
        (((singularRelativeCoefficientChange φ P).1.1 ≫
          (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (P.singularCochainComplexShortComplex B' k' B').f).f m).hom f).hom 1) =
        φ ((((TopCat.toSSet.obj P.fst).ιChainComplex (R := B) σ ≫
            (P.singularChainComplexπ B).f m) ≫ f).hom (ULift.up 1)).down := by
      have h1 : (((singularRelativeCoefficientChange φ P).1.1 ≫
            (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (P.singularCochainComplexShortComplex B' k' B').f).f m).hom f =
          (((P.singularCochainComplexShortComplex B' k' B').f).f m).hom
            (((singularRelativeCoefficientChange φ P).1.1.f m).hom f) := rfl
      rw [h1, eπ']
      exact (congrArg (fun t : B' ⟶ B' => t.hom 1) (Category.assoc _ _ _).symm).trans
        ((singularRelativeCoefficientChange φ P).2.1 m f σ)
    rw [eL, eR]
  have h1 : (((P.fst.singularCochainComplex (ModuleCat.of k' (ULift.{0} k')) k'
        (ModuleCat.of k' (ULift.{0} k'))).sc n).mapHomologyIso R).hom ≫
      R.map (HomologicalComplex.homologyMap (singularCochainULiftIso k' P.fst).1.hom n) =
    HomologicalComplex.homologyMap
        ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (singularCochainULiftIso k' P.fst).1.hom) n ≫
      (((P.fst.singularCochainComplex B' k' B').sc n).mapHomologyIso R).hom :=
    (ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat k') (ComplexShape.up ℕ) n).map
        (singularCochainULiftIso k' P.fst).1.hom) R).symm
  have h2 : (((P.singularCochainComplex B' k' B').sc n).mapHomologyIso R).hom ≫
      R.map (HomologicalComplex.homologyMap (P.singularCochainComplexShortComplex B' k' B').f n) =
    HomologicalComplex.homologyMap
        ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (P.singularCochainComplexShortComplex B' k' B').f) n ≫
      (((P.fst.singularCochainComplex B' k' B').sc n).mapHomologyIso R).hom :=
    (ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat k') (ComplexShape.up ℕ) n).map
        (P.singularCochainComplexShortComplex B' k' B').f) R).symm
  show HomologicalComplex.homologyMap (P.singularCochainComplexShortComplex B k B).f n ≫
      ((singularCoefficientChange φ P.fst).1.2 n ≫
        R.map ((HomologicalComplex.homologyFunctor (ModuleCat k') (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso k' P.fst).1).hom) =
    (singularRelativeCoefficientChange φ P).1.2 n ≫
      R.map (HomologicalComplex.homologyMap (P.singularCochainComplexShortComplex B' k' B').f n)
  simp only [(singularCoefficientChange φ P.fst).2.2 n,
    (singularRelativeCoefficientChange φ P).2.2 n, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map]
  set a := HomologicalComplex.homologyMap (P.singularCochainComplexShortComplex B k B).f n with ha
  set b := HomologicalComplex.homologyMap (singularCoefficientChange φ P.fst).1.1 n with hb
  set c := (((P.fst.singularCochainComplex (ModuleCat.of k' (ULift.{0} k')) k'
    (ModuleCat.of k' (ULift.{0} k'))).sc n).mapHomologyIso R).hom with hc
  set d := R.map (HomologicalComplex.homologyMap (singularCochainULiftIso k' P.fst).1.hom n) with hd
  set e := (((P.fst.singularCochainComplex B' k' B').sc n).mapHomologyIso R).hom with he
  set f_ := HomologicalComplex.homologyMap (singularRelativeCoefficientChange φ P).1.1 n with hf
  set g := (((P.singularCochainComplex B' k' B').sc n).mapHomologyIso R).hom with hg
  set h_ := R.map (HomologicalComplex.homologyMap
    (P.singularCochainComplexShortComplex B' k' B').f n) with hh
  calc a ≫ ((b ≫ c) ≫ d) = a ≫ (b ≫ (c ≫ d)) := congrArg _ (Category.assoc _ _ _)
    _ = (a ≫ b) ≫ (c ≫ d) := (Category.assoc _ _ _).symm
    _ = HomologicalComplex.homologyMap
          (((P.singularCochainComplexShortComplex B k B).f ≫
            (singularCoefficientChange φ P.fst).1.1)) n ≫ (c ≫ d) :=
        congrArg (· ≫ (c ≫ d)) (HomologicalComplex.homologyMap_comp _ _ _).symm
    _ = HomologicalComplex.homologyMap
          (((P.singularCochainComplexShortComplex B k B).f ≫
            (singularCoefficientChange φ P.fst).1.1)) n ≫
        (HomologicalComplex.homologyMap
          ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (singularCochainULiftIso k' P.fst).1.hom) n ≫ e) :=
        congrArg _ h1
    _ = HomologicalComplex.homologyMap
          ((((P.singularCochainComplexShortComplex B k B).f ≫
              (singularCoefficientChange φ P.fst).1.1) ≫
            (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (singularCochainULiftIso k' P.fst).1.hom)) n ≫ e := by
        rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp]
    _ = HomologicalComplex.homologyMap
          ((singularRelativeCoefficientChange φ P).1.1 ≫
            (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
              (P.singularCochainComplexShortComplex B' k' B').f) n ≫ e :=
        congrArg (· ≫ e) (congrArg (fun ψ => HomologicalComplex.homologyMap ψ n) hcπ)
    _ = f_ ≫ (HomologicalComplex.homologyMap
          ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (P.singularCochainComplexShortComplex B' k' B').f) n ≫ e) :=
        (congrArg (· ≫ e) (HomologicalComplex.homologyMap_comp _ _ _)).trans
          (Category.assoc _ _ _)
    _ = f_ ≫ (g ≫ h_) := congrArg _ h2.symm
    _ = (f_ ≫ g) ≫ h_ := (Category.assoc _ _ _).symm

/-- The Kronecker pairing commutes with relative coefficient change: pairing the changed classes
equals `φ` applied to the original pairing. -/
theorem singularKronecker_singularRelativeCoefficientChange {k k' : Type} [CommRing k]
    [CommRing k'] (φ : k →+* k') (P : TopPair.{0}) (n : ℕ)
    (α : P.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k)) n)
    (z : ↥(TopPair.singularHomology P (ModuleCat.of k (ULift.{0} k)) n)) :
    (P.singularKronecker (R := ModuleCat.of k' k') (M := ModuleCat.of k' k') k' n
        (((singularRelativeCoefficientChange φ P).1.2 n).hom α)).hom
      (((HomologicalComplex.homologyMap
          (SSetPair.restrictScalarsChainMap φ (ModuleCat.uliftUnitToRestrictScalars φ)
            (TopPair.toSSetPair.obj P)) n) ≫
        (((P.singularChainComplex (ModuleCat.of k' k')).sc n).mapHomologyIso
          (ModuleCat.restrictScalars φ)).hom) z) =
      φ (((P.singularKronecker (R := ModuleCat.of k (ULift.{0} k))
        (M := ModuleCat.of k (ULift.{0} k)) k n α).hom z).down) := by
  let R := ModuleCat.restrictScalars.{0} φ
  let B := ModuleCat.of k (ULift.{0} k)
  let B' := ModuleCat.of k' k'
  let Q := TopPair.toSSetPair.obj P
  let g : B ⟶ R.obj B' := ModuleCat.uliftUnitToRestrictScalars φ
  have hg : ∀ x : ULift.{0} k, g.hom x = φ x.down :=
    fun x => ModuleCat.uliftUnitToRestrictScalars_apply φ x
  have G : ∀ (S : ShortComplex (ModuleCat.{0} k')), (S.map R).homologyπ ≫
      (S.mapHomologyIso R).hom = (S.mapCyclesIso R).hom ≫ R.map S.homologyπ :=
    fun S => CategoryTheory.ShortComplex.homologyπ_mapHomologyIso_hom S R
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((P.singularCochainComplex B k B).homologyπ n)).1 inferInstance α
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((P.singularChainComplex B).homologyπ n)).1 inferInstance z
  obtain ⟨a', ha', hΦa⟩ : ∃ a' : ((P.singularCochainComplex B' k' B').sc n).cycles,
      (((P.singularCochainComplex B' k' B').sc n).iCycles.hom a') =
        ((singularRelativeCoefficientChange φ P).1.1.f n).hom
          (((P.singularCochainComplex B k B).sc n).iCycles.hom a) ∧
      ((singularRelativeCoefficientChange φ P).1.2 n).hom
          (((P.singularCochainComplex B k B).homologyπ n).hom a) =
        (((P.singularCochainComplex B' k' B').homologyπ n).hom a') := by
    refine ⟨(((P.singularCochainComplex B' k' B').sc n).mapCyclesIso R).hom.hom
      ((HomologicalComplex.cyclesMap (singularRelativeCoefficientChange φ P).1.1 n).hom a), ?_, ?_⟩
    · have e := congrArg (fun g => g.hom
          ((HomologicalComplex.cyclesMap (singularRelativeCoefficientChange φ P).1.1 n).hom a))
        (((P.singularCochainComplex B' k' B').sc n).mapCyclesIso_hom_iCycles R)
      have e' := congrArg (fun g => g.hom a)
        (HomologicalComplex.cyclesMap_i (singularRelativeCoefficientChange φ P).1.1 n)
      exact e.trans e'
    · rw [(singularRelativeCoefficientChange φ P).2.2 n]
      have e := congrArg (fun g => g.hom a)
        (HomologicalComplex.homologyπ_naturality (singularRelativeCoefficientChange φ P).1.1 n)
      have e2 := congrArg (fun g => g.hom
          ((HomologicalComplex.cyclesMap (singularRelativeCoefficientChange φ P).1.1 n).hom a))
        (G ((P.singularCochainComplex B' k' B').sc n))
      exact (congrArg (fun x => (((P.singularCochainComplex B' k' B').sc n).mapHomologyIso R).hom.hom x) e).trans
        e2
  set cc := (((P.singularChainComplex B').sc n).mapCyclesIso R).hom.hom
    ((HomologicalComplex.cyclesMap (SSetPair.restrictScalarsChainMap φ g Q) n).hom c) with hccdef
  have hcc : (((P.singularChainComplex B').sc n).iCycles.hom cc) =
      ((SSetPair.restrictScalarsChainMap φ g Q).f n).hom
        (((P.singularChainComplex B).sc n).iCycles.hom c) := by
    have e := congrArg (fun t => t.hom
        ((HomologicalComplex.cyclesMap (SSetPair.restrictScalarsChainMap φ g Q) n).hom c))
      (((P.singularChainComplex B').sc n).mapCyclesIso_hom_iCycles R)
    have e' := congrArg (fun g => g.hom c)
      (HomologicalComplex.cyclesMap_i (SSetPair.restrictScalarsChainMap φ g Q) n)
    exact e.trans e'
  have hΦc : (((HomologicalComplex.homologyMap (SSetPair.restrictScalarsChainMap φ g Q) n) ≫
        (((P.singularChainComplex B').sc n).mapHomologyIso R).hom).hom
          (((P.singularChainComplex B).homologyπ n).hom c)) =
      (((P.singularChainComplex B').homologyπ n).hom cc) := by
    have e := congrArg (fun g => g.hom c)
      (HomologicalComplex.homologyπ_naturality (SSetPair.restrictScalarsChainMap φ g Q) n)
    have e2 := congrArg (fun t => t.hom
        ((HomologicalComplex.cyclesMap (SSetPair.restrictScalarsChainMap φ g Q) n).hom c))
      (G ((P.singularChainComplex B').sc n))
    exact (congrArg
      (fun x => (((P.singularChainComplex B').sc n).mapHomologyIso R).hom.hom x) e).trans e2
  have key : ∀ (A : (P.singularChainComplex B).X n ⟶ B) (C : (P.singularChainComplex B).X n),
      (((singularRelativeCoefficientChange φ P).1.1.f n).hom A).hom
          (((SSetPair.restrictScalarsChainMap φ g Q).f n).hom C) =
        φ ((A.hom C).down) := by
    intro A C
    obtain ⟨C0, hC0⟩ := (ModuleCat.epi_iff_surjective ((P.singularChainComplexπ B).f n)).1
      inferInstance C
    have hπnat : ((SSetPair.restrictScalarsChainMap φ g Q).f n).hom C =
        ((P.singularChainComplexπ B').f n).hom
          (((SSet.restrictScalarsChainMap φ g Q.right).f n).hom C0) := by
      rw [← hC0]
      have h := ConcreteCategory.congr_hom
        (SSetPair.chainComplexπ_f_restrictScalarsChainMap_f φ g Q n) C0
      exact h
    rw [hπnat]
    have hΨ : ((P.singularChainComplexπ B).f n ≫ A) ≫ g =
        (SSet.restrictScalarsChainMap φ g Q.right).f n ≫
          R.map ((P.singularChainComplexπ B').f n ≫
            ((singularRelativeCoefficientChange φ P).1.1.f n).hom A) := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx : x = x.down • (ULift.up 1 : ULift.{0} k) := by
        apply ULift.ext
        exact (mul_one x.down).symm
      rw [hx, map_smul, map_smul]
      congr 1
      have e1 : ((Q.right.ιChainComplex (R := B) σ ≫ ((P.singularChainComplexπ B).f n ≫ A)) ≫
          g).hom (ULift.up 1) =
          φ ((((Q.right.ιChainComplex (R := B) σ ≫ (P.singularChainComplexπ B).f n) ≫
            A).hom (ULift.up 1)).down) :=
        (congrArg (fun t : B ⟶ R.obj B' => t.hom (ULift.up 1))
          (congrArg (· ≫ g) (Category.assoc _ _ _).symm)).trans (hg _)
      have e2 : (((Q.right.ιChainComplex (R := B) σ ≫
            (SSet.restrictScalarsChainMap φ g Q.right).f n) ≫
          R.map ((P.singularChainComplexπ B').f n ≫
            ((singularRelativeCoefficientChange φ P).1.1.f n).hom A)).hom (ULift.up 1)) =
          φ ((((Q.right.ιChainComplex (R := B) σ ≫ (P.singularChainComplexπ B).f n) ≫
            A).hom (ULift.up 1)).down) := by
        rw [SSet.ιChainComplex_restrictScalarsChainMap_f]
        have e3 : (((g ≫ R.map (Q.right.ιChainComplex (R := B') σ)) ≫
            R.map ((P.singularChainComplexπ B').f n ≫
              ((singularRelativeCoefficientChange φ P).1.1.f n).hom A)).hom (ULift.up 1)) =
            (((Q.right.ιChainComplex (R := B') σ ≫ (P.singularChainComplexπ B').f n) ≫
              ((singularRelativeCoefficientChange φ P).1.1.f n).hom A).hom 1) := by
          rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hg]
          simp only [ULift.up_down, map_one]
          rfl
        rw [e3]
        exact (singularRelativeCoefficientChange φ P).2.1 n A σ
      have hshow1 : ((Q.right.ιChainComplex (R := B) σ ≫ (((P.singularChainComplexπ B).f n ≫ A) ≫
            g)).hom (ULift.up 1)) =
          (((Q.right.ιChainComplex (R := B) σ ≫ ((P.singularChainComplexπ B).f n ≫ A)) ≫
            g).hom (ULift.up 1)) :=
        congrArg (fun t : B ⟶ R.obj B' => t.hom (ULift.up 1)) (Category.assoc _ _ _).symm
      have hshow2 : ((Q.right.ιChainComplex (R := B) σ ≫
            ((SSet.restrictScalarsChainMap φ g Q.right).f n ≫
              R.map ((P.singularChainComplexπ B').f n ≫
                ((singularRelativeCoefficientChange φ P).1.1.f n).hom A))).hom (ULift.up 1)) =
          (((Q.right.ιChainComplex (R := B) σ ≫
            (SSet.restrictScalarsChainMap φ g Q.right).f n) ≫
          R.map ((P.singularChainComplexπ B').f n ≫
            ((singularRelativeCoefficientChange φ P).1.1.f n).hom A))).hom (ULift.up 1) :=
        congrArg (fun t : B ⟶ R.obj B' => t.hom (ULift.up 1)) (Category.assoc _ _ _).symm
      rw [hshow1, e1, hshow2, e2]
    have hfin := ConcreteCategory.congr_hom hΨ C0
    show (((singularRelativeCoefficientChange φ P).1.1.f n).hom A).hom
        (((P.singularChainComplexπ B').f n).hom
          (((SSet.restrictScalarsChainMap φ g Q.right).f n).hom C0)) =
      φ ((A.hom C).down)
    rw [← hC0]
    have e4 : (((singularRelativeCoefficientChange φ P).1.1.f n).hom A).hom
        (((P.singularChainComplexπ B').f n).hom
          (((SSet.restrictScalarsChainMap φ g Q.right).f n).hom C0)) =
        (((SSet.restrictScalarsChainMap φ g Q.right).f n ≫
          R.map ((P.singularChainComplexπ B').f n ≫
            ((singularRelativeCoefficientChange φ P).1.1.f n).hom A)).hom C0) := rfl
    rw [e4, ← hΨ]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hg, hC0]
  have eL : (P.singularKronecker (R := B') (M := B') k' n
        (((P.singularCochainComplex B' k' B').homologyπ n).hom a')).hom
      (((P.singularChainComplex B').homologyπ n).hom cc) =
      (((P.singularCochainComplex B' k' B').sc n).iCycles.hom a').hom
        (((P.singularChainComplex B').sc n).iCycles.hom cc) := by
    have h := ConcreteCategory.congr_hom
      (TopPair.singularKronecker_homologyπ P k' n a') cc
    exact h
  have eR : φ (((P.singularKronecker (R := B) (M := B) k n
        (((P.singularCochainComplex B k B).homologyπ n).hom a)).hom
      (((P.singularChainComplex B).homologyπ n).hom c)).down) =
      φ (((((P.singularCochainComplex B k B).sc n).iCycles.hom a).hom
        (((P.singularChainComplex B).sc n).iCycles.hom c)).down) := by
    congr 1
    have h := ConcreteCategory.congr_hom
      (TopPair.singularKronecker_homologyπ P k n a) c
    exact congrArg ULift.down h
  rw [hΦa, hΦc, eL, eR, ha', hcc]
  exact key _ _

end HodgeAtoms

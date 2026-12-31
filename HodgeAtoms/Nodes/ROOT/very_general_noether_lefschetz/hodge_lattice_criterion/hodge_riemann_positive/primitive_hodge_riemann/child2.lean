module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff
/-- For a smooth cubic hypersurface X ⊂ P^5_C defined by a nonzero homogeneous cubic polynomial F, with integral fundamental class [X(C)] ∈ H_8(X(C); Z) and its image [X(C)]_C ∈ H_8(X(C); C), there is a unique pair (q_C, q_R) of pairings on H^4(X, C) and H^4(X, R) such that q_C(a, b) = ⟨a ∪ b, [X(C)]_C⟩ is the Kronecker evaluation of the complex cup product of a and b on [X(C)]_C, and q_R(v, w) = q_C(c v, c w) for the coefficient extension c : H^4(X, R) → H^4(X, C) (so q_R is the restriction of q_C along c). Here H^4(X, R), H^4(X, C) are Tau Ceti singular cohomology `TopCat.singularCohomology` with real, resp. complex, coefficients, c is induced by ℝ → ℂ on cochain values (`HodgeAtoms.singularCoefficientChange`, through `HodgeAtoms.singularCochainULiftIso`), the cup product is `TopCat.singularCup` and the Kronecker evaluation is `TopCat.singularKronecker`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2"]
theorem intersectionPairingExists
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let EU : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 4 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 4).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4 ((EU ℝ).inv v))
    let fundamental := Classical.choose (ExistsUnique.exists
      (HodgeAtoms.integral_complex_fundamental_class 4 Y))
    let fundamentalC := HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8 fundamental
    let RC := ModuleCat.of ℂ ℂ
    let cupC := X.singularCup ℂ (MonoidalCategory.leftUnitor RC).inv
      (MonoidalCategory.leftUnitor RC).hom 4 4 8 rfl
    ∃! (q : (H4_C → H4_C → ℂ) × (H4_R → H4_R → ℝ)),
      (∀ (a b : H4_C), q.1 a b = (X.singularKronecker ℂ 8 (cupC a b)).hom fundamentalC) ∧
      ∀ (v w : H4_R), (q.2 v w : ℂ) = q.1 (c v) (c w) := by
  intro _fourfold Y X _cp EU H4_R H4_C c fundamental fundamentalC RC cupC
  have hreal : ∀ v w : H4_R, ∃ r : ℝ,
      (r : ℂ) = (X.singularKronecker ℂ 8 (cupC (c v) (c w))).hom fundamentalC := by
    let BR := ModuleCat.of ℝ ℝ
    let BC := ModuleCat.of ℂ ℂ
    let R := ModuleCat.restrictScalars.{0} (algebraMap ℝ ℂ)
    -- a complex cochain is determined by its values on singular simplices
    have cext : ∀ (n : ℕ) (h h' : ((TopCat.toSSet.obj X).chainComplex BC).X n ⟶ BC),
        (∀ σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n)),
          (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj X) σ ≫ h).hom 1 =
            (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj X) σ ≫ h').hom 1) → h = h' := by
      intro n h h' H
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      exact LinearMap.ext_ring (H σ)
    -- the cochain-level map `ℝ → ℂ`
    let J : X.singularCochainComplex BR ℝ BR ⟶
        (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj (X.singularCochainComplex BC ℂ BC) :=
      (HodgeAtoms.singularCochainULiftIso ℝ X).1.inv ≫
        (HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.1 ≫
          (R.mapHomologicalComplex (ComplexShape.up ℕ)).map
            (HodgeAtoms.singularCochainULiftIso ℂ X).1.hom
    have Jval : ∀ (n : ℕ) (x : ((TopCat.toSSet.obj X).chainComplex BR).X n ⟶ BR)
        (σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk n))),
        (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj X) σ ≫
            ((J.f n).hom x : ((TopCat.toSSet.obj X).chainComplex BC).X n ⟶ BC)).hom 1 =
          algebraMap ℝ ℂ ((SSet.ιChainComplex (R := BR) (TopCat.toSSet.obj X) σ ≫ x).hom 1) := by
      intro n x σ
      have e1 : (J.f n).hom x = ((HodgeAtoms.singularCochainULiftIso ℂ X).1.hom.f n).hom
          (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.1.f n).hom
            (((HodgeAtoms.singularCochainULiftIso ℝ X).1.inv.f n).hom x)) := rfl
      rw [e1]
      refine ((HodgeAtoms.singularCochainULiftIso ℂ X).2 n _ σ).trans ?_
      refine ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).2.1 n _ σ).trans ?_
      congr 1
      refine ((HodgeAtoms.singularCochainULiftIso ℝ X).2 n
        (((HodgeAtoms.singularCochainULiftIso ℝ X).1.inv.f n).hom x) σ).symm.trans ?_
      have e2 : ((HodgeAtoms.singularCochainULiftIso ℝ X).1.hom.f n).hom
          (((HodgeAtoms.singularCochainULiftIso ℝ X).1.inv.f n).hom x) = x :=
        congrArg (fun g => (g.f n).hom x) (HodgeAtoms.singularCochainULiftIso ℝ X).1.inv_hom_id
      rw [e2]
    -- `homologyπ` through `mapHomologyIso`, for any restriction of scalars
    have G : ∀ {A B : Type} [Ring A] [Ring B] (f : A →+* B) (S : ShortComplex (ModuleCat.{0} B)),
        (S.map (ModuleCat.restrictScalars.{0} f)).homologyπ ≫
            (S.mapHomologyIso (ModuleCat.restrictScalars.{0} f)).hom =
          (S.mapCyclesIso (ModuleCat.restrictScalars.{0} f)).hom ≫
            (ModuleCat.restrictScalars.{0} f).map S.homologyπ := by
      intro A B _ _ f S
      let Q := ModuleCat.restrictScalars.{0} f
      have h1 : (S.mapHomologyIso Q).hom = (S.leftHomologyData.map Q).homologyIso.hom ≫
          Q.map S.leftHomologyData.homologyIso.inv :=
        congrArg Iso.hom (S.leftHomologyData.mapHomologyIso_eq Q)
      have h2 : (S.mapCyclesIso Q).hom = (S.leftHomologyData.map Q).cyclesIso.hom ≫
          Q.map S.leftHomologyData.cyclesIso.inv :=
        congrArg Iso.hom (S.leftHomologyData.mapCyclesIso_eq Q)
      change (S.map Q).homologyπ ≫ (S.mapHomologyIso Q).hom =
        (S.mapCyclesIso Q).hom ≫ Q.map S.homologyπ
      rw [h1, h2]
      have h3 := (S.leftHomologyData.map Q).homologyπ_comp_homologyIso_hom
      have h4 : (S.leftHomologyData.map Q).π ≫ Q.map S.leftHomologyData.homologyIso.inv =
          Q.map S.leftHomologyData.cyclesIso.inv ≫ Q.map S.homologyπ :=
        (Q.map_comp _ _).symm.trans
          ((congrArg Q.map S.leftHomologyData.π_comp_homologyIso_inv).trans (Q.map_comp _ _))
      calc _ = ((S.map Q).homologyπ ≫ (S.leftHomologyData.map Q).homologyIso.hom) ≫
            Q.map S.leftHomologyData.homologyIso.inv := (Category.assoc _ _ _).symm
        _ = ((S.leftHomologyData.map Q).cyclesIso.hom ≫ (S.leftHomologyData.map Q).π) ≫
            Q.map S.leftHomologyData.homologyIso.inv := by rw [h3]
        _ = (S.leftHomologyData.map Q).cyclesIso.hom ≫ ((S.leftHomologyData.map Q).π ≫
            Q.map S.leftHomologyData.homologyIso.inv) := Category.assoc _ _ _
        _ = (S.leftHomologyData.map Q).cyclesIso.hom ≫ (Q.map S.leftHomologyData.cyclesIso.inv ≫
            Q.map S.homologyπ) := whisker_eq _ h4
        _ = _ := (Category.assoc _ _ _).symm
    -- the coefficient map on the class of a real cocycle
    let j : ∀ n : ℕ, X.singularCohomology BR ℝ BR n ⟶ R.obj (X.singularCohomology BC ℂ BC n) :=
      fun n =>
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℝ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℝ X).1).inv ≫
          (HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 n ≫
            R.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
              n).mapIso (HodgeAtoms.singularCochainULiftIso ℂ X).1).hom
    have jeq : ∀ n : ℕ, j n = HomologicalComplex.homologyMap J n ≫
        (((X.singularCochainComplex BC ℂ BC).sc n).mapHomologyIso R).hom := by
      intro n
      have hnat := ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).map
          (HodgeAtoms.singularCochainULiftIso ℂ X).1.hom) R
      simp only [j, J, Functor.mapIso_inv, Functor.mapIso_hom,
        HomologicalComplex.homologyFunctor_map, HomologicalComplex.homologyMap_comp,
        (HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).2.2 n]
      exact whisker_eq _ (whisker_eq _ hnat.symm)
    have πJ : ∀ (n : ℕ) (z : (X.singularCochainComplex BR ℝ BR).cycles n),
        ∃ z' : (X.singularCochainComplex BC ℂ BC).cycles n,
          ((X.singularCochainComplex BC ℂ BC).iCycles n).hom z' =
            (J.f n).hom (((X.singularCochainComplex BR ℝ BR).iCycles n).hom z) ∧
          (j n).hom (((X.singularCochainComplex BR ℝ BR).homologyπ n).hom z) =
            ((X.singularCochainComplex BC ℂ BC).homologyπ n).hom z' := by
      intro n z
      let S := (X.singularCochainComplex BC ℂ BC).sc n
      refine ⟨(S.mapCyclesIso R).hom.hom ((HomologicalComplex.cyclesMap J n).hom z), ?_, ?_⟩
      · have e := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap J n).hom z))
          (S.mapCyclesIso_hom_iCycles R)
        have e' := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i J n)
        exact e.trans e'
      · rw [jeq]
        have e := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality J n)
        have e2 := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap J n).hom z))
          (G (algebraMap ℝ ℂ) S)
        exact (congrArg (S.mapHomologyIso R).hom.hom e).trans e2
    -- the cochain map is multiplicative for the Alexander-Whitney cup product
    have cupJ : ∀ (φ ψ : ((TopCat.toSSet.obj X).chainComplex BR).X 4 ⟶ BR),
        (J.f 8).hom (TauCeti.ChainComplex.cupCochain ℝ
          (X.alexanderWhitneyDiagonal (MonoidalCategory.leftUnitor BR).inv)
          (MonoidalCategory.leftUnitor BR).hom 4 4 8 rfl φ ψ) =
        TauCeti.ChainComplex.cupCochain ℂ
          (X.alexanderWhitneyDiagonal (MonoidalCategory.leftUnitor BC).inv)
          (MonoidalCategory.leftUnitor BC).hom 4 4 8 rfl ((J.f 4).hom φ) ((J.f 4).hom ψ) := by
      intro φ ψ
      apply cext
      intro σ
      refine (Jval 8 _ σ).trans ?_
      have h1 := TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℝ) X
        (MonoidalCategory.leftUnitor BR).inv (MonoidalCategory.leftUnitor BR).hom 4 4 8 rfl φ ψ σ
      have h2 := TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℂ) X
        (MonoidalCategory.leftUnitor BC).inv (MonoidalCategory.leftUnitor BC).hom 4 4 8 rfl
        ((J.f 4).hom φ) ((J.f 4).hom ψ) σ
      rw [h1, h2]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul]
      have tens : ∀ g h : BC ⟶ BC,
          (MonoidalCategory.leftUnitor BC).hom.hom
            ((MonoidalCategory.tensorHom g h).hom ((MonoidalCategory.leftUnitor BC).inv.hom 1)) =
            g.hom 1 * h.hom 1 := by
        intro g h
        simp only [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
          ModuleCat.MonoidalCategory.tensorHom_tmul]
        exact ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := BC) (g.hom 1) (h.hom 1)
      rw [map_mul]
      refine Eq.trans ?_ (tens _ _).symm
      exact congrArg₂ (· * ·) (Jval 4 φ _).symm (Jval 4 ψ _).symm
    -- integral chains, extended to real and complex coefficients
    let BZ := ModuleCat.of ℤ ℤ
    let AR := (HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℝ)).2.1 X
    let AC := (HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.1 X
    -- on an integral chain, the complexified real cochain takes the real value
    have hφ : ∀ (φ : ((TopCat.toSSet.obj X).chainComplex BR).X 8 ⟶ BR)
        (s : ((TopCat.toSSet.obj X).chainComplex BZ).X 8),
        ((φ.hom ((AR.f 8).hom s) : ℝ) : ℂ) =
          ((J.f 8).hom φ : ((TopCat.toSSet.obj X).chainComplex BC).X 8 ⟶ BC).hom
            ((AC.f 8).hom s) := by
      intro φ s
      let F₁ : ((TopCat.toSSet.obj X).chainComplex BZ).X 8 →+ ℂ :=
        { toFun := fun s => ((φ.hom ((AR.f 8).hom s) : ℝ) : ℂ)
          map_zero' := by
            have e₀ := (AR.f 8).hom.map_zero
            have e₁ := φ.hom.map_zero
            exact (congrArg (fun t => ((φ.hom t : ℝ) : ℂ)) e₀).trans
              ((congrArg (fun t : ℝ => (t : ℂ)) e₁).trans Complex.ofReal_zero)
          map_add' := fun x y => by
            have e₀ := (AR.f 8).hom.map_add x y
            have e₁ := φ.hom.map_add ((AR.f 8).hom x) ((AR.f 8).hom y)
            exact (congrArg (fun t => ((φ.hom t : ℝ) : ℂ)) e₀).trans
              ((congrArg (fun t : ℝ => (t : ℂ)) e₁).trans (Complex.ofReal_add _ _)) }
      let F₂ : ((TopCat.toSSet.obj X).chainComplex BZ).X 8 →+ ℂ :=
        { toFun := fun s => ((J.f 8).hom φ : ((TopCat.toSSet.obj X).chainComplex BC).X 8 ⟶ BC).hom
            ((AC.f 8).hom s)
          map_zero' := by
            have e₀ := (AC.f 8).hom.map_zero
            exact (congrArg ((J.f 8).hom φ :
              ((TopCat.toSSet.obj X).chainComplex BC).X 8 ⟶ BC).hom e₀).trans
                (((J.f 8).hom φ : ((TopCat.toSSet.obj X).chainComplex BC).X 8 ⟶ BC).hom.map_zero)
          map_add' := fun x y => by
            have e₀ := (AC.f 8).hom.map_add x y
            exact (congrArg ((J.f 8).hom φ :
              ((TopCat.toSSet.obj X).chainComplex BC).X 8 ⟶ BC).hom e₀).trans
                (((J.f 8).hom φ : ((TopCat.toSSet.obj X).chainComplex BC).X 8 ⟶ BC).hom.map_add _ _) }
      have toL : ∀ F : ((TopCat.toSSet.obj X).chainComplex BZ).X 8 →+ ℂ,
          ∃ L : ((TopCat.toSSet.obj X).chainComplex BZ).X 8 ⟶ ModuleCat.of ℤ ℂ,
            ∀ x, L.hom x = F x := fun F =>
        ⟨ModuleCat.ofHom
          { toFun := F
            map_add' := F.map_add
            map_smul' := fun n x => by simpa using map_intCast_smul F ℤ ℤ n x }, fun _ => rfl⟩
      obtain ⟨L₁, hL₁⟩ := toL F₁
      obtain ⟨L₂, hL₂⟩ := toL F₂
      have hF : L₁ = L₂ := by
        apply SSet.chainComplex_hom_ext
        intro σ
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        have s4R := (HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℝ)).2.2.2.1
          X 8 σ 1
        have s4C := (HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.1
          X 8 σ 1
        refine (hL₁ _).trans (Eq.trans ?_ (hL₂ _).symm)
        change ((φ.hom ((AR.f 8).hom
            ((SSet.ιChainComplex (R := BZ) (TopCat.toSSet.obj X) σ).hom 1)) : ℝ) : ℂ) =
          ((J.f 8).hom φ : ((TopCat.toSSet.obj X).chainComplex BC).X 8 ⟶ BC).hom
            ((AC.f 8).hom ((SSet.ιChainComplex (R := BZ) (TopCat.toSSet.obj X) σ).hom 1))
        have e₁ : (AR.f 8).hom ((SSet.ιChainComplex (R := BZ) (TopCat.toSSet.obj X) σ).hom 1) =
            (SSet.ιChainComplex (R := BR) (TopCat.toSSet.obj X) σ).hom 1 :=
          s4R.trans (by rw [map_one])
        have e₂ : (AC.f 8).hom ((SSet.ιChainComplex (R := BZ) (TopCat.toSSet.obj X) σ).hom 1) =
            (SSet.ιChainComplex (R := BC) (TopCat.toSSet.obj X) σ).hom 1 :=
          s4C.trans (by rw [map_one])
        rw [e₁, e₂]
        exact (Jval 8 φ σ).symm
      exact (hL₁ s).symm.trans ((congrArg (fun g => g.hom s) hF).trans (hL₂ s))
    -- the complexified fundamental class is the class of the extended cycle
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective
      (((TopCat.toSSet.obj X).chainComplex BZ).homologyπ 8)).1 inferInstance fundamental
    have hι : ∃ z' : ((TopCat.toSSet.obj X).chainComplex BC).cycles 8,
        (((TopCat.toSSet.obj X).chainComplex BC).iCycles 8).hom z' =
          (AC.f 8).hom ((((TopCat.toSSet.obj X).chainComplex BZ).iCycles 8).hom z) ∧
        fundamentalC = (((TopCat.toSSet.obj X).chainComplex BC).homologyπ 8).hom z' := by
      let Rρ := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
      let DC := (TopCat.toSSet.obj X).chainComplex BC
      let S := DC.sc 8
      refine ⟨(S.mapCyclesIso Rρ).hom.hom ((HomologicalComplex.cyclesMap AC 8).hom z), ?_, ?_⟩
      · have e := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap AC 8).hom z))
          (S.mapCyclesIso_hom_iCycles Rρ)
        have e' := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i AC 8)
        exact e.trans e'
      · have spec := HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)
        have h10 := spec.2.2.2.2.2.2.2.2.2.1 DC 8
        have h11 := spec.2.2.2.2.2.2.2.2.2.2.1 X 8
        have e := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality AC 8)
        have e2 := congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap AC 8).hom z))
          (G (Int.castRingHom ℂ) S)
        have e3 := (congrArg (S.mapHomologyIso Rρ).hom.hom e).trans e2
        have hfund : fundamentalC = HodgeAtoms.integralToComplexHomology
            (AlgebraicGeometry.ComplexPoint Y) 8
            ((((TopCat.toSSet.obj X).chainComplex BZ).homologyπ 8).hom z) :=
          (congrArg (HodgeAtoms.integralToComplexHomology
            (AlgebraicGeometry.ComplexPoint Y) 8) hz).symm
        refine hfund.trans ((DFunLike.congr_fun h11 _).trans (Eq.trans ?_ e3))
        exact congrArg (fun g => g.hom ((HomologicalComplex.homologyMap AC 8).hom
          (((TopCat.toSSet.obj X).chainComplex BZ).homologyπ 8 z))) (congrArg Iso.inv h10)
    obtain ⟨z', hz', hFC⟩ := hι
    intro v w
    obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((X.singularCochainComplex BR ℝ BR).homologyπ 4)).1 inferInstance v
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((X.singularCochainComplex BR ℝ BR).homologyπ 4)).1 inferInstance w
    obtain ⟨a', ha', hja⟩ := πJ 4 a
    obtain ⟨b', hb', hjb⟩ := πJ 4 b
    have hca : c (((X.singularCochainComplex BR ℝ BR).homologyπ 4).hom a) =
        ((X.singularCochainComplex BC ℂ BC).homologyπ 4).hom a' := hja
    have hcb : c (((X.singularCochainComplex BR ℝ BR).homologyπ 4).hom b) =
        ((X.singularCochainComplex BC ℂ BC).homologyπ 4).hom b' := hjb
    let dR := TauCeti.ChainComplex.cupCycles ℝ
      (X.alexanderWhitneyDiagonal (MonoidalCategory.leftUnitor BR).inv)
      (MonoidalCategory.leftUnitor BR).hom 4 4 8 rfl a b
    obtain ⟨d', hd', -⟩ := πJ 8 dR
    have hdd : TauCeti.ChainComplex.cupCycles ℂ
        (X.alexanderWhitneyDiagonal (MonoidalCategory.leftUnitor BC).inv)
        (MonoidalCategory.leftUnitor BC).hom 4 4 8 rfl a' b' = d' := by
      apply (ModuleCat.mono_iff_injective ((X.singularCochainComplex BC ℂ BC).iCycles 8)).1
        inferInstance
      rw [hd']
      have hR : ((X.singularCochainComplex BR ℝ BR).iCycles 8).hom dR =
          TauCeti.ChainComplex.cupCochain ℝ
            (X.alexanderWhitneyDiagonal (MonoidalCategory.leftUnitor BR).inv)
            (MonoidalCategory.leftUnitor BR).hom 4 4 8 rfl
            (((X.singularCochainComplex BR ℝ BR).iCycles 4).hom a)
            (((X.singularCochainComplex BR ℝ BR).iCycles 4).hom b) :=
        TauCeti.ChainComplex.iCycles_cupCycles ..
      refine (TauCeti.ChainComplex.iCycles_cupCycles ..).trans ?_
      refine (congrArg₂ (fun x y => TauCeti.ChainComplex.cupCochain ℂ
        (X.alexanderWhitneyDiagonal (MonoidalCategory.leftUnitor BC).inv)
        (MonoidalCategory.leftUnitor BC).hom 4 4 8 rfl x y) ha' hb').trans ?_
      refine (cupJ _ _).symm.trans ?_
      exact congrArg (J.f 8).hom hR.symm
    have hcup : cupC (c (((X.singularCochainComplex BR ℝ BR).homologyπ 4).hom a))
        (c (((X.singularCochainComplex BR ℝ BR).homologyπ 4).hom b)) =
        ((X.singularCochainComplex BC ℂ BC).homologyπ 8).hom d' := by
      rw [hca, hcb, ← hdd]
      exact TopCat.singularCup_homologyπ ..
    refine ⟨((((X.singularCochainComplex BR ℝ BR).iCycles 8).hom dR :
        ((TopCat.toSSet.obj X).chainComplex BR).X 8 ⟶ BR)).hom
          ((AR.f 8).hom ((((TopCat.toSSet.obj X).chainComplex BZ).iCycles 8).hom z)), ?_⟩
    rw [hcup, hFC]
    have hk := congrArg (fun g => g.hom z') (TopCat.singularKronecker_homologyπ X ℂ 8 d')
    refine Eq.trans ?_ hk.symm
    refine (hφ _ _).trans ?_
    change _ = (((X.singularCochainComplex BC ℂ BC).iCycles 8).hom d' :
      ((TopCat.toSSet.obj X).chainComplex BC).X 8 ⟶ BC).hom
        (((TopCat.toSSet.obj X).chainComplex BC).iCycles 8 |>.hom z')
    rw [hd', hz']
  choose qR hqR using hreal
  refine ⟨(fun a b ↦ (X.singularKronecker ℂ 8 (cupC a b)).hom fundamentalC, qR),
    ⟨fun _ _ ↦ rfl, fun v w ↦ hqR v w⟩, ?_⟩
  rintro ⟨q₁, q₂⟩ ⟨h₁, h₂⟩
  have e₁ : q₁ = fun a b ↦ (X.singularKronecker ℂ 8 (cupC a b)).hom fundamentalC := by
    funext a b
    exact h₁ a b
  subst e₁
  refine Prod.ext rfl ?_
  funext v w
  exact Complex.ofReal_injective ((h₂ v w).trans (hqR v w).symm)
end

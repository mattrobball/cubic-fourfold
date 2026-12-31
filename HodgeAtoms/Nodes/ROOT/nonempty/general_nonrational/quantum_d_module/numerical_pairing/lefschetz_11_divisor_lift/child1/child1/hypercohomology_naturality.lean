module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.top_open_simplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.ordinary_equiv_factorization
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public section

open CategoryTheory TopologicalSpace
open AlgebraicTopology.Singular

set_option backward.isDefEq.respectTransparency false in
/-- A degreewise coefficient-extension map of singular-cochain presheaves induces the canonical
integral-to-rational map on singular cohomology when evaluated on the top open set. This is the
cohomology-map compatibility used before passing from the presheaf complex to its sheafification. -/
@[blueprint "integral_rational_sheaf_comparison_hypercohomology"]
theorem integralRationalSheafComparisonHypercohomology
    (T : TopCat.{0}) (k : ℕ)
    (θ : singularCochainPresheafComplex ℤ T ⟶ singularCochainPresheafComplex ℚ T)
    (hdegree : ∀ (j : ℕ) (U : (Opens T)ᵒᵖ) (f : OpenCochains ℤ T U j),
      (θ.f j).app U f =
        ((HodgeAtoms.integralToRationalSheafCochainPresheafMap T).f j).app U f) :
    let F := (((evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map θ
    ((AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℚ T k).symm.toAddMonoidHom).comp
      ((HomologicalComplex.homologyMap F k).hom.comp
        (AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ T k).toAddMonoidHom) =
      HodgeAtoms.integralToRationalCohomology T k := by
  have hθ : θ = HodgeAtoms.integralToRationalSheafCochainPresheafMap T := by
    ext j U f
    exact hdegree j U f
  subst hθ
  let Φ := HodgeAtoms.integralToRationalSheafCochainPresheafMap T
  have ha : ∀ (k' : ℕ) (U' : (Opens T)ᵒᵖ) (v : OpenCochains ℤ T U' k')
      (σ : (TopCat.toSSet.obj ((Opens.toTopCat T).obj U'.unop)).obj
        (.op (SimplexCategory.mk k'))),
      let S' := TopCat.toSSet.obj ((Opens.toTopCat T).obj U'.unop)
      let w : OpenCochains ℚ T U' k' := (Φ.f k').app U' v
      w ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) S' σ).hom 1) =
        (Int.castRingHom ℚ)
          (v ((SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) S' σ).hom 1)) := by
    intro k' U' v σ
    exact HodgeAtoms.integralToRationalSheafCochainPresheafMap_spec T k' U'
      (ModuleCat.ofHom v) σ
  let aTop := (((evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map Φ
  let aRaw : globalRawSingularCochainComplex ℤ T ⟶
      globalRawSingularCochainComplex ℚ T := aTop
  let F (R : Type) [CommRing R] := forget₂ (ModuleCat R) AddCommGrpCat
  let G (R : Type) [CommRing R] := (F R).mapHomologicalComplex (ComplexShape.up ℕ)
  let Plain (R : Type) [CommRing R] :=
    T.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)
  let e (R : Type) [CommRing R] := globalRawSingularCochainComplexIso R T ≪≫
    (G R).mapIso ((singularCochainComplexIsoTopOpen R T).symm ≪≫
      (bettiHcCochainIso R T).symm)
  let call : Plain ℤ ⟶ (ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplex
        (ComplexShape.up ℕ) |>.obj (Plain ℚ) :=
    (HodgeAtoms.singularCochainULiftIso ℤ T).1.inv ≫
      (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) T).1.1 ≫
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (HodgeAtoms.singularCochainULiftIso ℚ T).1.hom
  let c := (G ℤ).map call
  let U : (Opens T)ᵒᵖ := .op ⊤
  let S := TopCat.toSSet.obj ((Opens.toTopCat T).obj U.unop)
  let incl := TopCat.toSSet.map (Opens.inclusionTopIso T).hom
  let B (R : Type) [CommRing R] := ModuleCat.of R (ULift.{0} R)
  have hValue (R : Type) [CommRing R] (k' : ℕ)
      (v : ((TopCat.toSSet.obj T).chainComplex (ModuleCat.of R R)).X k' ⟶
        ModuleCat.of R R)
      (σ : S.obj (Opposite.op (SimplexCategory.mk k'))) :
      let w : OpenCochains R T U k' := (e R).inv.f k' v
      w ((SSet.ιChainComplex (R := ModuleCat.of R R) S σ).hom 1) =
        ((SSet.ιChainComplex (R := ModuleCat.of R R) (TopCat.toSSet.obj T)
          (incl.app _ σ) ≫ v).hom 1) := by
    let r := globalRawSingularCochainComplexIso R T
    let t := singularCochainComplexIsoTopOpen R T
    let b := bettiHcCochainIso R T
    have he : (e R).inv ≫ r.hom = (G R).map (b.hom ≫ t.hom) := by
      let f := (G R).map (b.hom ≫ t.hom)
      change (f ≫ r.inv) ≫ r.hom = _
      calc
        _ = f ≫ (r.inv ≫ r.hom) := Category.assoc _ _ _
        _ = f := (congrArg (f ≫ ·) r.inv_hom_id).trans (Category.comp_id f)
        _ = (G R).map (b.hom ≫ t.hom) := rfl
    have hw : (globalRawSingularCochainComplexIso R T).hom.f k' ((e R).inv.f k' v) =
        ((G R).map (b.hom ≫ t.hom)).f k' v :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he k') v
    rw [globalRawSingularCochainComplexIso_hom_f_apply] at hw
    dsimp only
    rw [hw]
    let actual : OpenCochains R T U k' := t.hom.f k' (b.hom.f k' v)
    let w : Module.Dual R ((SingularChainComplex R T).X k') := b.hom.f k' v
    let τ := incl.app _ σ
    change actual ((SSet.ιChainComplex (R := ModuleCat.of R R) S σ).hom 1) = _
    have htop : actual ((SSet.ιChainComplex (R := ModuleCat.of R R) S σ).hom 1) =
        w ((SSet.ιChainComplex (R := ModuleCat.of R R) (TopCat.toSSet.obj T) τ).hom 1) :=
      HodgeAtoms.TwistInvariance.singularCochainComplexIsoTopOpen_simplex R T k'
        (b.hom.f k' v) σ
    rw [htop]
    rw [show w = v.hom from bettiHcCochainIso_hom_f_apply R T k' v]
    rfl
  have hCochain : (e ℤ).inv ≫ aRaw = c ≫ (e ℚ).inv := by
    ext k' : 1
    apply AddCommGrpCat.ext
    intro v
    let vQ : OpenCochains ℤ T U k' := (e ℤ).inv.f k' v
    let lhs : OpenCochains ℚ T U k' := (Φ.f k').app U vQ
    let rhs : OpenCochains ℚ T U k' := (e ℚ).inv.f k' (c.f k' v)
    change lhs = rhs
    apply (fun h : ModuleCat.ofHom lhs = ModuleCat.ofHom rhs =>
      congrArg ModuleCat.Hom.hom h)
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change lhs ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) S σ).hom 1) =
      rhs ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) S σ).hom 1)
    rw [show lhs ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) S σ).hom 1) =
        (Int.castRingHom ℚ)
          (vQ ((SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) S σ).hom 1)) from
        ha k' U vQ σ, hValue ℤ k' v σ, hValue ℚ k' (c.f k' v) σ]
    have h1 := (HodgeAtoms.singularCochainULiftIso ℚ T).2 k'
      (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) T).1.1.f k')
        ((HodgeAtoms.singularCochainULiftIso ℤ T).1.inv.f k' v)) (incl.app _ σ)
    have h2 := (HodgeAtoms.singularCoefficientChange (Int.castRingHom ℚ) T).2.1 k'
      ((HodgeAtoms.singularCochainULiftIso ℤ T).1.inv.f k' v) (incl.app _ σ)
    have h3 : ((SSet.ιChainComplex (R := B ℤ) (TopCat.toSSet.obj T) (incl.app _ σ) ≫
        ((HodgeAtoms.singularCochainULiftIso ℤ T).1.inv.f k' v)).hom (ULift.up 1)).down =
        ((SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj T)
          (incl.app _ σ) ≫ v).hom 1) := by
      have hinv := (HodgeAtoms.singularCochainULiftIso ℤ T).2 k'
        ((HodgeAtoms.singularCochainULiftIso ℤ T).1.inv.f k' v) (incl.app _ σ)
      have hcomp : ((HodgeAtoms.singularCochainULiftIso ℤ T).1.hom.f k').hom
          ((HodgeAtoms.singularCochainULiftIso ℤ T).1.inv.f k' v) = v :=
        ConcreteCategory.congr_hom
          (HomologicalComplex.congr_hom (HodgeAtoms.singularCochainULiftIso ℤ T).1.inv_hom_id k') v
      rw [hcomp] at hinv
      exact hinv.symm
    exact ((congrArg (Int.castRingHom ℚ) h3).symm.trans h2.symm).trans h1.symm
  have hCochain' : aRaw ≫ (e ℚ).hom = (e ℤ).hom ≫ c := by
    apply (cancel_epi (e ℤ).inv).mp
    calc
      _ = ((e ℤ).inv ≫ aRaw) ≫ (e ℚ).hom := (Category.assoc _ _ _).symm
      _ = (c ≫ (e ℚ).inv) ≫ (e ℚ).hom := congrArg (· ≫ (e ℚ).hom) hCochain
      _ = c ≫ ((e ℚ).inv ≫ (e ℚ).hom) := Category.assoc _ _ _
      _ = c := (congrArg (c ≫ ·) (e ℚ).inv_hom_id).trans (Category.comp_id c)
      _ = (e ℤ).inv ≫ ((e ℤ).hom ≫ c) := (Iso.inv_hom_id_assoc (e ℤ) c).symm
  have hHomology : HomologicalComplex.homologyMap aRaw k ≫
        HomologicalComplex.homologyMap (e ℚ).hom k =
      HomologicalComplex.homologyMap (e ℤ).hom k ≫ HomologicalComplex.homologyMap c k :=
    (HomologicalComplex.homologyMap_comp _ _ k).symm.trans <|
      (congrArg (fun f => HomologicalComplex.homologyMap f k) hCochain').trans <|
        HomologicalComplex.homologyMap_comp _ _ k
  let P := ModuleCat.restrictScalars (Int.castRingHom ℚ)
  let H (R : Type) [CommRing R] (A : CochainComplex (ModuleCat R) ℕ) :=
    (A.sc k).mapHomologyIso (F R)
  have hNat (R : Type) [CommRing R] {A D : CochainComplex (ModuleCat R) ℕ}
      (f : A ⟶ D) :
      HomologicalComplex.homologyMap ((G R).map f) k ≫ (H R D).hom =
        (H R A).hom ≫ (F R).map (HomologicalComplex.homologyMap f k) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℕ) k).map f)
      (F R)
  let d (R : Type) [CommRing R] := (bettiHcCochainIso R T).symm
  have hTransport (R : Type) [CommRing R] (z : Cohomology R T k) :
      (((HomologicalComplex.homologyMap (e R).hom k) ≫ (H R (Plain R)).hom) :
        (globalRawSingularCochainComplex R T).homology k ⟶
          (F R).obj ((Plain R).homology k))
        (ordinarySingularCohomologyEquivGlobalRaw R T k z) =
        (HodgeAtoms.cochainModelComparison R T k).hom z := by
    let t := singularCochainComplexIsoTopOpen R T
    let r := globalRawSingularCochainComplexIso R T
    have he : (e R).hom = r.hom ≫ (G R).map t.inv ≫ (G R).map (d R).hom := by
      change r.hom ≫ (G R).map (t.inv ≫ (d R).hom) = _
      exact congrArg (r.hom ≫ ·) ((G R).map_comp t.inv (d R).hom)
    have hh : HomologicalComplex.homologyMap (e R).hom k ≫ (H R (Plain R)).hom =
        HomologicalComplex.homologyMap r.hom k ≫
          (H R (TopOpenSingularChainComplex R T).linearDualCochainComplex).hom ≫
          (F R).map (HomologicalComplex.homologyMap t.inv k) ≫
          (F R).map (HomologicalComplex.homologyMap (d R).hom k) := by
      erw [he, HomologicalComplex.homologyMap_comp r.hom _ k,
        HomologicalComplex.homologyMap_comp ((G R).map t.inv) ((G R).map (d R).hom) k]
      let q := HomologicalComplex.homologyMap r.hom k
      exact (Category.assoc q _ _).trans <| congrArg (q ≫ ·) <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (hNat R (d R).hom)).trans <|
            (reassoc_of% (hNat R t.inv)) ((F R).map (HomologicalComplex.homologyMap (d R).hom k))
    rw [hh, HodgeAtoms.TwistInvariance.ordinarySingularCohomologyEquivGlobalRaw_factorization]
    let I := HomologicalComplex.homologyMapIso r k
    let J := H R (TopOpenSingularChainComplex R T).linearDualCochainComplex
    let K := (F R).mapIso (HomologicalComplex.homologyMapIso t k)
    let j := HomologicalComplex.homologyMap (d R).hom k
    change j (K.addCommGroupIsoToAddEquiv.symm
      (J.addCommGroupIsoToAddEquiv (I.addCommGroupIsoToAddEquiv
        (I.addCommGroupIsoToAddEquiv.symm
          (J.addCommGroupIsoToAddEquiv.symm (K.addCommGroupIsoToAddEquiv z)))))) = _
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
    erw [HodgeAtoms.cochainModelComparison_eq_homologyMapIso]
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.homologyMapIso_hom (bettiHcCochainIso R T).symm k).symm z
  have hcoeff : HomologicalComplex.homologyMap c k ≫ (H ℚ (Plain ℚ)).hom =
      (H ℤ (Plain ℤ)).hom ≫ (F ℤ).map (HodgeAtoms.integralCoefficientMap T k) := by
    rw [HodgeAtoms.integralCoefficientMap_eq]
    erw [(F ℤ).map_comp]
    let A := (Plain ℚ).sc k
    let hA := A.homologyData.left
    have hforget : ((A.map P).mapHomologyIso (F ℤ)).hom ≫
        (F ℤ).map (A.mapHomologyIso P).hom = (A.mapHomologyIso (F ℚ)).hom := by
      erw [ShortComplex.LeftHomologyData.mapHomologyIso_eq (hA.map P) (F ℤ)]
      let h₁ := (hA.map P).map (F ℤ)
      let h₂ := hA.map (F ℚ)
      change (h₁.homologyIso.hom ≫ (F ℤ).map (hA.map P).homologyIso.inv) ≫
        (F ℤ).map (hA.map P).homologyIso.hom = h₂.homologyIso.hom
      erw [Category.assoc, ← (F ℤ).map_comp, Iso.inv_hom_id, (F ℤ).map_id, Category.comp_id]
      have hi : h₁.cyclesIso.hom = h₂.cyclesIso.hom := by
        apply (cancel_mono h₁.i).mp
        exact h₁.cyclesIso_hom_comp_i.trans h₂.cyclesIso_hom_comp_i.symm
      apply (cancel_epi (A.map (F ℚ)).homologyπ).mp
      exact h₁.homologyπ_comp_homologyIso_hom.trans <|
        (congrArg (· ≫ h₁.π) hi).trans h₂.homologyπ_comp_homologyIso_hom.symm
    let g := call
    let q := HomologicalComplex.homologyMap c k
    let i := ((A.map P).mapHomologyIso (F ℤ)).hom
    let j := (F ℤ).map (A.mapHomologyIso P).hom
    let gH := (F ℤ).map (HomologicalComplex.homologyMap g k)
    calc
      q ≫ (H ℚ (Plain ℚ)).hom = q ≫ (i ≫ j) := congrArg (q ≫ ·) hforget.symm
      _ = (q ≫ i) ≫ j := (Category.assoc q i j).symm
      _ = ((H ℤ (Plain ℤ)).hom ≫ gH) ≫ j := congrArg (· ≫ j) (hNat ℤ g)
      _ = (H ℤ (Plain ℤ)).hom ≫ (gH ≫ j) := Category.assoc _ _ _
  have h := congrArg (fun f => f ≫ (H ℚ (Plain ℚ)).hom) hHomology
  let j := (F ℤ).map (HodgeAtoms.integralCoefficientMap T k)
  let q := HomologicalComplex.homologyMap (e ℤ).hom k
  have h' := h.trans <| (Category.assoc q _ _).trans <|
    (congrArg (q ≫ ·) hcoeff).trans (Category.assoc q (H ℤ (Plain ℤ)).hom j).symm
  refine AddMonoidHom.ext fun x => ?_
  show (ordinarySingularCohomologyEquivGlobalRaw ℚ T k).symm
      (HomologicalComplex.homologyMap aRaw k
        (ordinarySingularCohomologyEquivGlobalRaw ℤ T k x)) =
    HodgeAtoms.integralToRationalCohomology T k x
  have hcompQ : (HodgeAtoms.cochainModelComparison ℚ T k).hom
        (HodgeAtoms.integralToRationalCohomology T k x) =
      (HodgeAtoms.integralCoefficientMap T k).hom
        ((HodgeAtoms.cochainModelComparison ℤ T k).hom x) := by
    rw [HodgeAtoms.integralToRationalCohomology_apply]
    exact ModuleCat.hom_inv_apply (HodgeAtoms.cochainModelComparison ℚ T k) _
  apply (HodgeAtoms.cochainModelComparison ℚ T k).toLinearEquiv.injective
  change (HodgeAtoms.cochainModelComparison ℚ T k).hom _ = (HodgeAtoms.cochainModelComparison ℚ T k).hom _
  rw [hcompQ]
  let y := HomologicalComplex.homologyMap aRaw k
    (ordinarySingularCohomologyEquivGlobalRaw ℤ T k x)
  have hy := hTransport ℚ ((ordinarySingularCohomologyEquivGlobalRaw ℚ T k).symm y)
  rw [AddEquiv.apply_symm_apply] at hy
  have hx := ConcreteCategory.congr_hom h'
    (ordinarySingularCohomologyEquivGlobalRaw ℤ T k x)
  exact hy.symm.trans (hx.trans (congrArg j (hTransport ℤ x)))

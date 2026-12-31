module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.top_open_simplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.ordinary_equiv_factorization
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace
open scoped Simplicial

namespace HodgeAtoms.TwistInvariance

set_option backward.isDefEq.respectTransparency false in
/-- The cochain-model and ULift identifications preserve pointwise change of coefficients. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti"]
theorem rawSingularToBettiCohomology_map
    (T : TopCat.{0}) (n : ℕ)
    (a : singularCochainPresheafComplex ℚ T ⟶ singularCochainPresheafComplex ℂ T)
    (ha :
      (∀ (k : ℕ) (U : (Opens T)ᵒᵖ) (v : OpenCochains ℚ T U k)
        (σ : (TopCat.toSSet.obj ((Opens.toTopCat T).obj U.unop)).obj
          (.op (SimplexCategory.mk k))),
        let S := TopCat.toSSet.obj ((Opens.toTopCat T).obj U.unop)
        let w : OpenCochains ℂ T U k := (a.f k).app U v
        w ((SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) S σ).hom 1) =
          algebraMap ℚ ℂ (v ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) S σ).hom 1)))) :
    let aTop := (((evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map a
    let LQ := ((cochainModelComparison ℚ T n).toLinearEquiv.trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ T).1).toLinearEquiv.symm).toAddEquiv
    let LC := ((cochainModelComparison ℂ T n).toLinearEquiv.trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv).toAddEquiv
    ∀ x : Cohomology ℚ T n,
      LC ((ordinarySingularCohomologyEquivGlobalRaw ℂ T n).symm
        (HomologicalComplex.homologyMap aTop n
          (ordinarySingularCohomologyEquivGlobalRaw ℚ T n x))) =
        ((rationalToComplexBettiCoefficients T).1.2.1 n).hom (LQ x) := by
  intro aTop LQ LC x
  let aRaw : globalRawSingularCochainComplex ℚ T ⟶ globalRawSingularCochainComplex ℂ T :=
    aTop
  let F (R : Type) [CommRing R] := forget₂ (ModuleCat R) AddCommGrpCat
  let G (R : Type) [CommRing R] := (F R).mapHomologicalComplex (ComplexShape.up ℕ)
  let e (R : Type) [CommRing R] := globalRawSingularCochainComplexIso R T ≪≫
    (G R).mapIso ((singularCochainComplexIsoTopOpen R T).symm ≪≫
      (bettiHcCochainIso R T).symm ≪≫ (singularCochainULiftIso R T).1.symm)
  let c := (G ℚ).map (rationalToComplexBettiCoefficients T).1.1
  let U : (Opens T)ᵒᵖ := .op ⊤
  let S := TopCat.toSSet.obj ((Opens.toTopCat T).obj U.unop)
  let incl := TopCat.toSSet.map (Opens.inclusionTopIso T).hom
  let B (R : Type) [CommRing R] := ModuleCat.of R (ULift.{0} R)
  have hValue (R : Type) [CommRing R] (k : ℕ)
      (v : ((TopCat.toSSet.obj T).chainComplex (B R)).X k ⟶ B R)
      (σ : S _⦋k⦌) :
      let w : OpenCochains R T U k := (e R).inv.f k v
      w ((SSet.ιChainComplex (R := ModuleCat.of R R) S σ).hom 1) =
        ((SSet.ιChainComplex (R := B R) (TopCat.toSSet.obj T) (incl.app _ σ) ≫
          v).hom (ULift.up 1)).down := by
    let r := globalRawSingularCochainComplexIso R T
    let t := singularCochainComplexIsoTopOpen R T
    let b := bettiHcCochainIso R T
    let u := (singularCochainULiftIso R T).1
    have he : (e R).inv ≫ r.hom = (G R).map (u.hom ≫ b.hom ≫ t.hom) := by
      let f := (G R).map ((u.hom ≫ b.hom) ≫ t.hom)
      change (f ≫ r.inv) ≫ r.hom = _
      calc
        _ = f ≫ (r.inv ≫ r.hom) := Category.assoc _ _ _
        _ = f := (congrArg (f ≫ ·) r.inv_hom_id).trans (Category.comp_id f)
        _ = (G R).map (u.hom ≫ b.hom ≫ t.hom) :=
          congrArg (G R).map (Category.assoc u.hom b.hom t.hom)
    have hw : (globalRawSingularCochainComplexIso R T).hom.f k ((e R).inv.f k v) =
        ((G R).map (u.hom ≫ b.hom ≫ t.hom)).f k v :=
      ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he k) v
    rw [globalRawSingularCochainComplexIso_hom_f_apply] at hw
    dsimp only
    rw [hw]
    let v' := (u.hom.f k).hom v
    let actual : OpenCochains R T U k := t.hom.f k (b.hom.f k v')
    let w : Module.Dual R ((SingularChainComplex R T).X k) := b.hom.f k v'
    let τ := incl.app _ σ
    change actual ((SSet.ιChainComplex (R := ModuleCat.of R R) S σ).hom 1) = _
    have htop : actual ((SSet.ιChainComplex (R := ModuleCat.of R R) S σ).hom 1) =
        w ((SSet.ιChainComplex (R := ModuleCat.of R R) (TopCat.toSSet.obj T) τ).hom 1) :=
      singularCochainComplexIsoTopOpen_simplex R T k (b.hom.f k v') σ
    rw [htop]
    rw [show w = v'.hom from bettiHcCochainIso_hom_f_apply R T k v']
    exact (singularCochainULiftIso R T).2 k v τ
  have hCochain : (e ℚ).inv ≫ aRaw = c ≫ (e ℂ).inv := by
    ext k : 1
    apply AddCommGrpCat.ext
    intro v
    let vQ : OpenCochains ℚ T U k := (e ℚ).inv.f k v
    let lhs : OpenCochains ℂ T U k := (a.f k).app U vQ
    let rhs : OpenCochains ℂ T U k := (e ℂ).inv.f k (c.f k v)
    change lhs = rhs
    apply (fun h : ModuleCat.ofHom lhs = ModuleCat.ofHom rhs => congrArg ModuleCat.Hom.hom h)
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change lhs ((SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) S σ).hom 1) =
      rhs ((SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) S σ).hom 1)
    rw [show lhs ((SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) S σ).hom 1) =
      algebraMap ℚ ℂ (vQ ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) S σ).hom 1)) from
      ha k U vQ σ, hValue ℚ k v σ, hValue ℂ k (c.f k v) σ]
    have hc := (singularCoefficientChange (algebraMap ℚ ℂ) T).2.1 k v (incl.app _ σ)
    have hmap := (rationalToComplexBettiCoefficients T).2.1
    simpa only [c, G, F, Functor.mapHomologicalComplex_map_f, hmap, ModuleCat.forget₂_map,
      AddCommGrpCat.ofHom_apply, LinearMap.toAddMonoidHom_coe] using! hc.symm
  have hCochain' : aRaw ≫ (e ℂ).hom = (e ℚ).hom ≫ c := by
    apply (cancel_epi (e ℚ).inv).mp
    calc
      _ = ((e ℚ).inv ≫ aRaw) ≫ (e ℂ).hom := (Category.assoc _ _ _).symm
      _ = (c ≫ (e ℂ).inv) ≫ (e ℂ).hom := congrArg (· ≫ (e ℂ).hom) hCochain
      _ = c ≫ ((e ℂ).inv ≫ (e ℂ).hom) := Category.assoc _ _ _
      _ = c := (congrArg (c ≫ ·) (e ℂ).inv_hom_id).trans (Category.comp_id c)
      _ = (e ℚ).inv ≫ ((e ℚ).hom ≫ c) := (Iso.inv_hom_id_assoc (e ℚ) c).symm
  have hHomology : HomologicalComplex.homologyMap aRaw n ≫
        HomologicalComplex.homologyMap (e ℂ).hom n =
      HomologicalComplex.homologyMap (e ℚ).hom n ≫ HomologicalComplex.homologyMap c n :=
    (HomologicalComplex.homologyMap_comp _ _ n).symm.trans <|
      (congrArg (fun f => HomologicalComplex.homologyMap f n) hCochain').trans <|
        HomologicalComplex.homologyMap_comp _ _ n
  let M (R : Type) [CommRing R] := T.singularCochainComplex (B R) R (B R)
  let P := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let H (R : Type) [CommRing R] (A : CochainComplex (ModuleCat R) ℕ) :=
    (A.sc n).mapHomologyIso (F R)
  have hNat (R : Type) [CommRing R] {A D : CochainComplex (ModuleCat R) ℕ}
      (f : A ⟶ D) :
      HomologicalComplex.homologyMap ((G R).map f) n ≫ (H R D).hom =
        (H R A).hom ≫ (F R).map (HomologicalComplex.homologyMap f n) :=
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat R) (ComplexShape.up ℕ) n).map f)
      (F R)
  let d (R : Type) [CommRing R] :=
    (bettiHcCochainIso R T).symm ≪≫ (singularCochainULiftIso R T).1.symm
  let L (R : Type) [CommRing R] :=
    ((cochainModelComparison R T n).toLinearEquiv.trans
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso R T).1.symm n).toLinearEquiv
      ).toAddEquiv
  have hTransport (R : Type) [CommRing R] (z : Cohomology R T n) :
      (((HomologicalComplex.homologyMap (e R).hom n) ≫ (H R (M R)).hom) :
        (globalRawSingularCochainComplex R T).homology n ⟶
          (F R).obj ((M R).homology n))
        (ordinarySingularCohomologyEquivGlobalRaw R T n z) = L R z := by
    let t := singularCochainComplexIsoTopOpen R T
    let r := globalRawSingularCochainComplexIso R T
    have he : (e R).hom = r.hom ≫ (G R).map t.inv ≫ (G R).map (d R).hom := by
      change r.hom ≫ (G R).map (t.inv ≫ (d R).hom) = _
      exact congrArg (r.hom ≫ ·) ((G R).map_comp t.inv (d R).hom)
    have hh : HomologicalComplex.homologyMap (e R).hom n ≫ (H R (M R)).hom =
        HomologicalComplex.homologyMap r.hom n ≫
          (H R (TopOpenSingularChainComplex R T).linearDualCochainComplex).hom ≫
          (F R).map (HomologicalComplex.homologyMap t.inv n) ≫
          (F R).map (HomologicalComplex.homologyMap (d R).hom n) := by
      erw [he, HomologicalComplex.homologyMap_comp r.hom _ n,
        HomologicalComplex.homologyMap_comp ((G R).map t.inv) ((G R).map (d R).hom) n]
      let q := HomologicalComplex.homologyMap r.hom n
      exact (Category.assoc q _ _).trans <| congrArg (q ≫ ·) <|
        (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (hNat R (d R).hom)).trans <|
            (reassoc_of% (hNat R t.inv)) ((F R).map (HomologicalComplex.homologyMap (d R).hom n))
    rw [hh, ordinarySingularCohomologyEquivGlobalRaw_factorization]
    let I := HomologicalComplex.homologyMapIso r n
    let J := H R (TopOpenSingularChainComplex R T).linearDualCochainComplex
    let K := (F R).mapIso (HomologicalComplex.homologyMapIso t n)
    let j := HomologicalComplex.homologyMap (d R).hom n
    change j (K.addCommGroupIsoToAddEquiv.symm
      (J.addCommGroupIsoToAddEquiv (I.addCommGroupIsoToAddEquiv
        (I.addCommGroupIsoToAddEquiv.symm
          (J.addCommGroupIsoToAddEquiv.symm (K.addCommGroupIsoToAddEquiv z)))))) = _
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
    let u := (singularCochainULiftIso R T).1.inv
    change j z = HomologicalComplex.homologyMap u n ((cochainModelComparison R T n).hom z)
    erw [cochainModelComparison_eq_homologyMapIso]
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.homologyMap_comp (bettiHcCochainIso R T).inv u n) z
  have hBetti : HomologicalComplex.homologyMap c n ≫ (H ℂ (M ℂ)).hom =
      (H ℚ (M ℚ)).hom ≫ (F ℚ).map ((rationalToComplexBettiCoefficients T).1.2.1 n) := by
    have hmap := (rationalToComplexBettiCoefficients T).2.2.1 n
    have hchange := (singularCoefficientChange (algebraMap ℚ ℂ) T).2.2 n
    erw [hmap, hchange, (F ℚ).map_comp]
    let A := (M ℂ).sc n
    let hA := A.homologyData.left
    have hforget : ((A.map P).mapHomologyIso (F ℚ)).hom ≫
        (F ℚ).map (A.mapHomologyIso P).hom = (A.mapHomologyIso (F ℂ)).hom := by
      erw [ShortComplex.LeftHomologyData.mapHomologyIso_eq (hA.map P) (F ℚ)]
      let h₁ := (hA.map P).map (F ℚ)
      let h₂ := hA.map (F ℂ)
      change (h₁.homologyIso.hom ≫ (F ℚ).map (hA.map P).homologyIso.inv) ≫
        (F ℚ).map (hA.map P).homologyIso.hom = h₂.homologyIso.hom
      erw [Category.assoc, ← (F ℚ).map_comp, Iso.inv_hom_id, (F ℚ).map_id, Category.comp_id]
      have hi : h₁.cyclesIso.hom = h₂.cyclesIso.hom := by
        apply (cancel_mono h₁.i).mp
        exact h₁.cyclesIso_hom_comp_i.trans h₂.cyclesIso_hom_comp_i.symm
      apply (cancel_epi (A.map (F ℂ)).homologyπ).mp
      exact h₁.homologyπ_comp_homologyIso_hom.trans <|
        (congrArg (· ≫ h₁.π) hi).trans h₂.homologyπ_comp_homologyIso_hom.symm
    let g := (singularCoefficientChange (algebraMap ℚ ℂ) T).1.1
    let q := HomologicalComplex.homologyMap c n
    let i := ((A.map P).mapHomologyIso (F ℚ)).hom
    let j := (F ℚ).map (A.mapHomologyIso P).hom
    let gH := (F ℚ).map (HomologicalComplex.homologyMap g n)
    calc
      q ≫ (H ℂ (M ℂ)).hom = q ≫ (i ≫ j) := congrArg (q ≫ ·) hforget.symm
      _ = (q ≫ i) ≫ j := (Category.assoc q i j).symm
      _ = ((H ℚ (M ℚ)).hom ≫ gH) ≫ j := congrArg (· ≫ j) (hNat ℚ g)
      _ = (H ℚ (M ℚ)).hom ≫ (gH ≫ j) := Category.assoc _ _ _
  have h := congrArg (fun f => f ≫ (H ℂ (M ℂ)).hom) hHomology
  let j := (F ℚ).map ((rationalToComplexBettiCoefficients T).1.2.1 n)
  let q := HomologicalComplex.homologyMap (e ℚ).hom n
  have h' := h.trans <| (Category.assoc q _ _).trans <|
    (congrArg (q ≫ ·) hBetti).trans (Category.assoc q (H ℚ (M ℚ)).hom j).symm
  have hx := ConcreteCategory.congr_hom h' (ordinarySingularCohomologyEquivGlobalRaw ℚ T n x)
  let y := HomologicalComplex.homologyMap aRaw n
    (ordinarySingularCohomologyEquivGlobalRaw ℚ T n x)
  have hy := hTransport ℂ ((ordinarySingularCohomologyEquivGlobalRaw ℂ T n).symm y)
  rw [AddEquiv.apply_symm_apply] at hy
  exact hy.symm.trans (hx.trans (congrArg j (hTransport ℚ x)))

end HodgeAtoms.TwistInvariance

end

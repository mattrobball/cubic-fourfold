module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.top_open_simplex
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj

public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.ordinary_equiv_factorization
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks

public section

open CategoryTheory HomologicalComplex TopologicalSpace Opposite AlgebraicTopology.Singular

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms
/-- Represent the ordinary class on the top open by the very same cochain,
pulled back along the top-open inclusion. -/
theorem cechDeRham_rawClass (X : TopCat.{0}) (n : ℕ)
    (c : (SingularCochainComplex ℤ X).cycles n) :
    ∃ y : (globalRawSingularCochainComplex ℤ X).cycles n,
      ordinarySingularCohomologyEquivGlobalRaw ℤ X n
        ((SingularCochainComplex ℤ X).homologyπ n c) =
        (globalRawSingularCochainComplex ℤ X).homologyπ n y ∧
      (globalRawSingularCochainComplex ℤ X).iCycles n y =
        (singularCochainComplexIsoTopOpen ℤ X).hom.f n
          ((SingularCochainComplex ℤ X).iCycles n c) := by
  let F := forget₂ (ModuleCat ℤ) AddCommGrpCat
  let K := (TopOpenSingularChainComplex ℤ X).linearDualCochainComplex
  let e := singularCochainComplexIsoTopOpen ℤ X
  let g := globalRawSingularCochainComplexIso ℤ X
  let b : K.cycles n := cyclesMap e.hom n c
  let a : (topOpenForgottenSingularCochainComplex ℤ X).cycles n :=
    ((K.sc n).mapCyclesIso F).inv b
  refine ⟨cyclesMap g.inv n a, ?_, ?_⟩
  · have hb : HomologicalComplex.homologyMap e.hom n ((SingularCochainComplex ℤ X).homologyπ n c) =
        K.homologyπ n b := ConcreteCategory.congr_hom (homologyπ_naturality e.hom n) c
    have ha : ((K.sc n).mapHomologyIso F).inv (K.homologyπ n b) =
        (topOpenForgottenSingularCochainComplex ℤ X).homologyπ n a := by
      have h : ((K.sc n).mapHomologyIso F).hom
          ((topOpenForgottenSingularCochainComplex ℤ X).homologyπ n a) =
          K.homologyπ n b :=
        ConcreteCategory.congr_hom ((Stacks.CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_homologyπ (K.sc n)) F) b
      exact (congrArg (fun x => ((K.sc n).mapHomologyIso F).inv x) h.symm).trans
        (Iso.hom_inv_id_apply _ _)
    rw [TwistInvariance.ordinarySingularCohomologyEquivGlobalRaw_factorization]
    change HomologicalComplex.homologyMap g.inv n (((K.sc n).mapHomologyIso F).inv
      (HomologicalComplex.homologyMap e.hom n ((SingularCochainComplex ℤ X).homologyπ n c))) = _
    rw [hb, ha]
    exact ConcreteCategory.congr_hom (homologyπ_naturality g.inv n) a
  · have ha : (topOpenForgottenSingularCochainComplex ℤ X).iCycles n a =
        K.iCycles n b :=
      ConcreteCategory.congr_hom ((Stacks.CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_iCycles (K.sc n)) F) b
    have hi : (globalRawSingularCochainComplex ℤ X).iCycles n (cyclesMap g.inv n a) =
        g.inv.f n ((topOpenForgottenSingularCochainComplex ℤ X).iCycles n a) :=
      ConcreteCategory.congr_hom (cyclesMap_i g.inv n) a
    have hg : ∀ x, g.hom.f n (g.inv.f n x) = x := by
      intro x
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, g.inv_hom_id,
        HomologicalComplex.id_f]
      exact ConcreteCategory.id_apply _
    refine hi.trans ?_
    refine (globalRawSingularCochainComplexIso_hom_f_apply ℤ X n _).symm.trans ?_
    exact (hg _).trans (ha.trans (ConcreteCategory.congr_hom (cyclesMap_i e.hom n) c))



/-- Restriction of a global cochain, read on a simplex of the open set. -/
private theorem cechDeRham_rawValue (X : TopCat.{0}) (n : ℕ) (W : Opens X)
    (v : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶ ModuleCat.of ℤ ℤ)
    (σ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj W)).obj (op (SimplexCategory.mk n))) :
    let e := bettiHcCochainIso ℤ X ≪≫ singularCochainComplexIsoTopOpen ℤ X
    let r : OpenCochains ℤ X (op W) n := (singularCochainPresheaf ℤ X n).map
      (homOfLE (show W ≤ ⊤ from le_top)).op (e.hom.f n v)
    let ι := (Opens.toTopCat X).map (homOfLE (show W ≤ ⊤ from le_top)) ≫
      (Opens.inclusionTopIso X).hom
    TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
      (TopCat.toSSet.obj ((Opens.toTopCat X).obj W)) n (ModuleCat.ofHom r) σ =
    TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
      (TopCat.toSSet.obj X) n v ((TopCat.toSSet.map ι).app _ σ) := by
  intro e r ι
  let V := (Opens.toTopCat X).obj W
  let T := (Opens.toTopCat X).obj (⊤ : Opens X)
  let i : V ⟶ T := (Opens.toTopCat X).map (homOfLE le_top)
  let w : OpenCochains ℤ X (op ⊤) n := e.hom.f n v
  have h := TauCeti.cochainValuesEquiv_chainComplexMap ℤ (ModuleCat.of ℤ ℤ)
    (TopCat.toSSet.obj V) (TopCat.toSSet.map i) n (ModuleCat.ofHom w) σ
  refine h.trans ?_
  have hv := TwistInvariance.singularCochainComplexIsoTopOpen_simplex ℤ X n
    ((bettiHcCochainIso ℤ X).hom.f n v) ((TopCat.toSSet.map i).app _ σ)
  dsimp only at hv
  let t := (TopCat.toSSet.map ι).app _ σ
  let g := ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) t).hom 1
  rw [TauCeti.cochainValuesEquiv_apply, TauCeti.cochainValuesEquiv_apply]
  exact hv.trans (congrArg (fun l : Module.Dual ℤ ((SingularChainComplex ℤ X).X n) => l g)
    (bettiHcCochainIso_hom_f_apply ℤ X n v))


/-- Agreement on simplices in an open implies equality of restrictions there. -/
theorem cechDeRham_rawRestrict (X : TopCat.{0}) (n : ℕ) (W : Opens X)
    (v w : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X n ⟶ ModuleCat.of ℤ ℤ)
    (h : ∀ σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X), (∀ x, σ x ∈ W) →
      TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) n v
        ((X.toSSetObjEquiv _).symm σ) =
      TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) n w
        ((X.toSSetObjEquiv _).symm σ)) :
    let e := bettiHcCochainIso ℤ X ≪≫ singularCochainComplexIsoTopOpen ℤ X
    let r := (singularCochainPresheaf ℤ X n).map (homOfLE (show W ≤ ⊤ from le_top)).op
    r (e.hom.f n v) = r (e.hom.f n w) := by
  intro e r
  let V := (Opens.toTopCat X).obj W
  let ι : V ⟶ X := (Opens.toTopCat X).map (homOfLE (show W ≤ ⊤ from le_top)) ≫
    (Opens.inclusionTopIso X).hom
  let L := TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj V) n
  have he : ModuleCat.ofHom (R := ℤ) (X := (SingularChainComplex ℤ V).X n)
      (Y := ℤ) (r (e.hom.f n v)) = ModuleCat.ofHom (r (e.hom.f n w)) := by
    apply L.injective
    funext σ
    refine (cechDeRham_rawValue X n W v σ).trans
      (Eq.trans ?_ (cechDeRham_rawValue X n W w σ).symm)
    let τ := (TopCat.toSSet.map ι).app _ σ
    have ht : ∀ x, X.toSSetObjEquiv _ τ x ∈ W := by
      intro x
      dsimp only [τ]
      rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
      exact (V.toSSetObjEquiv _ σ x).property
    have hh := h _ ht
    rw [Equiv.symm_apply_apply] at hh
    exact hh
  exact congrArg ModuleCat.Hom.hom he

/-- A singular zero-cochain whose point values are the stalk values of a
constant-sheaf section represents its image under the augmentation. -/
theorem cechDeRham_rawConstant (X : TopCat.{0}) (W : Opens X)
    (v : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).X 0 ⟶ ModuleCat.of ℤ ℤ) :
    let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
    let S := singularCochainSheaf ℤ X 0
    let e := bettiHcCochainIso ℤ X ≪≫ singularCochainComplexIsoTopOpen ℤ X
    ∀ ξ : F.obj.obj (op W),
    (∀ σ : (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk 0)),
      let x := X.toSSetObjEquiv _ σ (Convexity.StdSimplex.single 0)
      ∀ hx : x ∈ W, TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
          (TopCat.toSSet.obj X) 0 v σ =
        (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) x).inv
          (TopCat.Presheaf.germ F.obj W x hx ξ)) →
    S.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op
      ((toSheafify (Opens.grothendieckTopology X) (singularCochainPresheaf ℤ X 0)).app (op ⊤)
        (e.hom.f 0 v)) = (constantsToSingularCochainZeroSheaf ℤ X).hom.app (op W) ξ := by
  intro F S e ξ h
  let J := Opens.grothendieckTopology X
  let P := TopCat.Presheaf.const X (AddCommGrpCat.of ℤ)
  let Q := singularCochainPresheaf ℤ X 0
  let f := constantsToSingularCochainZero ℤ X
  let g := (constantsToSingularCochainZeroSheaf ℤ X).hom
  let η := toSheafify J P
  let θ := toSheafify J Q
  let E := fun x : X => TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) x
  have eg (x : X) (m : ℤ) : (E x).hom m =
      TopCat.Presheaf.germ F.obj ⊤ x (by trivial) (η.app (op ⊤) m) :=
    (AddCommGrpCat.comp_apply (P.Γgerm x)
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map η) m).trans
      (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (by trivial) η m)
  apply TopCat.Presheaf.section_ext S W
  intro x hx
  let m : ℤ := (E x).inv (TopCat.Presheaf.germ F.obj W x hx ξ)
  have hx' : TopCat.Presheaf.germ F.obj W x hx ξ =
      TopCat.Presheaf.germ F.obj ⊤ x (by trivial) (η.app (op ⊤) m) :=
    (Iso.inv_hom_id_apply (E x) _).symm.trans (eg x m)
  obtain ⟨V, hxV, i, j, hij⟩ := TopCat.Presheaf.germ_eq F.obj x hx (by trivial) ξ _ hx'
  have hV (y : X) (hy : y ∈ V) :
      (E y).inv (TopCat.Presheaf.germ F.obj W y (i.le hy) ξ) = m := by
    rw [← TopCat.Presheaf.germ_res_apply F.obj i y hy, hij,
      TopCat.Presheaf.germ_res_apply, ← eg y m, Iso.hom_inv_id_apply]
  let T := (Opens.toTopCat X).obj V
  let ι : T ⟶ X := (Opens.toTopCat X).map j ≫ (Opens.inclusionTopIso X).hom
  have hraw : Q.map j.op (e.hom.f 0 v) = f.app (op V) m := by
    let L := TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj T) 0
    have he : ModuleCat.ofHom (R := ℤ) (X := (SingularChainComplex ℤ T).X 0)
        (Y := ℤ) (Q.map j.op (e.hom.f 0 v)) = ModuleCat.ofHom (f.app (op V) m) := by
      apply L.injective
      funext σ
      let τ := (TopCat.toSSet.map ι).app _ σ
      let y := X.toSSetObjEquiv _ τ (Convexity.StdSimplex.single 0)
      have hy : y ∈ V := by
        dsimp only [y, τ]
        rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
        exact (T.toSSetObjEquiv _ σ _).property
      refine (cechDeRham_rawValue X 0 V v σ).trans ((h τ (i.le hy)).trans ((hV y hy).trans ?_))
      have hι : (openZeroAugmentation ℤ X (op V)).hom
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1) = 1 :=
        ConcreteCategory.congr_hom
          (ιChainComplex_comp_simplicialZeroAugmentation ℤ (TopCat.toSSet.obj T) σ) (1 : ℤ)
      let c₀ : OpenCochains ℤ X (op V) 0 := f.app (op V) m
      refine Eq.trans ?_ (TauCeti.cochainValuesEquiv_apply ℤ (ModuleCat.of ℤ ℤ)
        (TopCat.toSSet.obj T) 0 (ModuleCat.ofHom c₀) σ).symm
      change m = m * (openZeroAugmentation ℤ X (op V)).hom
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1)
      rw [hι, mul_one]
    exact congrArg ModuleCat.Hom.hom he
  refine TopCat.Presheaf.germ_ext S.obj V hxV i i ?_
  have hη : F.obj.map j.op (η.app (op ⊤) m) = η.app (op V) m :=
    (ConcreteCategory.congr_hom (η.naturality j.op) m).symm
  have hf : θ.app (op V) (f.app (op V) m) = g.app (op V) (η.app (op V) m) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality J f) (op V)) m
  have hr : S.obj.map i.op (S.obj.map (homOfLE (show W ≤ ⊤ from le_top)).op
      (θ.app (op ⊤) (e.hom.f 0 v))) = θ.app (op V) (Q.map j.op (e.hom.f 0 v)) := by
    have hcomp := S.obj.map_comp (homOfLE (show W ≤ ⊤ from le_top)).op i.op
    refine (ConcreteCategory.congr_hom hcomp (θ.app (op ⊤) (e.hom.f 0 v))).symm.trans ?_
    exact (ConcreteCategory.congr_hom (θ.naturality j.op) (e.hom.f 0 v)).symm
  refine hr.trans ?_
  rw [hraw, hf, ← hη, ← hij]
  exact ConcreteCategory.congr_hom (g.naturality i.op) ξ

end HodgeAtoms

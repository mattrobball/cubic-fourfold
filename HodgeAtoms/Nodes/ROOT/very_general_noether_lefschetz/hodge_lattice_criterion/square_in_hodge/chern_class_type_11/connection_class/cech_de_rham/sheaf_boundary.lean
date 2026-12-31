module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison
import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainOpenSections
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import Other.AlgebraicTopology.Sheaf.MapOfLocalStalks
public import TauCeti.AlgebraicTopology.Singular.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic
import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.CochainResolution
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenInjectiveResolution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.boundary_sections
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.chern_class_type_11.connection_class.cech_de_rham.raw_value
import TauCeti.CategoryTheory.Abelian.Injective.Resolution.Basic

public section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms


open AlgebraicTopology.Singular HomologicalComplex

/-- A lift to a resolution acts on cochains by taking germs and then applying
the lift, and on the ordinary class by the global-raw comparison. -/
private theorem cechDeRham_lift (X : TopCat.{0})
    {F : TopCat.Sheaf AddCommGrpCat X} (R : InjectiveResolution F)
    (t : singularCochainSheafComplex ℤ X ⟶ R.cocomplex)
    (c : (SingularCochainComplex ℤ X).cycles 2) :
    let K := TopCat.toSSet.obj X
    let M := ModuleCat.of ℤ ℤ
    let L := (K.chainComplex M).linearYonedaObj ℤ M
    let E := bettiHcCochainIso ℤ X
    let e := E ≪≫ singularCochainComplexIsoTopOpen ℤ X
    let G := ((sheafSections (Opens.grothendieckTopology X)
    AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)
    let D := (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℕ)
    let θ := topOpenToGlobalSingularCochainSheafComplex ℤ X
    ∃ l : D.obj L ⟶ G.obj R.cocomplex,
      (∀ (n : ℕ) (v : L.X n),
        l.f n v = (t.f n).hom.app (op ⊤)
          ((toSheafify (Opens.grothendieckTopology X) (singularCochainPresheaf ℤ X n)).app
            (op ⊤) (e.hom.f n v))) ∧
      ∃ y : (G.obj R.cocomplex).cycles 2,
        homologyMap (G.map t) 2 (homologyMap θ 2
          (ordinarySingularCohomologyEquivGlobalRaw ℤ X 2
            ((SingularCochainComplex ℤ X).homologyπ 2 c))) =
          (G.obj R.cocomplex).homologyπ 2 y ∧
        (G.obj R.cocomplex).iCycles 2 y =
          l.f 2 (E.inv.f 2 ((SingularCochainComplex ℤ X).iCycles 2 c)) := by
  intro K M L E e G D θ
  let g := globalRawSingularCochainComplexIso ℤ X
  let l : D.obj L ⟶ G.obj R.cocomplex := D.map e.hom ≫ g.inv ≫ θ ≫ G.map t
  have hl (n : ℕ) (v : L.X n) :
      l.f n v = (t.f n).hom.app (op ⊤)
        ((toSheafify (Opens.grothendieckTopology X) (singularCochainPresheaf ℤ X n)).app
          (op ⊤) (e.hom.f n v)) := by
    have h : g.inv.f n (e.hom.f n v) = e.hom.f n v := by
      refine (globalRawSingularCochainComplexIso_hom_f_apply ℤ X n _).symm.trans ?_
      have hi : g.inv.f n ≫ g.hom.f n = 𝟙 _ := by
        rw [← HomologicalComplex.comp_f, g.inv_hom_id, id_f]
      exact (ConcreteCategory.congr_hom hi (e.hom.f n v)).trans
        (ConcreteCategory.id_apply _)
    change (t.f n).hom.app (op ⊤) ((topOpenToGlobalSingularCochainSheafComplex ℤ X).f n
      (g.inv.f n (e.hom.f n v))) = _
    refine (congrArg (fun x => (t.f n).hom.app (op ⊤) (θ.f n x)) h).trans ?_
    exact congrArg (fun f => (t.f n).hom.app (op ⊤) (f (e.hom.f n v)))
      (topOpenToGlobalSingularCochainSheafComplex_f ℤ (X := X) n)
  let c' : L.X 2 := E.inv.f 2 ((SingularCochainComplex ℤ X).iCycles 2 c)
  obtain ⟨x, hx, hxc⟩ := cechDeRham_rawClass X 2 c
  let y := cyclesMap (G.map t) 2 (cyclesMap θ 2 x)
  have hy : homologyMap (G.map t) 2 (homologyMap θ 2
      (ordinarySingularCohomologyEquivGlobalRaw ℤ X 2
        ((SingularCochainComplex ℤ X).homologyπ 2 c))) =
      (G.obj R.cocomplex).homologyπ 2 y := by
    rw [hx]
    exact (congrArg (fun z => homologyMap (G.map t) 2 z)
      (ConcreteCategory.congr_hom (homologyπ_naturality θ 2) x)).trans
        (ConcreteCategory.congr_hom (homologyπ_naturality (G.map t) 2) (cyclesMap θ 2 x))
  have hyc : (G.obj R.cocomplex).iCycles 2 y = l.f 2 c' := by
    have he : E.hom.f 2 c' = (SingularCochainComplex ℤ X).iCycles 2 c := by
      dsimp only [c']
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, E.inv_hom_id, id_f]
      exact ConcreteCategory.id_apply _
    refine (ConcreteCategory.congr_hom (cyclesMap_i (G.map t) 2) (cyclesMap θ 2 x)).trans ?_
    refine (congrArg (fun v => (G.map t).f 2 v)
      (ConcreteCategory.congr_hom (cyclesMap_i θ 2) x)).trans ?_
    have hv : (globalRawSingularCochainComplex ℤ X).iCycles 2 x = e.hom.f 2 c' :=
      hxc.trans (congrArg (fun v => (singularCochainComplexIsoTopOpen ℤ X).hom.f 2 v) he.symm)
    refine (congrArg (fun v => (G.map t).f 2 (θ.f 2 v)) hv).trans ?_
    refine Eq.trans ?_ (hl 2 c').symm
    exact congrArg (fun f => (t.f 2).hom.app (op ⊤) (f (e.hom.f 2 c')))
      (topOpenToGlobalSingularCochainSheafComplex_f ℤ (X := X) 2)
  exact ⟨l, hl, y, hy, hyc⟩

/-- The descent equations give the boundary in any lift to an injective resolution. -/
theorem cechDeRham_sheafBoundary {Y : Type} [TopologicalSpace Y]
    {κ : Type} (U : κ → Opens Y)
    (z : ((cechComplexFunctor U).obj
      (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).cycles 2)
    (c : (AlgebraicTopology.Singular.SingularCochainComplex ℤ
      (TopCat.of Y)).cycles 2)
    (B : κ → κ → Y → ℤ)
    (A : κ → C(Convexity.StdSimplex ℝ (Fin 2), Y) → ℤ)
    (hB : ∀ s : Fin 3 → κ, ∀ (x : Y), ∀ hx : x ∈ ∏ᶜ (U ∘ s),
        B (s 1) (s 2) x - B (s 0) (s 2) x + B (s 0) (s 1) x =
          -((TopCat.Sheaf.constantSheafStalkIso (X := TopCat.of Y) (AddCommGrpCat.of ℤ) x).inv
            (TopCat.Presheaf.germ
              (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj
              (∏ᶜ (U ∘ s)) x hx
              (Limits.Pi.π
                (fun a : Fin 3 → κ ↦
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj.obj
                    (op (∏ᶜ (U ∘ a)))) s
                (((cechComplexFunctor U).obj
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).iCycles 2 z)))))
    (hA : ∀ j k (σ : C(Convexity.StdSimplex ℝ (Fin 2), Y)),
        (∃ i, Set.range σ ⊆ (U i : Set Y)) →
        (∀ v, σ v ∈ U j) → (∀ v, σ v ∈ U k) →
        A k σ - A j σ =
          B j k (σ (Convexity.StdSimplex.single (1 : Fin 2))) -
            B j k (σ (Convexity.StdSimplex.single (0 : Fin 2))))
    (hc : ∀ j (σ : C(Convexity.StdSimplex ℝ (Fin 3), Y)), (∀ v, σ v ∈ U j) →
        TauCeti.cochainValuesEquiv ℤ (ModuleCat.of ℤ ℤ)
            (TopCat.toSSet.obj (TopCat.of Y)) 2
          (((bettiHcCochainIso ℤ (TopCat.of Y)).inv.f 2)
            (((AlgebraicTopology.Singular.SingularCochainComplex ℤ
              (TopCat.of Y)).iCycles 2 c)))
          (((TopCat.of Y).toSSetObjEquiv _).symm σ) =
          A j (σ.simplexFace 0) - A j (σ.simplexFace 1) +
            A j (σ.simplexFace 2)) :
    ∀ (R : CategoryTheory.InjectiveResolution
        (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)))
      (t : AlgebraicTopology.Singular.singularCochainSheafComplex ℤ (TopCat.of Y) ⟶
        R.cocomplex),
      AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ
          (TopCat.of Y) ≫ t = R.ι →
      HomologicalComplex.homologyMap
          (restrictionAugmentation (TopCat.of Y) κ U R.cocomplex) 2
          (HomologicalComplex.homologyMap
            ((((CategoryTheory.evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat.{0}).obj
                (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)).map
              (((CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).mapHomologicalComplex (ComplexShape.up ℕ)).map t)) 2
            (HomologicalComplex.homologyMap
              (AlgebraicTopology.Singular.topOpenToGlobalSingularCochainSheafComplex ℤ
                (TopCat.of Y)) 2
              (AlgebraicTopology.Singular.ordinarySingularCohomologyEquivGlobalRaw ℤ
                (TopCat.of Y) 2
                ((AlgebraicTopology.Singular.SingularCochainComplex ℤ
                  (TopCat.of Y)).homologyπ 2 c))))
        = (cechToSheafCohomologyComparison_total_homology_iso (TopCat.of Y) κ U R 2).hom
            (HomologicalComplex.homologyMap
              (cechResolutionAugmentation κ U
                (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)) R) (2 : ℤ)
              ((((cechComplexFunctor U).obj
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).extendHomologyIso
                  ComplexShape.embeddingUpNat (j := 2) (j' := (2 : ℤ)) rfl).inv
                (((cechComplexFunctor U).obj
                  (TopCat.Sheaf.const (TopCat.of Y) (AddCommGrpCat.of ℤ)).obj).homologyπ
                    2 z))) := by
  intro R t ht
  let X := TopCat.of Y
  let F := TopCat.Sheaf.const X (AddCommGrpCat.of ℤ)
  let K := TopCat.toSSet.obj X
  let M := ModuleCat.of ℤ ℤ
  let L := (K.chainComplex M).linearYonedaObj ℤ M
  let E := bettiHcCochainIso ℤ X
  let e := E ≪≫ singularCochainComplexIsoTopOpen ℤ X
  let G := ((sheafSections (Opens.grothendieckTopology X)
    AddCommGrpCat.{0}).obj (op ⊤)).mapHomologicalComplex (ComplexShape.up ℕ)
  obtain ⟨l, hl, y, hy, hyc⟩ := cechDeRham_lift X R t c
  let ρ := fun (n : ℕ) (W : Opens X) =>
    (R.cocomplex.X n).obj.map (homOfLE (show W ≤ ⊤ from le_top)).op
  have hr (n : ℕ) (W : Opens X) (v w : L.X n)
      (h : ∀ σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X), (∀ x, σ x ∈ W) →
        TauCeti.cochainValuesEquiv ℤ M K n v ((X.toSSetObjEquiv _).symm σ) =
        TauCeti.cochainValuesEquiv ℤ M K n w ((X.toSSetObjEquiv _).symm σ)) :
      ρ n W (l.f n v) = ρ n W (l.f n w) := by
    let j := (homOfLE (show W ≤ ⊤ from le_top)).op
    let φ := toSheafify (Opens.grothendieckTopology X) (singularCochainPresheaf ℤ X n) ≫
      (t.f n).hom
    rw [hl, hl]
    refine (ConcreteCategory.congr_hom (φ.naturality j) (e.hom.f n v)).symm.trans ?_
    exact (congrArg (fun x => φ.app (op W) x) (cechDeRham_rawRestrict X n W v w h)).trans
      (ConcreteCategory.congr_hom (φ.naturality j) (e.hom.f n w))
  have hd (n : ℕ) (v : L.X n) :
      (R.cocomplex.d n (n+1)).hom.app (op ⊤) (l.f n v) =
        l.f (n+1) (L.d n (n+1) v) :=
    ConcreteCategory.congr_hom (l.comm n (n+1)) v
  let A' := fun j => (TauCeti.cochainValuesEquiv ℤ M K 1).symm
    (fun τ => A j (X.toSSetObjEquiv _ τ))
  let B' := fun j k => (TauCeti.cochainValuesEquiv ℤ M K 0).symm
    (fun τ => B j k (X.toSSetObjEquiv _ τ (Convexity.StdSimplex.single 0)))
  refine (congrArg (fun v => homologyMap (restrictionAugmentation X κ U R.cocomplex) 2 v)
    hy).trans ?_
  refine cechDeRham_boundarySections X U R z y (fun j => l.f 1 (A' j))
    (fun j k => l.f 0 (B' j k)) ?_ ?_ ?_
  · intro s W
    let ξ := Pi.π (fun a : Fin 3 → κ => F.obj.obj (op (∏ᶜ (U ∘ a)))) s
      (((cechComplexFunctor U).obj F.obj).iCycles 2 z)
    let v : L.X 0 := B' (s 1) (s 2) - B' (s 0) (s 2) + B' (s 0) (s 1)
    have hconst := cechDeRham_rawConstant X W v (-ξ) (by
      intro σ x hx
      dsimp only [v, B', M, K]
      rw [map_add, map_sub, Pi.add_apply, Pi.sub_apply,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
        map_neg]
      let η := (TopCat.Sheaf.constantSheafStalkIso (X := X) (AddCommGrpCat.of ℤ) x).inv
      exact (hB s x hx).trans (map_neg η.hom (TopCat.Presheaf.germ F.obj W x hx ξ)).symm)
    have hι : constantsToSingularCochainZeroSheaf ℤ X ≫ t.f 0 = R.ι₀ := by
      have hh := congrArg (fun f => f.f 0) ht
      rw [HomologicalComplex.comp_f, InjectiveResolution.ι_f_zero] at hh
      have h0 : (constantsToSingularCochainSheafComplex ℤ X).f 0 =
          constantsToSingularCochainZeroSheaf ℤ X := by
        rw [constantsToSingularCochainSheafComplex.eq_def]
        exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
          (C := singularCochainSheafComplex ℤ X) (X := F)
          (constantsToSingularCochainZeroSheaf ℤ X) (by
            rw [singularCochainSheafComplex_d]
            exact constantsToSingularCochainZeroSheaf_comp_coboundary ℤ X)
      rw [h0] at hh
      exact hh
    have hι' : (t.f 0).hom.app (op W)
        ((constantsToSingularCochainZeroSheaf ℤ X).hom.app (op W) (-ξ)) =
        R.ι₀.hom.app (op W) (-ξ) :=
      congrArg (fun f => f.hom.app (op W) (-ξ)) hι
    change ρ 0 W (l.f 0 _ - l.f 0 _ + l.f 0 _) = -R.ι₀.hom.app (op W) ξ
    rw [← map_sub, ← map_add, hl]
    let j := (homOfLE (show W ≤ ⊤ from le_top)).op
    refine (ConcreteCategory.congr_hom ((t.f 0).hom.naturality j)
      ((toSheafify (Opens.grothendieckTopology X) (singularCochainPresheaf ℤ X 0)).app
        (op ⊤) (e.hom.f 0 v))).symm.trans ?_
    exact (congrArg (fun u => (t.f 0).hom.app (op W) u) hconst).trans
      (hι'.trans (map_neg _ _))
  · intro s W
    change ρ 1 W (l.f 1 _ - l.f 1 _) = ρ 1 W ((R.cocomplex.d 0 1).hom.app (op ⊤)
      (l.f 0 (B' (s 0) (s 1))))
    rw [← map_sub, hd 0]
    apply hr
    intro σ hσ
    have h0 : ∀ x, σ x ∈ U (s 0) := fun x => (Pi.π (U ∘ s) 0).le (hσ x)
    have h1 : ∀ x, σ x ∈ U (s 1) := fun x => (Pi.π (U ∘ s) 1).le (hσ x)
    have hh := hA (s 0) (s 1) σ ⟨s 0, by rintro _ ⟨x, rfl⟩; exact h0 x⟩ h0 h1
    refine Eq.trans ?_ (Eq.trans hh ?_)
    · simp only [A', map_sub, Pi.sub_apply, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    · refine Eq.trans ?_ (TauCeti.cochainValuesEquiv_linearYonedaObj_d_zero_one
        ℤ M K (B' (s 0) (s 1)) ((X.toSSetObjEquiv _).symm σ)).symm
      simp only [K, TopCat.toSSetObjEquiv_symm_δ, B', LinearEquiv.apply_symm_apply,
        Equiv.apply_symm_apply, ContinuousMap.simplexFace_apply, Convexity.StdSimplex.map_single]
      <;> rfl
  · intro s W
    change ρ 2 W ((G.obj R.cocomplex).iCycles 2 y) = ρ 2 W
      ((R.cocomplex.d 1 2).hom.app (op ⊤) (l.f 1 (A' (s 0))))
    rw [hyc, hd 1]
    apply hr
    intro σ hσ
    refine (hc (s 0) σ (fun x => (Pi.π (U ∘ s) 0).le (hσ x))).trans ?_
    refine Eq.trans ?_ (TauCeti.cochainValuesEquiv_linearYonedaObj_d_one_two
      ℤ M K (A' (s 0)) ((X.toSSetObjEquiv _).symm σ)).symm
    simp only [K, TopCat.toSSetObjEquiv_symm_δ, A', LinearEquiv.apply_symm_apply,
      Equiv.apply_symm_apply]

end HodgeAtoms

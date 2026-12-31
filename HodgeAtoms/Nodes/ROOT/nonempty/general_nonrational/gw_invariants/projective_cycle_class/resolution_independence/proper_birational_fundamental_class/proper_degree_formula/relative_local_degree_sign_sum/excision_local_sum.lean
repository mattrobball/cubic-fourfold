module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.excision_local_sum.disjoint_open_additivity
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.isIso_map_iff
public import TauCeti.AlgebraicTopology.Singular.Excision
public import Other.AlgebraicTopology.Singular.BorelMoore
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular

local instance : HasCoproducts.{0} AddCommGrpCat.{0} :=
  ⟨fun _ => AddCommGrpCat.hasColimitsOfShape⟩

local instance : HasCoproducts.{0} (ModuleCat.{0} ℤ) :=
  ⟨fun _ => ModuleCat.hasColimitsOfShape ℤ _⟩

/-- Transport of an integral relative-homology isomorphism from `AddCommGrpCat` to
`ModuleCat ℤ`. The two uses of this node are stated in those two categories. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.excision_local_sum.relative_homology_iso_of_integral_iso"]
theorem relative_homology_iso_of_integral_iso (n : ℕ) {X Y : TopPair} (f : X ⟶ Y)
    (h : IsIso ((integralRelativeHomologyFunctor n).map f)) :
    IsIso ((relativeHomologyFunctor ℤ n).map f) := by
  let G := forget₂ (ModuleCat ℤ) AddCommGrpCat
  let c := ComplexShape.down ℕ
  let Gc := G.mapHomologicalComplex c
  let S := (singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)
  let I := (singularChainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
  let e : S ⋙ Gc ≅ I :=
    Functor.isoWhiskerLeft TopCat.toSSet
      (SSet.chainComplexFunctorObjCompMapIso G (ModuleCat.of ℤ ℤ))
  let P : TopPair ⥤ Arrow TopCat :=
    MorphismProperty.Arrow.forget TopCat.isEmbedding ⊤ ⊤
  have hp : chainPairFunctor ℤ ⋙ Gc.mapArrow ≅ integralChainPairFunctor := by
    change (P ⋙ S.mapArrow ⋙ Gc.mapArrow) ≅ (P ⋙ I.mapArrow)
    exact Functor.isoWhiskerLeft P ((Functor.mapArrowFunctor _ _).mapIso e)
  let κ : Gc.mapArrow ⋙ Limits.coker (C := ChainComplex AddCommGrpCat ℕ) ≅
      Limits.coker (C := ChainComplex (ModuleCat ℤ) ℕ) ⋙ Gc := by
    refine NatIso.ofComponents (fun a => (PreservesCokernel.iso Gc a.hom).symm) ?_
    intro a b u
    dsimp
    rw [PreservesCokernel.iso_inv, PreservesCokernel.iso_inv]
    exact cokernel_map_comp_cokernelComparison (G := Gc) (f := b.hom) (g := a.hom)
      u.right u.left u.w
  have eChain : relativeChainFunctor ℤ ⋙ Gc ≅ integralRelativeChainFunctor := by
    change (chainPairFunctor ℤ ⋙ Limits.coker (C := ChainComplex (ModuleCat ℤ) ℕ)) ⋙ Gc ≅
      integralChainPairFunctor ⋙ Limits.coker (C := ChainComplex AddCommGrpCat ℕ)
    exact Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (chainPairFunctor ℤ) κ.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight hp (Limits.coker (C := ChainComplex AddCommGrpCat ℕ))
  let sA := HomologicalComplex.shortComplexFunctor AddCommGrpCat c n
  let sM := HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) c n
  let hA := ShortComplex.homologyFunctor AddCommGrpCat
  let hM := ShortComplex.homologyFunctor (ModuleCat ℤ)
  let homIsoA := HomologicalComplex.homologyFunctorIso AddCommGrpCat c n
  let homIsoM := HomologicalComplex.homologyFunctorIso (ModuleCat ℤ) c n
  have eSC : Gc ⋙ sA ≅ sM ⋙ G.mapShortComplex := by rfl
  let eHom : Gc ⋙ HomologicalComplex.homologyFunctor AddCommGrpCat c n ≅
      HomologicalComplex.homologyFunctor (ModuleCat ℤ) c n ⋙ G :=
    Functor.isoWhiskerLeft Gc homIsoA ≪≫
      (Functor.associator Gc sA hA).symm ≪≫
      Functor.isoWhiskerRight eSC hA ≪≫
      Functor.associator sM G.mapShortComplex hA ≪≫
      Functor.isoWhiskerLeft sM (ShortComplex.homologyFunctorIso G) ≪≫
      (Functor.associator sM hM G).symm ≪≫
      Functor.isoWhiskerRight homIsoM.symm G
  let α : relativeHomologyFunctor ℤ n ⋙ G ≅ integralRelativeHomologyFunctor n := by
    change (relativeChainFunctor ℤ ⋙ HomologicalComplex.homologyFunctor (ModuleCat ℤ) c n) ⋙ G ≅
      integralRelativeChainFunctor ⋙ HomologicalComplex.homologyFunctor AddCommGrpCat c n
    exact Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (relativeChainFunctor ℤ) eHom.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eChain
        (HomologicalComplex.homologyFunctor AddCommGrpCat c n)
  let tIso : (integralRelativeHomologyFunctor n).obj X ≅
      (integralRelativeHomologyFunctor n).obj Y :=
    { hom := (integralRelativeHomologyFunctor n).map f
      inv := Classical.choose h.out
      hom_inv_id := Classical.choose_spec h.out |>.1
      inv_hom_id := Classical.choose_spec h.out |>.2 }
  have hg : G.map ((relativeHomologyFunctor ℤ n).map f) =
      (α.app X).hom ≫ (integralRelativeHomologyFunctor n).map f ≫ (α.app Y).inv := by
    have hn := α.hom.naturality f
    have hn' : G.map ((relativeHomologyFunctor ℤ n).map f) ≫ α.hom.app Y =
        α.hom.app X ≫ (integralRelativeHomologyFunctor n).map f := by
      simpa only [Functor.comp_map] using hn
    calc
      _ = (G.map ((relativeHomologyFunctor ℤ n).map f) ≫ (α.app Y).hom) ≫
          (α.app Y).inv := by simp
      _ = ((α.hom.app X ≫ (integralRelativeHomologyFunctor n).map f) ≫
          (α.app Y).inv) := by
        exact congrArg (fun k => k ≫ (α.app Y).inv) hn'
      _ = _ := by simp [Category.assoc]
  have hG : IsIso (G.map ((relativeHomologyFunctor ℤ n).map f)) := by
    rw [hg]
    infer_instance
  have hb : Function.Bijective ((relativeHomologyFunctor ℤ n).map f).hom := by
    change Function.Bijective (G.map ((relativeHomologyFunctor ℤ n).map f)).hom
    exact (ConcreteCategory.isIso_iff_bijective
      (G.map ((relativeHomologyFunctor ℤ n).map f))).1 hG
  exact (ConcreteCategory.isIso_iff_bijective
    ((relativeHomologyFunctor ℤ n).map f)).2 hb

/-- Relative homology of the pair `(W, W)` vanishes: the relative chain complex is the
cokernel of an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.excision_local_sum.relative_homology_equal_pair_isZero"]
theorem relative_homology_equal_pair_isZero (n : ℕ) (W : Type) [TopologicalSpace W] :
    IsZero ((relativeHomologyFunctor ℤ n).obj
      (TopPair.ofSubset (X := TopCat.of W) (Set.univ : Set (TopCat.of W)))) := by
  let P := TopPair.ofSubset (X := TopCat.of W) (Set.univ : Set (TopCat.of W))
  let i := P.map
  have : IsIso i := by
    refine ⟨⟨TopCat.ofHom ⟨fun w => ⟨w, trivial⟩, by fun_prop⟩, ?_, ?_⟩⟩
    · ext x; rfl
    · ext w; rfl
  have : Epi ((chainPairFunctor ℤ).obj P).hom := by
    have : IsIso ((chainPairFunctor ℤ).obj P).hom := by
      change IsIso (((singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)).map i)
      infer_instance
    infer_instance
  have hz : IsZero ((relativeChainFunctor ℤ).obj P) :=
    isZero_cokernel_of_epi ((chainPairFunctor ℤ).obj P).hom
  exact (HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).map_isZero hz

/-- The sum of the inclusions `(U_x, U_x \ {x}) → (M, M \ F)` is an isomorphism onto
`H_n(M, M \ F; ℤ)`, by disjoint-open additivity on the union and excision of `M \ ⋃ U_x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.excision_local_sum.sum_of_local_inclusions_iso"]
theorem sum_of_local_inclusions_iso (n : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
    (F : Set M) [Finite F] (U : F → Set M) (hU : ∀ x, IsOpen (U x))
    (hdisj : Pairwise fun x y => Disjoint (U x) (U y))
    (hpt : ∀ x, U x ∩ F = {x.1}) :
    IsIso (biproduct.desc fun x : F =>
      (relativeHomologyFunctor ℤ n).map
        (TopPair.ofSubsetHom (X := TopCat.of (U x)) (Y := TopCat.of M)
          (A := ({u : U x | u.1 ≠ x.1} : Set (TopCat.of (U x))))
          (B := (Fᶜ : Set (TopCat.of M)))
          (topologicalSubsetInclusion (TopCat.of M) (U x))
          (fun u hu hFu => hu (by
            have : u.1 ∈ U x ∩ F := ⟨u.2, hFu⟩
            simpa [hpt x] using this)))) := by
  classical
  let W : Set M := ⋃ x, U x
  let X := TopCat.of W
  let A : Set X := {w | w.1 ∉ F}
  let V : F → Set X := fun x => Subtype.val ⁻¹' U x
  have hxU (x : F) : x.1 ∈ U x := by
    have hx : x.1 ∈ U x ∩ F := by simp [hpt x]
    exact hx.1
  have hFW : F ⊆ W := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have hVW (x : F) : U x ⊆ W := Set.subset_iUnion U x
  have hnot (x : F) (u : U x) : u.1 ∉ F ↔ u.1 ≠ x.1 := by
    constructor
    · intro hu he
      exact hu (he ▸ x.2)
    · intro hu hf
      apply hu
      have hh : u.1 ∈ U x ∩ F := ⟨u.2, hf⟩
      simpa only [hpt x, Set.mem_singleton_iff] using hh
  have hVopen (x : F) : IsOpen (V x) := (hU x).preimage continuous_subtype_val
  have hVdisj : Pairwise fun x y => Disjoint (V x) (V y) := by
    intro x y hxy
    exact (hdisj hxy).preimage Subtype.val
  have hVcover : ⋃ x, V x = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    obtain ⟨x, hx⟩ := Set.mem_iUnion.1 w.2
    exact Set.mem_iUnion.2 ⟨x, hx⟩
  let L (x : F) := TopPair.ofSubset (X := TopCat.of (U x))
    ({u : U x | u.1 ≠ x.1} : Set (TopCat.of (U x)))
  let P (x : F) := TopPair.ofSubset (X := TopCat.of (V x)) (Subtype.val ⁻¹' A)
  let k (x : F) : P x ⟶ TopPair.ofSubset A :=
    TopPair.ofHom (topologicalSubsetInclusion X (V x))
      (TopCat.ofHom ⟨A.restrictPreimage Subtype.val,
        continuous_subtype_val.restrictPreimage⟩) rfl
  let inc : TopPair.ofSubset A ⟶ TopPair.ofSubset (X := TopCat.of M) Fᶜ :=
    TopPair.ofSubsetHom (topologicalSubsetInclusion (TopCat.of M) W) (fun _ hu => hu)
  let e (x : F) : V x ≃ₜ U x :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
      intro u hu
      exact ⟨⟨u, hVW x hu⟩, rfl⟩)
  let pIso (x : F) : P x ≅ L x :=
    TopPair.isoOfSubset (e x) (fun v => by
      change v.1.1 ≠ x.1 ↔ v.1.1 ∉ F
      exact (hnot x ⟨v.1.1, v.2⟩).symm)
  let j (x : F) : L x ⟶ TopPair.ofSubset (X := TopCat.of M) Fᶜ :=
    TopPair.ofSubsetHom (topologicalSubsetInclusion (TopCat.of M) (U x))
      (fun u hu hFu => hu (by
        have : u.1 ∈ U x ∩ F := ⟨u.2, hFu⟩
        simpa [hpt x] using this))
  have hcomp (x : F) : (pIso x).hom ≫ j x = k x ≫ inc := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext v; rfl
    · ext v; rfl
  have hj (x : F) : j x = (pIso x).inv ≫ k x ≫ inc := by
    rw [← hcomp x, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  let Z : Set (TopCat.of M) := Wᶜ
  have hZA : Z ⊆ (Fᶜ : Set (TopCat.of M)) := by
    intro z hz hf
    exact hz (hFW hf)
  have hcl : closure Z ⊆ interior (Fᶜ : Set (TopCat.of M)) := by
    have hWopen : IsOpen W := isOpen_iUnion hU
    have hZclosed : IsClosed Z := hWopen.isClosed_compl
    have hFclosed : IsClosed F := (Set.toFinite F).isClosed
    simpa only [hZclosed.closure_eq, hFclosed.isOpen_compl.interior_eq]
      using hZA
  let eExc :
      TopPair.ofSubset (X := TopCat.of ↥Zᶜ) {p | p.1 ∈ Fᶜ} ⟶
        TopPair.ofSubset (X := TopCat.of M) Fᶜ :=
    TopPair.ofHom
      (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
      (TopCat.ofHom ⟨fun p => ⟨p.1.1, p.2⟩, by fun_prop⟩)
      (by ext p; rfl)
  have hExc : IsIso ((relativeHomologyFunctor ℤ n).map eExc) := by
    -- Tau Ceti's excision, through the HC <-> TC comparison.
    have hE : eExc = TopPair.excisionMap Zᶜ Fᶜ := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext p; exact Subtype.ext (TopPair.excisionMap_snd_apply _ _ p).symm
      · ext p; exact (TopPair.excisionMap_fst_apply _ _ p).symm
    rw [hE]
    exact (HodgeAtoms.relativeHomologyTauCetiIso_isIso_map_iff ℤ _ n).2
      (TopPair.isIso_singularHomologyMap_excisionMap_compl (ModuleCat.of ℤ ℤ) _ Z hcl n)
  let wIso :
      TopPair.ofSubset (X := TopCat.of ↥Zᶜ) {p | p.1 ∈ Fᶜ} ≅ TopPair.ofSubset A :=
    TopPair.isoOfSubset (Homeomorph.setCongr (compl_compl W)) (fun p => by rfl)
  have hinc : inc = wIso.inv ≫ eExc := by
    apply MorphismProperty.Arrow.Hom.ext
    · ext p; rfl
    · ext p; rfl
  have hInc : IsIso ((relativeHomologyFunctor ℤ n).map inc) := by
    rw [hinc, Functor.map_comp]
    let := hExc
    infer_instance
  let H := relativeHomologyFunctor ℤ n
  let C : F → ModuleCat ℤ := fun x => H.obj (P x)
  let B : F → ModuleCat ℤ := fun x => H.obj (L x)
  let d : (∐ C) ⟶ H.obj (TopPair.ofSubset A) := Sigma.desc fun x => H.map (k x)
  have hd : IsIso d := disjoint_open_additivity n A V hVopen hVdisj hVcover
  let bIso : (⨁ B) ≅ (⨁ C) := biproduct.mapIso fun x => H.mapIso (pIso x).symm
  have hdesc :
      biproduct.desc (fun x => H.map (j x)) =
        bIso.hom ≫ (biproduct.isoCoproduct C).hom ≫ d ≫ H.map inc := by
    apply biproduct.hom_ext'
    intro x
    simp only [biproduct.ι_desc, bIso, biproduct.mapIso_hom,
      biproduct.ι_map_assoc, biproduct.isoCoproduct_hom, biproduct.ι_desc_assoc,
      d, Sigma.ι_comp_desc_assoc, Functor.mapIso_hom, Iso.symm_hom]
    rw [← H.map_comp, ← H.map_comp, ← hj x]
  change IsIso (biproduct.desc fun x => H.map (j x))
  rw [hdesc]
  let := hd
  let := hInc
  infer_instance


module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.cap_mayer_vietoris
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.MayerVietoris
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Basic
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Euclidean.Duality
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup

public section

open CategoryTheory MonoidalCategory TopologicalSpace Topology
open scoped TensorProduct

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- Capping along the integral comultiplication with the action through the unit isomorphism is
capping along the right unitor with the right-unitor action. -/
theorem singularCap_integralCoeffComul_eq (P : TopPair.{0}) (L : ModuleCat.{0} ℤ)
    (p q n : ℕ) (h : p + q = n) :
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let e : I ≅ 𝟙_ (ModuleCat.{0} ℤ) := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    P.singularCap ℤ (TauCeti.integralCoeffComul : I ⟶ I ⊗ I) ((L ◁ e.hom) ≫ (ρ_ L).hom) p q n h =
      P.singularCap ℤ (ρ_ I).inv (ρ_ L).hom p q n h := by
  intro I e
  let g := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map e.hom).app (TopCat.toSSet.obj P.fst)
  have hcoeff : (TauCeti.integralCoeffComul : I ⟶ I ⊗ I) ≫ (𝟙 I ⊗ₘ e.hom) = (ρ_ I).inv := by
    apply ModuleCat.hom_ext
    ext x
    change ((𝟙 I ⊗ₘ e.hom) (TauCeti.integralCoeffComul.hom x)) = (ρ_ I).inv x
    rw [TauCeti.integralCoeffComul_apply, map_smul, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.rightUnitor_inv_apply]
    change x.down • ((⟨1⟩ : ULift ℤ) ⊗ₜ[ℤ] (1 : ℤ)) = (x : ULift ℤ) ⊗ₜ[ℤ] (1 : ℤ)
    rw [TensorProduct.smul_tmul']
    apply congrArg (fun z : ULift ℤ => z ⊗ₜ[ℤ] (1 : ℤ))
    apply ULift.ext
    change x.down * 1 = x.down
    exact mul_one _
  have hD : 𝟙 _ ≫ P.alexanderWhitneyDiagonal (ρ_ I).inv =
      P.alexanderWhitneyDiagonal (TauCeti.integralCoeffComul : I ⟶ I ⊗ I) ≫
        HomologicalComplex.tensorHom (𝟙 _) g := by
    rw [Category.id_comp]
    change _ = _ ≫ (𝟙 _ ⊗ₘ g)
    have h1 := TopCat.alexanderWhitneyDiagonal_comp_tensorHom P.fst
      (TauCeti.integralCoeffComul : I ⟶ I ⊗ I) (𝟙 I) e.hom
    rw [hcoeff, CategoryTheory.Functor.map_id, NatTrans.id_app] at h1
    rw [← cancel_epi (P.singularChainComplexπ I)]
    refine (TopPair.singularChainComplexπ_alexanderWhitneyDiagonal P _).trans ?_
    refine Eq.trans ?_
      (TopPair.singularChainComplexπ_alexanderWhitneyDiagonal_assoc P _ _).symm
    have hex : (𝟙 ((TopCat.toSSet.obj P.fst).chainComplex I) ⊗ₘ g) ≫
        (P.singularChainComplexπ I ▷ (TopCat.toSSet.obj P.fst).chainComplex (𝟙_ _)) =
        (P.singularChainComplexπ I ▷ (TopCat.toSSet.obj P.fst).chainComplex I) ≫
          (𝟙 (P.singularChainComplex I) ⊗ₘ g) := by
      rw [id_tensorHom, id_tensorHom]
      exact whisker_exchange _ _
    exact (congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hex).trans (Category.assoc _ _ _).symm))
  have ha : (TopCat.toSSet.obj P.fst).chainComplexPairing ((L ◁ e.hom) ≫ (ρ_ L).hom) ≫ 𝟙 _ =
      ((tensorLeft L).mapHomologicalComplex _).map g ≫
        (TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ L).hom := by
    rw [Category.comp_id]
    exact (SSet.whiskerLeft_chainComplexFunctor_map_app_comp_chainComplexPairing _ e.hom _).symm
  refine LinearMap.ext fun α ↦ ?_
  have hm := TauCeti.ChainComplex.cap_naturality (k := ℤ)
    (P.alexanderWhitneyDiagonal (ρ_ I).inv)
    ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ L).hom)
    (P.alexanderWhitneyDiagonal (TauCeti.integralCoeffComul : I ⟶ I ⊗ I))
    ((TopCat.toSSet.obj P.fst).chainComplexPairing ((L ◁ e.hom) ≫ (ρ_ L).hom))
    (𝟙 _) (𝟙 _) g (𝟙 _) hD ha p q n h α
  have hf' : HomologicalComplex.homologyMap
      ((TauCeti.ChainComplex.linearYonedaFunctor ℤ L).map (𝟙 (P.singularChainComplex I)).op) p =
        𝟙 _ := by
    rw [op_id, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_id,
    Category.comp_id, Category.id_comp] at hm
  rw [TopPair.singularCap_def, TopPair.singularCap_def]
  refine (congrArg _ ?_).trans hm
  exact ((ConcreteCategory.congr_hom hf' α).trans (ConcreteCategory.id_apply α)).symm

/-- Compactly supported cohomology of an open convex bounded subset of `ℝⁿ` vanishes above `n`. -/
theorem isZero_compactSupportCohomology_of_convex (n : ℕ) (L : ModuleCat.{0} ℤ)
    (M : Type) [TopologicalSpace M] [T2Space M]
    (f : M → (Fin n → ℝ)) (hf : IsOpenEmbedding f)
    (hc : Convex ℝ (Set.range f)) (hb : Bornology.IsBounded (Set.range f))
    (j : ℕ) (hj : n < j) :
    Limits.IsZero ((TopCat.of M).compactSupportCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L j) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact (TauCeti.isZero_singularCohomology_of_isEmpty _ ℤ L (TopCat.of M) j).of_iso
      (TopCat.compactSupportCohomologyIsoOfCompactSpace j)
  have hopen : IsOpen (Set.range f) := hf.isOpen_range
  obtain ⟨e, he, -, -⟩ := exists_homeomorph_image_eq hc
    (by rw [hopen.interior_eq]; exact ⟨f x, x, rfl⟩)
    ((NormedSpace.isVonNBounded_iff ℝ).2 hb) (convex_ball (0 : Fin n → ℝ) 1)
    (by rw [Metric.isOpen_ball.interior_eq]; exact ⟨0, Metric.mem_ball_self one_pos⟩)
    ((NormedSpace.isVonNBounded_iff ℝ).2 Metric.isBounded_ball)
  rw [hopen.interior_eq, Metric.isOpen_ball.interior_eq] at he
  let H : M ≃ₜ (Fin n → ℝ) := hf.isEmbedding.toHomeomorph.trans
    ((e.image (Set.range f)).trans ((Homeomorph.setCongr he).trans Homeomorph.unitBall.symm))
  let φ : TopCat.of M ⟶ TopCat.of (Fin n → ℝ) := TopCat.ofHom H.toContinuousMap
  let ψ : TopCat.of (Fin n → ℝ) ⟶ TopCat.of M := TopCat.ofHom H.symm.toContinuousMap
  have hφ : IsOpenEmbedding φ := H.isOpenEmbedding
  have hψ : IsOpenEmbedding ψ := H.symm.isOpenEmbedding
  have hφψ : φ ≫ ψ = 𝟙 _ := by ext y; exact H.symm_apply_apply y
  have hz₀ := TopCat.isZero_compactSupportCohomology_euclidean (k := ℤ)
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (N := L) (E := Fin n → ℝ) (n := j) (by simp; omega)
  have hsub : Subsingleton ((TopCat.of (Fin n → ℝ)).compactSupportCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L j) := by
    convert ModuleCat.subsingleton_of_isZero hz₀
    cases (CategoryTheory.Linear.preadditiveIntLinear (C := ModuleCat.{0} ℤ))
    cases (ModuleCat.instLinear (S := ℤ))
    congr
    exact Subsingleton.elim _ _
  have hz : Limits.IsZero ((TopCat.of (Fin n → ℝ)).compactSupportCohomology
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L j) := ModuleCat.isZero_of_subsingleton _
  have hφψ' : IsOpenEmbedding (φ ≫ ψ) := by
    rw [hφψ]
    simpa using IsOpenEmbedding.id
  have hcomp := TopCat.compactSupportCohomologyExtend_comp
    (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) hφ hψ j hφψ'
  rw [TopCat.compactSupportCohomologyExtend_congr hφψ hφψ'
    (by simpa using IsOpenEmbedding.id) j, TopCat.compactSupportCohomologyExtend_id] at hcomp
  refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
  rw [hcomp, hz.eq_of_tgt (TopCat.compactSupportCohomologyExtend hφ j) 0, Limits.zero_comp]

/-- The Mayer-Vietoris induction on the number of convex sets. -/
theorem finiteConvexUnion_dualityMap (n : ℕ) (L : ModuleCat.{0} ℤ) (m : ℕ) :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin n → ℝ) M]
      (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n)
      (f : M → (Fin n → ℝ)) (_ : IsOpenEmbedding f) (C : Fin m → Set (Fin n → ℝ))
      (_ : ∀ k, IsOpen (C k) ∧ Convex ℝ (C k) ∧ Bornology.IsBounded (C k))
      (_ : Set.range f = ⋃ k, C k),
      (∀ (p q : ℕ) (h : p + q = n),
        Function.Bijective (o.dualityMap (Module.finrank_fin_fun ℝ) L p q h)) ∧
      ∀ j : ℕ, n < j → Limits.IsZero ((TopCat.of M).compactSupportCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L j) := by
  induction m with
  | zero =>
    intro M _ _ _ o f hf C hC hcover
    have : IsEmpty M := ⟨fun x ↦ by
      have hx : f x ∈ ⋃ k, C k := hcover ▸ Set.mem_range_self x
      simp at hx⟩
    exact ⟨fun p q h ↦ o.bijective_dualityMap_of_isEmpty _ L h, fun j _ ↦
      (TauCeti.isZero_singularCohomology_of_isEmpty _ ℤ L (TopCat.of M) j).of_iso
        (TopCat.compactSupportCohomologyIsoOfCompactSpace j)⟩
  | succ m ih =>
    intro M _ _ _ o f hf C hC hcover
    have hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    have : SecondCountableTopology M := hf.isEmbedding.secondCountableTopology
    let U : Opens M := ⟨f ⁻¹' ⋃ k : Fin m, C k.castSucc,
      (isOpen_iUnion fun k ↦ (hC _).1).preimage hf.continuous⟩
    let V : Opens M := ⟨f ⁻¹' C (Fin.last m), (hC _).1.preimage hf.continuous⟩
    have hUV : U ⊔ V = ⊤ := by
      apply Opens.ext
      refine Set.eq_univ_of_forall fun x ↦ ?_
      have hx : f x ∈ ⋃ k, C k := hcover ▸ Set.mem_range_self x
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hx
      induction k using Fin.lastCases with
      | last => exact Or.inr hk
      | cast k => exact Or.inl (Set.mem_iUnion.2 ⟨k, hk⟩)
    have hemb (A : Opens M) : IsOpenEmbedding (fun x : A ↦ f x) :=
      hf.comp A.2.isOpenEmbedding_subtypeVal
    have hrange (A : Opens M) (S : Set (Fin n → ℝ)) (hA : (A : Set M) = f ⁻¹' S)
        (hS : S ⊆ Set.range f) : Set.range (fun x : A ↦ f x) = S := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        have hx : (x : M) ∈ (A : Set M) := x.2
        rw [hA] at hx
        exact hx
      · intro hy
        obtain ⟨x, rfl⟩ := hS hy
        have hx : x ∈ (A : Set M) := by rw [hA]; exact hy
        exact ⟨⟨x, hx⟩, rfl⟩
    have hsub (S : Set (Fin n → ℝ)) (hS : S ⊆ ⋃ k, C k) : S ⊆ Set.range f := hcover ▸ hS
    have hhom (A : Opens M) (j : ℕ) (hj : n < j) := TauCeti.isZero_singularHomology_of_lt
      (M := A) (E := Fin n → ℝ) L hn hj
    obtain ⟨δc, -, -, -, -, -, -, -, -, -, -, hfive⟩ := capMayerVietoris n M o L U V hUV
    refine (fun hh ↦ ⟨hh.1, fun j hj ↦ (hh.2 j hj).1⟩) (hfive ?_)
    rintro A (rfl | rfl | rfl)
    · obtain ⟨hb, hz⟩ := ih U (o.comap U.2.isOpenEmbedding_subtypeVal) _ (hemb U)
        (fun k ↦ C k.castSucc) (fun k ↦ hC _)
        (hrange U _ rfl (hsub _ (Set.iUnion_subset fun k ↦ Set.subset_iUnion C _)))
      exact ⟨hb, fun j hj ↦ ⟨hz j hj, hhom U j hj⟩⟩
    · have hr := hrange V (C (Fin.last m)) rfl (hsub _ (Set.subset_iUnion C _))
      exact ⟨fun p q h ↦ TauCeti.HomologicalOrientation.bijective_dualityMap_of_convex
          hn L h _ (hemb V) (hr ▸ (hC _).2.1), fun j hj ↦
        ⟨isZero_compactSupportCohomology_of_convex n L V _ (hemb V) (hr ▸ (hC _).2.1)
          (hr ▸ (hC _).2.2) j hj, hhom V j hj⟩⟩
    · have hA : ((U ⊓ V : Opens M) : Set M) =
          f ⁻¹' ⋃ k : Fin m, (C k.castSucc ∩ C (Fin.last m)) := by
        ext x
        simp [U, V, Set.iUnion_inter]
      obtain ⟨hb, hz⟩ := ih (U ⊓ V : Opens M)
        (o.comap (U ⊓ V : Opens M).2.isOpenEmbedding_subtypeVal) _ (hemb _)
        (fun k ↦ C k.castSucc ∩ C (Fin.last m))
        (fun k ↦ ⟨(hC _).1.inter (hC _).1, (hC _).2.1.inter (hC _).2.1,
          (hC _).2.2.subset Set.inter_subset_left⟩)
        (hrange _ _ hA (hsub _ (Set.iUnion_subset fun k ↦
          Set.inter_subset_left.trans (Set.subset_iUnion C _))))
      exact ⟨hb, fun j hj ↦ ⟨hz j hj, hhom _ j hj⟩⟩

/-- The finite-union step of Euclidean cap duality, for a space whose image under an open
embedding into Euclidean space is a finite union of bounded convex open sets. -/
@[blueprint "finite_convex_open_union_duality"]
theorem finiteConvexOpenUnionDuality (n : ℕ)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (L : ModuleCat.{0} ℤ)
    (f : M → (Fin n → ℝ)) (hf : IsOpenEmbedding f)
    (m : ℕ) (C : Fin m → Set (Fin n → ℝ))
    (hC : ∀ k, IsOpen (C k) ∧ Convex ℝ (C k) ∧ Bornology.IsBounded (C k))
    (hcover : Set.range f = ⋃ k, C k) :
    let X := TopCat.of M
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let e : I ≅ 𝟙_ (ModuleCat.{0} ℤ) := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let u : I ⟶ I ⊗ I := TauCeti.integralCoeffComul
    let act : L ⊗ I ⟶ L := (L ◁ e.hom) ≫ (ρ_ L).hom
    have hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    (∀ j : ℕ, n < j → Subsingleton (X.compactSupportCohomology I ℤ L j)) ∧
    (∀ j : ℕ, n < j →
      Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) j).obj L).obj X)) ∧
    ∀ (p q : ℕ) (h : p + q = n)
        (D : X.compactSupportCohomology I ℤ L p ⟶
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X),
        (∀ (A : Compacts X) (α : (TopPair.ofSubset (A : Set X)ᶜ).singularCohomology I ℤ L p),
          D (TopCat.compactSupportCohomologyι p A α) =
            (TopPair.ofSubset (A : Set X)ᶜ).singularCap ℤ u act p q n h α
              (o.fundamentalClassOn hn A.isCompact)) →
        Function.Bijective D := by
  intro X I e u act hn
  have key := finiteConvexUnion_dualityMap n L m M o f hf C hC hcover
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun p q h D hD ↦ ?_⟩
  · exact ModuleCat.subsingleton_of_isZero (key.2 j hj)
  · exact ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularHomology_of_lt L hn hj)
  · have hDeq : D = o.dualityMap hn L p q h := by
      refine TopCat.compactSupportCohomology_hom_ext fun A ↦ ?_
      ext α
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hD A α,
        o.dualityMap_compactSupportCohomologyι_apply hn L p q h A α]
      exact congrArg (fun c ↦ (c α).hom (o.fundamentalClassOn hn A.isCompact))
        (singularCap_integralCoeffComul_eq (TopPair.ofSubset (A : Set X)ᶜ) L p q n h)
    rw [hDeq]
    exact key.1 p q h

end HodgeAtoms

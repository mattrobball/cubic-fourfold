module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.naturality

public section

open CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- There is a unique cochain map whose value on each simplex is the image under ρ of the
R-cochain's value there. -/
@[blueprint "integral_to_rational_sheaf_cochain_presheaf_map_exists"]
theorem integralToRationalSheafCochainPresheafMap_exists (R S : Type 0) [CommRing R] [CommRing S]
    (ρ : R →+* S) (X : TopCat.{0}) :
    ∃! φ : AlgebraicTopology.Singular.singularCochainPresheafComplex R X ⟶
        AlgebraicTopology.Singular.singularCochainPresheafComplex S X,
      ∀ (n : ℕ) (U : (Opens X)ᵒᵖ)
          (f : ((AlgebraicTopology.Singular.openSingularChainComplexFunctor R X).obj
            U.unop).X n ⟶ ModuleCat.of R R)
          (σ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).obj
            (Opposite.op (SimplexCategory.mk n))),
        (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).ιChainComplex
              (R := ModuleCat.of S S) σ ≫
            ModuleCat.ofHom (((φ.f n).app U).hom f.hom)).hom 1) =
          ρ
            (((TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)).ιChainComplex
                (R := ModuleCat.of R R) σ ≫ f).hom 1) := by
  classical
  let A := ρ
  let B (K : Type) [CommRing K] := ModuleCat.of K K
  let V (U : (Opens X)ᵒᵖ) := (Opens.toTopCat X).obj U.unop
  let Rsc := (ModuleCat.restrictScalars.{0} A).mapHomologicalComplex (ComplexShape.up ℕ)
  let c (U : (Opens X)ᵒᵖ) :
      (V U).singularCochainComplex (B R) R (B R) ⟶
        Rsc.obj ((V U).singularCochainComplex (B S) S (B S)) :=
    (singularCochainULiftIso R (V U)).1.inv ≫
      (singularCoefficientChange A (V U)).1.1 ≫
        Rsc.map (singularCochainULiftIso S (V U)).1.hom
  let e (K : Type) [CommRing K] (U : (Opens X)ᵒᵖ) (k : ℕ) :
      ((V U).singularCochainComplex (B K) K (B K)).X k ≃+ AlgebraicTopology.Singular.OpenCochains K X U k :=
    ModuleCat.homAddEquiv
  let a₀ (k : ℕ) (U : (Opens X)ᵒᵖ) :
      (AlgebraicTopology.Singular.singularCochainPresheaf R X k).obj U ⟶
        (AlgebraicTopology.Singular.singularCochainPresheaf S X k).obj U :=
    AddCommGrpCat.ofHom ((e S U k).toAddMonoidHom.comp
      (((c U).f k).hom.toAddMonoidHom.comp (e R U k).symm.toAddMonoidHom))
  let BU (K : Type) [CommRing K] := ModuleCat.of K (ULift.{0} K)
  have eval (k : ℕ) (U : (Opens X)ᵒᵖ) (f : ((AlgebraicTopology.Singular.openSingularChainComplexFunctor R X).obj U.unop).X k ⟶ ModuleCat.of R R)
      (σ : (TopCat.toSSet.obj (V U)).obj (Opposite.op (SimplexCategory.mk k))) :
      ((TopCat.toSSet.obj (V U)).ιChainComplex (R := B S) σ ≫
        ModuleCat.ofHom (((a₀ k U).hom f.hom))).hom 1 =
        ρ (((TopCat.toSSet.obj (V U)).ιChainComplex (R := B R) σ ≫ f).hom 1) := by
    let E_R := singularCochainULiftIso R (V U)
    let E_S := singularCochainULiftIso S (V U)
    let fU : ((TopCat.toSSet.obj (V U)).chainComplex (BU R)).X k ⟶ BU R := E_R.1.inv.f k f
    have hfB : E_R.1.hom.f k fU = f := by
      have h := congrArg (fun g => g.f k) E_R.1.inv_hom_id
      exact ConcreteCategory.congr_hom h f
    have hq := E_R.2 k fU σ
    have hc := (singularCoefficientChange A (V U)).2.1 k fU σ
    have hSraw := E_S.2 k ((singularCoefficientChange A (V U)).1.1.f k fU) σ
    have h1 : ((TopCat.toSSet.obj (V U)).ιChainComplex (R := B S) σ ≫
        ModuleCat.ofHom (((a₀ k U).hom f.hom))).hom 1 =
        ((TopCat.toSSet.obj (V U)).ιChainComplex (R := B S) σ ≫ (E_S.1.hom.f k) ((singularCoefficientChange A (V U)).1.1.f k fU)).hom 1 := by
      rfl
    have h2 : ((TopCat.toSSet.obj (V U)).ιChainComplex (R := B R) σ ≫ f).hom 1 =
        (((TopCat.toSSet.obj (V U)).ιChainComplex (R := BU R) σ ≫ fU).hom (ULift.up 1)).down := by
      rw [← hfB]
      exact (E_R.2 k fU σ)



    calc ((TopCat.toSSet.obj (V U)).ιChainComplex (R := B S) σ ≫
          ModuleCat.ofHom (((a₀ k U).hom f.hom))).hom 1 
        = ((TopCat.toSSet.obj (V U)).ιChainComplex (R := B S) σ ≫ (E_S.1.hom.f k) ((singularCoefficientChange A (V U)).1.1.f k fU)).hom 1 := h1
      _ = (((TopCat.toSSet.obj (V U)).ιChainComplex (R := BU S) σ ≫
          ((singularCoefficientChange A (V U)).1.1.f k fU)).hom (ULift.up 1)).down := by
          rw [E_S.2 k (((singularCoefficientChange A (V U)).1.1.f k) fU) σ]
      _ = ρ (((TopCat.toSSet.obj (V U)).ιChainComplex (R := BU R) σ ≫ fU).hom (ULift.up 1)).down := by
          rw [hc]
      _ = ρ (((TopCat.toSSet.obj (V U)).ιChainComplex (R := B R) σ ≫ f).hom 1) := by
          rw [← h2]

  let E (K : Type) [CommRing K] (Y : TopCat.{0}) := (singularCochainULiftIso K Y).1
  let pullback (K : Type) [CommRing K] (M : ModuleCat.{0} K) {Y Z : TopCat.{0}} (g : Y ⟶ Z) :=
    TopCat.singularCochainComplexMap (R := M) (k := K) (M := M) g
  have hom_natural (K : Type) [CommRing K] {Y Z : TopCat.{0}} (g : Y ⟶ Z) :
      pullback K (BU K) g ≫ (E K Y).hom = (E K Z).hom ≫ pullback K (B K) g := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    let s := TopCat.toSSet.map g
    change ((E K Y).hom.f k).hom ((SSet.chainComplexMap s (BU K)).f k ≫ v) =
      (SSet.chainComplexMap s (B K)).f k ≫ ((E K Z).hom.f k).hom v
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hY := (singularCochainULiftIso K Y).2 k ((SSet.chainComplexMap s (BU K)).f k ≫ v) σ
    have hZ := (singularCochainULiftIso K Z).2 k v (s.app _ σ)
    erw [SSet.ι_chainComplexMap_f_assoc] at hY ⊢
    exact hY.trans hZ.symm
  have inv_natural (K : Type) [CommRing K] {Y Z : TopCat.{0}} (g : Y ⟶ Z) :
      pullback K (B K) g ≫ (E K Y).inv = (E K Z).inv ≫ pullback K (BU K) g := by
    apply (cancel_mono (E K Y).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hom_natural K g, Iso.inv_hom_id_assoc]
  have c_natural {U W : (Opens X)ᵒᵖ} (i : U ⟶ W) :
      let g := (Opens.toTopCat X).map i.unop
      pullback R (B R) g ≫ c W = c U ≫ Rsc.map (pullback S (B S) g) := by
    intro g
    simp only [c, Category.assoc, ← Functor.map_comp]
    change pullback R (B R) g ≫ (E R (V W)).inv ≫
        (singularCoefficientChange A (V W)).1.1 ≫ Rsc.map (E S (V W)).hom =
      (E R (V U)).inv ≫ (singularCoefficientChange A (V U)).1.1 ≫
        Rsc.map ((E S (V U)).hom ≫ pullback S (B S) g)
    rw [← hom_natural S g, Functor.map_comp]
    have h : pullback R (BU R) g ≫ (singularCoefficientChange A (V W)).1.1 =
        (singularCoefficientChange A (V U)).1.1 ≫ Rsc.map (pullback S (BU S) g) :=
      (singularCoefficientChange_naturality A g).1
    rw [← reassoc_of% h, ← reassoc_of% (inv_natural R g)]
  let a : AlgebraicTopology.Singular.singularCochainPresheafComplex R X ⟶
      AlgebraicTopology.Singular.singularCochainPresheafComplex S X :=
    { f := fun k =>
        { app := a₀ k
          naturality := by
            intro U W i
            apply ConcreteCategory.hom_ext
            intro v
            have h := congrArg (fun f => f.f k) (c_natural i)
            exact congrArg (e S W k)
              (ConcreteCategory.congr_hom h ((e R U k).symm v)) }
      comm' := by
        intro i j hij
        obtain rfl : i + 1 = j := hij
        rw [AlgebraicTopology.Singular.singularCochainPresheafComplex_d,
          AlgebraicTopology.Singular.singularCochainPresheafComplex_d]
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        intro v
        exact congrArg (e S U (i + 1))
          (ConcreteCategory.congr_hom ((c U).comm i (i + 1)) ((e R U i).symm v)) }
  refine ⟨a, ?_, ?_⟩
  · intro n U f σ
    exact eval n U f σ
  · intro ψ hψ
    apply HomologicalComplex.hom_ext
    intro n
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro f
    let f' : ((AlgebraicTopology.Singular.openSingularChainComplexFunctor R X).obj U.unop).X n ⟶ ModuleCat.of R R := ModuleCat.ofHom f
    have hModule : ModuleCat.ofHom (((ψ.f n).app U) f) = ModuleCat.ofHom (((a.f n).app U) f) := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx : x = (x : S) • (1 : S) := by simp
      rw [hx, map_smul, map_smul]
      have h1 : ((TopCat.toSSet.obj ((Opens.toTopCat X).obj (Opposite.unop U))).ιChainComplex (R := B S) σ ≫
          ModuleCat.ofHom ((ConcreteCategory.hom ((ψ.f n).app U)) f)).hom 1 =
          ρ (((TopCat.toSSet.obj ((Opens.toTopCat X).obj (Opposite.unop U))).ιChainComplex (R := B R) σ ≫ f').hom 1) :=
        hψ n U f' σ
      have h2 : ((TopCat.toSSet.obj ((Opens.toTopCat X).obj (Opposite.unop U))).ιChainComplex (R := B S) σ ≫
          ModuleCat.ofHom ((ConcreteCategory.hom ((a.f n).app U)) f)).hom 1 =
          ρ (((TopCat.toSSet.obj ((Opens.toTopCat X).obj (Opposite.unop U))).ιChainComplex (R := B R) σ ≫ f').hom 1) :=
        eval n U f' σ
      have e1 : x • ((TopCat.toSSet.obj ((Opens.toTopCat X).obj (Opposite.unop U))).ιChainComplex (R := B S) σ ≫
          ModuleCat.ofHom ((ConcreteCategory.hom ((ψ.f n).app U)) f)).hom 1 =
          x • ρ (((TopCat.toSSet.obj ((Opens.toTopCat X).obj (Opposite.unop U))).ιChainComplex (R := B R) σ ≫ f').hom 1) :=
        congrArg (x • ·) h1
      have e2 : x • ((TopCat.toSSet.obj ((Opens.toTopCat X).obj (Opposite.unop U))).ιChainComplex (R := B S) σ ≫
          ModuleCat.ofHom ((ConcreteCategory.hom ((a.f n).app U)) f)).hom 1 =
          x • ρ (((TopCat.toSSet.obj ((Opens.toTopCat X).obj (Opposite.unop U))).ιChainComplex (R := B R) σ ≫ f').hom 1) :=
        congrArg (x • ·) h2
      exact e1.trans e2.symm
    exact congrArg (fun m => m.hom) hModule



end HodgeAtoms

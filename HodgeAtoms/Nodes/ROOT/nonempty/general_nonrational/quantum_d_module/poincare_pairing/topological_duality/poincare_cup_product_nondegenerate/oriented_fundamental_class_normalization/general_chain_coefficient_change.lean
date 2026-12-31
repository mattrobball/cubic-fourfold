module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.RelativeHomotopyInvariance
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.restrict_scalars_homology_iso
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.chain_level_coefficient_change_public.singularChainCoefficientChange

/-!
# General coefficient change on the existing HC chains and homology

The root construction returns the actual five map families together with their contract.
All intermediate constructions and proofs are local subterms of this one definition.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicTopology AlgebraicTopology.Singular
open scoped Simplicial

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change"]
def generalChainCoefficientChange :
  let coefficientRestrictChains {R : Type} [CommRing R] (ρ : ℤ →+* R) :=
    (ModuleCat.restrictScalars ρ).mapHomologicalComplex (ComplexShape.down ℕ)
  let generalRestrictScalarsHomologyIso {R : Type} [CommRing R] (ρ : ℤ →+* R) (j : ℕ) :
      HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) j ⋙
          ModuleCat.restrictScalars ρ ≅
        coefficientRestrictChains ρ ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j :=
    (Functor.mapHomologicalComplexCompHomologyFunctorIso
      (ModuleCat.restrictScalars ρ) (ComplexShape.down ℕ) j).symm
  { allMaps : ∀ {R : Type} [CommRing R] (ρ : ℤ →+* R),
      (ModuleCat.of ℤ ℤ ⟶ (ModuleCat.restrictScalars ρ).obj (ModuleCat.of R R)) ×
      (∀ X : TopCat.{0}, SingularChainComplex ℤ X ⟶
        (coefficientRestrictChains ρ).obj (SingularChainComplex R X)) ×
      (∀ P : TopPair.{0}, (relativeChainFunctor ℤ).obj P ⟶
        (coefficientRestrictChains ρ).obj ((relativeChainFunctor R).obj P)) ×
      (∀ (X : TopCat.{0}) (j : ℕ), ↑(Homology ℤ X j) →+ ↑(Homology R X j)) ×
      (∀ (P : TopPair.{0}) (j : ℕ), ↑(RelativeHomology ℤ P j) →+ ↑(RelativeHomology R P j)) //
    (∀ {R : Type} [CommRing R] (ρ : ℤ →+* R),
      let maps := allMaps ρ
      (∀ a : ℤ, maps.1.hom a = ρ a) ∧
      (∀ X : TopCat.{0}, maps.2.1 X =
        ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map maps.1).app (TopCat.toSSet.obj X) ≫
        (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars ρ)
          (ModuleCat.of R R)).inv.app (TopCat.toSSet.obj X)) ∧
      (∀ (X : TopCat.{0}) (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k⦌),
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (maps.2.1 X).f k =
          maps.1 ≫ (ModuleCat.restrictScalars ρ).map ((TopCat.toSSet.obj X).ιChainComplex σ)) ∧
      (∀ (X : TopCat.{0}) (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k⦌) (a : ℤ),
        ((maps.2.1 X).f k).hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a) =
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ).hom (ρ a)) ∧
      (∀ (X : TopCat.{0}) (i j : ℕ),
        (maps.2.1 X).f i ≫ ((coefficientRestrictChains ρ).obj (SingularChainComplex R X)).d i j =
          (SingularChainComplex ℤ X).d i j ≫ (maps.2.1 X).f j) ∧
      (∀ (X Y : TopCat.{0}) (f : X ⟶ Y),
        ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f ≫
          maps.2.1 Y = maps.2.1 X ≫ (coefficientRestrictChains ρ).map
          (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f)) ∧
      (∀ P : TopPair.{0}, relativeChainProjection ℤ P ≫ maps.2.2.1 P =
        maps.2.1 P.fst ≫ (coefficientRestrictChains ρ).map (relativeChainProjection R P)) ∧
      (∀ (P : TopPair.{0}) (i j : ℕ),
        (maps.2.2.1 P).f i ≫ ((coefficientRestrictChains ρ).obj ((relativeChainFunctor R).obj P)).d i j =
          ((relativeChainFunctor ℤ).obj P).d i j ≫ (maps.2.2.1 P).f j) ∧
      (∀ (P Q : TopPair.{0}) (f : P ⟶ Q),
        (relativeChainFunctor ℤ).map f ≫ maps.2.2.1 Q = maps.2.2.1 P ≫
          (coefficientRestrictChains ρ).map ((relativeChainFunctor R).map f)) ∧
      (∀ (D : ChainCategory R) (j : ℕ),
        (generalRestrictScalarsHomologyIso ρ j).app D =
          ((D.sc j).mapHomologyIso (ModuleCat.restrictScalars ρ)).symm) ∧
      (∀ (X : TopCat.{0}) (j : ℕ), maps.2.2.2.1 X j =
        ((ModuleCat.semilinearMapAddEquiv ρ (Homology ℤ X j) (Homology R X j)).symm
          (HomologicalComplex.homologyMap (maps.2.1 X) j ≫
            (generalRestrictScalarsHomologyIso ρ j).inv.app (SingularChainComplex R X))).toAddMonoidHom) ∧
      (∀ (P : TopPair.{0}) (j : ℕ), maps.2.2.2.2 P j =
        ((ModuleCat.semilinearMapAddEquiv ρ (RelativeHomology ℤ P j) (RelativeHomology R P j)).symm
          (HomologicalComplex.homologyMap (maps.2.2.1 P) j ≫
            (generalRestrictScalarsHomologyIso ρ j).inv.app ((relativeChainFunctor R).obj P))).toAddMonoidHom) ∧
      (∀ (X Y : TopCat.{0}) (f : X ⟶ Y) (j : ℕ) (c : Homology ℤ X j),
        maps.2.2.2.1 Y j (homologyMap ℤ j f c) = homologyMap R j f (maps.2.2.2.1 X j c)) ∧
      (∀ (P Q : TopPair.{0}) (f : P ⟶ Q) (j : ℕ) (c : RelativeHomology ℤ P j),
        maps.2.2.2.2 Q j (relativeHomologyMap ℤ j f c) =
          relativeHomologyMap R j f (maps.2.2.2.2 P j c)) ∧
      (∀ (P : TopPair.{0}) (j : ℕ) (c : Homology ℤ P.fst j),
        maps.2.2.2.2 P j ((relativeHomologyProjection ℤ P j).hom c) =
          (relativeHomologyProjection R P j).hom (maps.2.2.2.1 P.fst j c))) ∧
    ((allMaps (Int.castRingHom ℂ)).1 = ModuleCat.unitToRestrictScalars (Int.castRingHom ℂ)) ∧
    (∀ X : TopCat.{0}, (allMaps (Int.castRingHom ℂ)).2.1 X = singularChainCoefficientChange X) ∧
    (∀ j : ℕ, generalRestrictScalarsHomologyIso (Int.castRingHom ℂ) j =
      restrictScalarsHomologyIso.{0} j) } := by
  let generalCoefficientCast {R : Type} [CommRing R] (ρ : ℤ →+* R) :
      ModuleCat.of ℤ ℤ ⟶ (ModuleCat.restrictScalars ρ).obj (ModuleCat.of R R) :=
    ModuleCat.unitToRestrictScalars ρ
  let generalCoefficientCast_apply {R : Type} [CommRing R] (ρ : ℤ →+* R) (a : ℤ) :
      (generalCoefficientCast ρ).hom a = ρ a :=
    ModuleCat.unitToRestrictScalars_apply ρ a
  let generalSingularChainCoefficientChange {R : Type} [CommRing R] (ρ : ℤ →+* R) (X : TopCat.{0}) :
      SingularChainComplex ℤ X ⟶
        ((ModuleCat.restrictScalars ρ).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj (SingularChainComplex R X) :=
    X.restrictScalarsChainMap ρ (generalCoefficientCast ρ)
  let generalSingularChainCoefficientChange_form {R : Type} [CommRing R] (ρ : ℤ →+* R)
      (X : TopCat.{0}) : generalSingularChainCoefficientChange ρ X =
        ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (generalCoefficientCast ρ)).app
          (TopCat.toSSet.obj X) ≫
        (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars ρ)
          (ModuleCat.of R R)).inv.app (TopCat.toSSet.obj X) := by
    apply HomologicalComplex.hom_ext
    intro k
    apply SSet.chainComplex_hom_ext
    intro σ
    have hL : (TopCat.toSSet.obj X).ιChainComplex σ ≫
        (X.restrictScalarsChainMap ρ (generalCoefficientCast ρ)).f k =
        generalCoefficientCast ρ ≫ (ModuleCat.restrictScalars ρ).map
          ((TopCat.toSSet.obj X).ιChainComplex σ) :=
      TopCat.ιChainComplex_restrictScalarsChainMap_f X ρ (generalCoefficientCast ρ) σ
    refine hL.trans ?_
    have h' : (TopCat.toSSet.obj X).ιChainComplex σ ≫
        ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars ρ)
          (ModuleCat.of R R)).inv.app (TopCat.toSSet.obj X)).f k =
        (ModuleCat.restrictScalars ρ).map ((TopCat.toSSet.obj X).ιChainComplex σ) := by
      have h := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
        (TopCat.toSSet.obj X) (ModuleCat.restrictScalars ρ) (R := ModuleCat.of R R) σ
      rw [← h, Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id_app]
      simp
    have h2 : (TopCat.toSSet.obj X).ιChainComplex σ ≫
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (generalCoefficientCast ρ)).app
          (TopCat.toSSet.obj X)).f k =
        generalCoefficientCast ρ ≫ (TopCat.toSSet.obj X).ιChainComplex σ := by
      simp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    erw [HomologicalComplex.comp_f, ← Category.assoc, h2, Category.assoc, h']
    rfl
  let generalSingularChainCoefficientChange_spec {R : Type} [CommRing R] (ρ : ℤ →+* R) :
      (∀ (X : TopCat.{0}) (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k⦌),
        (TopCat.toSSet.obj X).ιChainComplex σ ≫ (generalSingularChainCoefficientChange ρ X).f k =
          generalCoefficientCast ρ ≫ (ModuleCat.restrictScalars ρ).map
            ((TopCat.toSSet.obj X).ιChainComplex σ)) ∧
      (∀ (X : TopCat.{0}) (i j : ℕ),
        (generalSingularChainCoefficientChange ρ X).f i ≫
            (((ModuleCat.restrictScalars ρ).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj (SingularChainComplex R X)).d i j =
          (SingularChainComplex ℤ X).d i j ≫ (generalSingularChainCoefficientChange ρ X).f j) ∧
      (∀ (X Y : TopCat.{0}) (f : X ⟶ Y),
        ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f ≫
            generalSingularChainCoefficientChange ρ Y =
          generalSingularChainCoefficientChange ρ X ≫
            ((ModuleCat.restrictScalars ρ).mapHomologicalComplex
              (ComplexShape.down ℕ)).map
                (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f)) := by
    refine ⟨?_, fun X i j => (generalSingularChainCoefficientChange ρ X).comm i j, ?_⟩
    · intro X k σ
      have h := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
        (TopCat.toSSet.obj X) (ModuleCat.restrictScalars ρ) (R := ModuleCat.of R R)
        σ
      have h' : (TopCat.toSSet.obj X).ιChainComplex σ ≫
          ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars ρ)
            (ModuleCat.of R R)).inv.app (TopCat.toSSet.obj X)).f k =
          (ModuleCat.restrictScalars ρ).map
            ((TopCat.toSSet.obj X).ιChainComplex σ) := by
        calc _ = ((ModuleCat.restrictScalars ρ).map
                ((TopCat.toSSet.obj X).ιChainComplex σ) ≫
                ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars
                  ρ) (ModuleCat.of R R)).hom.app (TopCat.toSSet.obj X)).f k) ≫
                ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars
                  ρ) (ModuleCat.of R R)).inv.app (TopCat.toSSet.obj X)).f k := by
              rw [h]
          _ = _ := by
              rw [Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id_app]
              simp
      have h2 : (TopCat.toSSet.obj X).ιChainComplex σ ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (generalCoefficientCast ρ)).app
            (TopCat.toSSet.obj X)).f k =
          generalCoefficientCast ρ ≫ (TopCat.toSSet.obj X).ιChainComplex σ := by
        simp [SSet.chainComplexFunctor, SSet.ιChainComplex]
      have h3 : (generalSingularChainCoefficientChange ρ X).f k =
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (generalCoefficientCast ρ)).app
            (TopCat.toSSet.obj X)).f k ≫
          ((SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars ρ)
            (ModuleCat.of R R)).inv.app (TopCat.toSSet.obj X)).f k := by
        rw [generalSingularChainCoefficientChange_form]; rfl
      rw [h3]
      erw [← Category.assoc, h2, Category.assoc, h']
      rfl
    · intro X Y f
      have e1 := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map (generalCoefficientCast ρ)).naturality
        (TopCat.toSSet.map f)
      have e2 := (SSet.chainComplexFunctorObjCompMapIso (ModuleCat.restrictScalars
        ρ) (ModuleCat.of R R)).inv.naturality (TopCat.toSSet.map f)
      rw [generalSingularChainCoefficientChange_form, generalSingularChainCoefficientChange_form]
      erw [← Category.assoc, e1, Category.assoc, e2]
      rfl
  let generalSingularChainCoefficientChange_simplex {R : Type} [CommRing R] (ρ : ℤ →+* R)
      (X : TopCat.{0}) (k : ℕ) (σ : (TopCat.toSSet.obj X) _⦋k⦌) (a : ℤ) :
      ((generalSingularChainCoefficientChange ρ X).f k).hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a) =
        ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ).hom (ρ a) := by
    let iZ : ModuleCat.of ℤ ℤ ⟶ (SingularChainComplex ℤ X).X k :=
      (TopCat.toSSet.obj X).ιChainComplex σ
    let iR : ModuleCat.of R R ⟶ (SingularChainComplex R X).X k :=
      (TopCat.toSSet.obj X).ιChainComplex σ
    let g : (SingularChainComplex ℤ X).X k ⟶
        (ModuleCat.restrictScalars ρ).obj ((SingularChainComplex R X).X k) :=
      (generalSingularChainCoefficientChange ρ X).f k
    have e : iZ ≫ g = generalCoefficientCast ρ ≫ (ModuleCat.restrictScalars ρ).map iR :=
      (generalSingularChainCoefficientChange_spec ρ).1 X k σ
    exact (ModuleCat.comp_apply iZ g a).symm.trans
      ((congrArg (fun m => m.hom a) e).trans
        ((ModuleCat.comp_apply (generalCoefficientCast ρ) ((ModuleCat.restrictScalars ρ).map iR) a).trans
          (congrArg iR.hom (generalCoefficientCast_apply ρ a))))
  let coefficientRestrictChains {R : Type} [CommRing R] (ρ : ℤ →+* R) : ChainCategory R ⥤ ChainCategory ℤ :=
    (ModuleCat.restrictScalars ρ).mapHomologicalComplex (ComplexShape.down ℕ)
  let generalSingularChainCoefficientChange_naturality {R : Type} [CommRing R] (ρ : ℤ →+* R)
      {X Y : TopCat.{0}} (f : X ⟶ Y) :
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f ≫
          generalSingularChainCoefficientChange ρ Y =
        generalSingularChainCoefficientChange ρ X ≫ (coefficientRestrictChains ρ).map
          (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f) :=
    (generalSingularChainCoefficientChange_spec ρ).2.2 X Y f
  let generalCoefficientChange_relative_condition {R : Type} [CommRing R] (ρ : ℤ →+* R) (P : TopPair.{0}) :
      ((chainPairFunctor ℤ).obj P).hom ≫
          (generalSingularChainCoefficientChange ρ P.fst ≫
            (coefficientRestrictChains ρ).map (relativeChainProjection R P)) = 0 := by
    change ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).map P.hom ≫ (generalSingularChainCoefficientChange ρ P.fst ≫
        (coefficientRestrictChains ρ).map (relativeChainProjection R P)) = 0
    rw [← Category.assoc]
    erw [generalSingularChainCoefficientChange_naturality ρ P.hom, Category.assoc,
      ← Functor.map_comp]
    change generalSingularChainCoefficientChange ρ P.snd ≫
      (coefficientRestrictChains ρ).map
        (((chainPairFunctor R).obj P).hom ≫ relativeChainProjection R P) = 0
    erw [subspaceChainMap_relativeChainProjection R P, Functor.map_zero, comp_zero]
  let generalRelativeChainCoefficientChange {R : Type} [CommRing R] (ρ : ℤ →+* R) (P : TopPair.{0}) :
      (relativeChainFunctor ℤ).obj P ⟶
        (coefficientRestrictChains ρ).obj ((relativeChainFunctor R).obj P) :=
    cokernel.desc ((chainPairFunctor ℤ).obj P).hom
      (generalSingularChainCoefficientChange ρ P.fst ≫
        (coefficientRestrictChains ρ).map (relativeChainProjection R P))
      (generalCoefficientChange_relative_condition ρ P)
  let generalRelativeChainCoefficientChange_projection {R : Type} [CommRing R] (ρ : ℤ →+* R) (P : TopPair.{0}) :
      relativeChainProjection ℤ P ≫ generalRelativeChainCoefficientChange ρ P =
        generalSingularChainCoefficientChange ρ P.fst ≫
          (coefficientRestrictChains ρ).map (relativeChainProjection R P) :=
    cokernel.π_desc _ _ _
  let generalRelativeChainCoefficientChange_projection_assoc {R : Type} [CommRing R]
      (ρ : ℤ →+* R) (P : TopPair.{0}) {Z : ChainCategory ℤ}
      (g : (coefficientRestrictChains ρ).obj ((relativeChainFunctor R).obj P) ⟶ Z) :
      relativeChainProjection ℤ P ≫ generalRelativeChainCoefficientChange ρ P ≫ g =
        generalSingularChainCoefficientChange ρ P.fst ≫
          (coefficientRestrictChains ρ).map (relativeChainProjection R P) ≫ g := by
    rw [← Category.assoc, generalRelativeChainCoefficientChange_projection, Category.assoc]
  let generalRelativeChainCoefficientChange_naturality {R : Type} [CommRing R] (ρ : ℤ →+* R)
      {P Q : TopPair.{0}} (f : P ⟶ Q) :
      (relativeChainFunctor ℤ).map f ≫ generalRelativeChainCoefficientChange ρ Q =
        generalRelativeChainCoefficientChange ρ P ≫
          (coefficientRestrictChains ρ).map ((relativeChainFunctor R).map f) := by
    have : Epi (relativeChainProjection ℤ P) :=
      inferInstanceAs (Epi (cokernel.π ((chainPairFunctor ℤ).obj P).hom))
    apply (cancel_epi (relativeChainProjection ℤ P)).1
    rw [← Category.assoc, TopPair.Homotopy.relativeChainProjection_naturality, Category.assoc,
      generalRelativeChainCoefficientChange_projection,
      generalRelativeChainCoefficientChange_projection_assoc,
      ← Functor.map_comp, TopPair.Homotopy.relativeChainProjection_naturality, Functor.map_comp]
    rw [← Category.assoc, generalSingularChainCoefficientChange_naturality, Category.assoc]
  let generalRelativeChainCoefficientChange_differential {R : Type} [CommRing R] (ρ : ℤ →+* R)
      (P : TopPair.{0}) (i j : ℕ) :
      (generalRelativeChainCoefficientChange ρ P).f i ≫
          ((coefficientRestrictChains ρ).obj ((relativeChainFunctor R).obj P)).d i j =
        ((relativeChainFunctor ℤ).obj P).d i j ≫
          (generalRelativeChainCoefficientChange ρ P).f j :=
    (generalRelativeChainCoefficientChange ρ P).comm i j
  let generalRestrictScalarsHomologyIso {R : Type} [CommRing R] (ρ : ℤ →+* R) (j : ℕ) :
      HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) j ⋙
          ModuleCat.restrictScalars ρ ≅
        coefficientRestrictChains ρ ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j :=
    (Functor.mapHomologicalComplexCompHomologyFunctorIso
      (ModuleCat.restrictScalars ρ) (ComplexShape.down ℕ) j).symm
  let generalRestrictScalarsHomologyIso_canonical {R : Type} [CommRing R] (ρ : ℤ →+* R)
      (D : ChainCategory R) (j : ℕ) :
      (generalRestrictScalarsHomologyIso ρ j).app D =
        ((D.sc j).mapHomologyIso (ModuleCat.restrictScalars ρ)).symm := by
    apply Iso.ext
    exact (ModuleCat.restrictScalars ρ).mapHomologicalComplexCompHomologyFunctorIso_inv_app
      (ComplexShape.down ℕ) j D
  let generalCoefficientHomologyMorphism {R : Type} [CommRing R] (ρ : ℤ →+* R)
      {C : ChainCategory ℤ} {D : ChainCategory R}
      (φ : C ⟶ (coefficientRestrictChains ρ).obj D) (j : ℕ) :
      C.homology j ⟶ (ModuleCat.restrictScalars ρ).obj (D.homology j) :=
    HomologicalComplex.homologyMap φ j ≫ (generalRestrictScalarsHomologyIso ρ j).inv.app D
  let generalCoefficientHomologyMorphism_square {R : Type} [CommRing R] (ρ : ℤ →+* R)
      {C C' : ChainCategory ℤ} {D D' : ChainCategory R}
      (φ : C ⟶ (coefficientRestrictChains ρ).obj D)
      (ψ : C' ⟶ (coefficientRestrictChains ρ).obj D')
      (f : C ⟶ C') (g : D ⟶ D')
      (h : f ≫ ψ = φ ≫ (coefficientRestrictChains ρ).map g) (j : ℕ) :
      HomologicalComplex.homologyMap f j ≫ generalCoefficientHomologyMorphism ρ ψ j =
        generalCoefficientHomologyMorphism ρ φ j ≫
          (ModuleCat.restrictScalars ρ).map (HomologicalComplex.homologyMap g j) := by
    have e := congrArg (fun m => HomologicalComplex.homologyMap m j) h
    simp only [HomologicalComplex.homologyMap_comp] at e
    unfold generalCoefficientHomologyMorphism
    erw [← Category.assoc, e, Category.assoc]
    exact congrArg (fun m => HomologicalComplex.homologyMap φ j ≫ m)
      ((generalRestrictScalarsHomologyIso ρ j).inv.naturality g)
  let generalHomologyCoefficientChange {R : Type} [CommRing R] (ρ : ℤ →+* R) (X : TopCat.{0}) (j : ℕ) :
      ↑(Homology ℤ X j) →+ ↑(Homology R X j) :=
    (X.restrictScalarsHomologyMap ρ (generalCoefficientCast ρ) j).hom.toAddMonoidHom
  let generalHomologyCoefficientChange_form {R : Type} [CommRing R] (ρ : ℤ →+* R) (X : TopCat.{0})
      (j : ℕ) : generalHomologyCoefficientChange ρ X j =
        ((ModuleCat.semilinearMapAddEquiv ρ (Homology ℤ X j) (Homology R X j)).symm
          (generalCoefficientHomologyMorphism ρ (generalSingularChainCoefficientChange ρ X) j)).toAddMonoidHom := by
    have e : X.restrictScalarsHomologyMap ρ (generalCoefficientCast ρ) j =
        generalCoefficientHomologyMorphism ρ (generalSingularChainCoefficientChange ρ X) j :=
      TopCat.restrictScalarsHomologyMap_eq X ρ (generalCoefficientCast ρ) j
    apply AddMonoidHom.ext
    intro c
    exact congrArg (fun m => m.hom c) e
  let generalRelativeHomologyCoefficientChange {R : Type} [CommRing R] (ρ : ℤ →+* R) (P : TopPair.{0}) (j : ℕ) :
      ↑(RelativeHomology ℤ P j) →+ ↑(RelativeHomology R P j) :=
    ((ModuleCat.semilinearMapAddEquiv ρ (RelativeHomology ℤ P j) (RelativeHomology R P j)).symm
      (generalCoefficientHomologyMorphism ρ (generalRelativeChainCoefficientChange ρ P) j)).toAddMonoidHom
  let generalHomologyCoefficientChange_naturality {R : Type} [CommRing R] (ρ : ℤ →+* R)
      {X Y : TopCat.{0}} (f : X ⟶ Y) (j : ℕ) (c : Homology ℤ X j) :
      generalHomologyCoefficientChange ρ Y j (homologyMap ℤ j f c) =
        homologyMap R j f (generalHomologyCoefficientChange ρ X j c) := by
    have e := generalCoefficientHomologyMorphism_square ρ
      (generalSingularChainCoefficientChange ρ X) (generalSingularChainCoefficientChange ρ Y)
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)).map f)
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f)
      (generalSingularChainCoefficientChange_naturality ρ f) j
    rw [generalHomologyCoefficientChange_form, generalHomologyCoefficientChange_form]
    exact congrArg (fun m => m.hom c) e
  let generalRelativeHomologyCoefficientChange_naturality {R : Type} [CommRing R] (ρ : ℤ →+* R)
      {P Q : TopPair.{0}} (f : P ⟶ Q) (j : ℕ) (c : RelativeHomology ℤ P j) :
      generalRelativeHomologyCoefficientChange ρ Q j (relativeHomologyMap ℤ j f c) =
        relativeHomologyMap R j f (generalRelativeHomologyCoefficientChange ρ P j c) := by
    have e := generalCoefficientHomologyMorphism_square ρ
      (generalRelativeChainCoefficientChange ρ P) (generalRelativeChainCoefficientChange ρ Q)
      ((relativeChainFunctor ℤ).map f) ((relativeChainFunctor R).map f)
      (generalRelativeChainCoefficientChange_naturality ρ f) j
    exact congrArg (fun m => m.hom c) e
  let generalRelativeHomologyCoefficientChange_projection {R : Type} [CommRing R] (ρ : ℤ →+* R)
      (P : TopPair.{0}) (j : ℕ) (c : Homology ℤ P.fst j) :
      generalRelativeHomologyCoefficientChange ρ P j ((relativeHomologyProjection ℤ P j).hom c) =
        (relativeHomologyProjection R P j).hom (generalHomologyCoefficientChange ρ P.fst j c) := by
    have e := generalCoefficientHomologyMorphism_square ρ
      (generalSingularChainCoefficientChange ρ P.fst) (generalRelativeChainCoefficientChange ρ P)
      (relativeChainProjection ℤ P) (relativeChainProjection R P)
      (generalRelativeChainCoefficientChange_projection ρ P) j
    rw [generalHomologyCoefficientChange_form]
    exact congrArg (fun m => m.hom c) e
  let generalRestrictScalarsHomologyIso_complex (j : ℕ) :
      generalRestrictScalarsHomologyIso (Int.castRingHom ℂ) j =
        restrictScalarsHomologyIso.{0} j := by
    apply Iso.ext
    apply NatTrans.ext
    funext D
    exact congrArg Iso.hom
      ((generalRestrictScalarsHomologyIso_canonical (Int.castRingHom ℂ) D j).trans
        ((restrictScalars_homology_iso j).1 D).symm)
  let generalSingularChainCoefficientChange_complex (X : TopCat.{0}) :
      generalSingularChainCoefficientChange (Int.castRingHom ℂ) X =
        singularChainCoefficientChange X :=
    (singularChainCoefficientChange.eq_def X).symm
  refine ⟨(fun {R} [CommRing R] ρ =>
    (generalCoefficientCast ρ, generalSingularChainCoefficientChange ρ,
      generalRelativeChainCoefficientChange ρ, generalHomologyCoefficientChange ρ,
      generalRelativeHomologyCoefficientChange ρ)), ?_,
    rfl, generalSingularChainCoefficientChange_complex,
    generalRestrictScalarsHomologyIso_complex⟩
  intro R inst ρ
  exact ⟨generalCoefficientCast_apply ρ, fun X => generalSingularChainCoefficientChange_form ρ X,
    (generalSingularChainCoefficientChange_spec ρ).1,
    generalSingularChainCoefficientChange_simplex ρ,
    (generalSingularChainCoefficientChange_spec ρ).2.1,
    (generalSingularChainCoefficientChange_spec ρ).2.2,
    generalRelativeChainCoefficientChange_projection ρ,
    generalRelativeChainCoefficientChange_differential ρ,
    fun P Q f => generalRelativeChainCoefficientChange_naturality ρ f,
    generalRestrictScalarsHomologyIso_canonical ρ,
    fun X j => generalHomologyCoefficientChange_form ρ X j, fun _ _ => rfl,
    fun X Y f j c => generalHomologyCoefficientChange_naturality ρ f j c,
    fun P Q f j c => generalRelativeHomologyCoefficientChange_naturality ρ f j c,
    generalRelativeHomologyCoefficientChange_projection ρ⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Restriction of scalars commutes with homology

Restriction of scalars along `Int.castRingHom ℂ : ℤ →+* ℂ` from complex vector spaces to abelian
groups (`ℤ`-modules) is exact, so it preserves homology. `HodgeAtoms.restrictScalarsHomologyIso`
is the resulting natural isomorphism between "restrict, then take the degree-`n` homology" and
"take the degree-`n` homology, then restrict" on chain complexes of `ℂ`-modules; it holds in every
module universe and is applied directly to HodgeConjecture's singular chain complexes in
universe `0`.
-/

@[expose] public section

open CategoryTheory

universe v

/-- The canonical comparison of restriction of scalars along `Int.castRingHom ℂ` with homology.
For a chain complex `C` of `ℂ`-modules in nonnegative degrees and `n : ℕ`, its component at `C` is
the isomorphism `restrictScalars (H_n C) ≅ H_n (restrictScalars C)` in `ModuleCat ℤ` which is the
inverse of `ShortComplex.mapHomologyIso` for the degree-`n` short complex `C.sc n` (restriction of
scalars is exact, hence preserves homology). It is natural in `C`, and holds in every module
universe `v`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.restrict_scalars_homology_iso.natural_iso"]
noncomputable def HodgeAtoms.restrictScalarsHomologyIso (n : ℕ) :
    HomologicalComplex.homologyFunctor (ModuleCat.{v} ℂ) (ComplexShape.down ℕ) n ⋙
        ModuleCat.restrictScalars (Int.castRingHom ℂ) ≅
      (ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
          (ComplexShape.down ℕ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{v} ℤ) (ComplexShape.down ℕ) n :=
  (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ)))
      (ComplexShape.down ℕ) n |>.symm

/-- Restriction of scalars along `Int.castRingHom ℂ` commutes with homology, via
`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`. For every `n : ℕ`:
* for every chain complex `C` of `ℂ`-modules (in any universe `v`), the component of
  the symmetric canonical comparison at `C`, an isomorphism
  `restrictScalars (C.homology n) ≅ (restrictScalars C).homology n` in `ModuleCat ℤ`, is the inverse
  of the canonical comparison `ShortComplex.mapHomologyIso` at `C.sc n`;
* it is compatible with the chain maps of `C`: for every chain map `φ : C ⟶ D`, restricting the
  induced map on homology and then applying the isomorphism at `D` equals applying the isomorphism
  at `C` and then taking the homology of the restricted chain map;
* at singular chain complexes in `TopCat.{0}`, it is natural for every continuous map `g : X ⟶ Y`;
  the same square commutes for the induced chain map `C_*(X; ℂ) ⟶ C_*(Y; ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.restrict_scalars_homology_iso"]
theorem HodgeAtoms.restrictScalars_homology_iso (n : ℕ) :
    (∀ C : ChainComplex (ModuleCat.{v} ℂ) ℕ,
      ((Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
          (ComplexShape.down ℕ) n).symm.app C :
          (ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (C.homology n) ≅
            (((ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj C).homology n) =
        ((C.sc n).mapHomologyIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))).symm) ∧
    (∀ {C D : ChainComplex (ModuleCat.{v} ℂ) ℕ} (φ : C ⟶ D),
      (ModuleCat.restrictScalars (Int.castRingHom ℂ)).map (HomologicalComplex.homologyMap φ n) ≫
          (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
            (ComplexShape.down ℕ) n).symm.hom.app D =
        (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
            (ComplexShape.down ℕ) n).symm.hom.app C ≫
          HomologicalComplex.homologyMap
            (((ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
              (ComplexShape.down ℕ)).map φ) n) ∧
    (∀ X : TopCat.{0},
      ((Functor.isoWhiskerLeft
          ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
            (ModuleCat.of ℂ ℂ))
          (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
            (ComplexShape.down ℕ) n).symm).app X :
          (ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj
              (AlgebraicTopology.Singular.Homology ℂ X n) ≅
            (((ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj
              (AlgebraicTopology.Singular.SingularChainComplex ℂ X)).homology n) =
        (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
            (ComplexShape.down ℕ) n).symm.app
          (AlgebraicTopology.Singular.SingularChainComplex ℂ X)) ∧
    (∀ {X Y : TopCat.{0}} (g : X ⟶ Y),
      (ModuleCat.restrictScalars (Int.castRingHom ℂ)).map
          (HomologicalComplex.homologyMap
            (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
              (ModuleCat.of ℂ ℂ)).map g) n) ≫
          (Functor.isoWhiskerLeft
            ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
              (ModuleCat.of ℂ ℂ))
            (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
              (ComplexShape.down ℕ) n).symm).hom.app Y =
        (Functor.isoWhiskerLeft
            ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
              (ModuleCat.of ℂ ℂ))
            (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
              (ComplexShape.down ℕ) n).symm).hom.app X ≫
          HomologicalComplex.homologyMap
            (((ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
              (ComplexShape.down ℕ)).map
              (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
                (ModuleCat.of ℂ ℂ)).map g)) n) :=
  ⟨fun C => by
      have h :
          (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
            (ComplexShape.down ℕ) n).app C = (C.sc n).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom ℂ)) := by
        apply Iso.ext
        exact (ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplexCompHomologyFunctorIso_hom_app
          (ComplexShape.down ℕ) n C
      exact congrArg Iso.symm h,
    fun φ => (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
      (ComplexShape.down ℕ) n).symm.hom.naturality φ,
    fun _ => rfl,
    fun g => (Functor.isoWhiskerLeft
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℂ)).obj
        (ModuleCat.of ℂ ℂ))
      (Functor.mapHomologicalComplexCompHomologyFunctorIso (ModuleCat.restrictScalars (Int.castRingHom ℂ))
        (ComplexShape.down ℕ) n).symm).hom.naturality g⟩

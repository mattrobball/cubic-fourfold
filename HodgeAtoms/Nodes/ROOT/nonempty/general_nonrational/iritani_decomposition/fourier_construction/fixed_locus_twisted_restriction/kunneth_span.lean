module
public import TauCeti.AlgebraicTopology.Cohomology.Kunneth
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Category.ModuleCat.EpiMono

public noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology HomologicalComplex
namespace HodgeAtoms
attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
set_option quotPrecheck false
local notation "R" => 𝟙_ (ModuleCat.{0} ℂ)

/-- The homogeneous cup products pulled from the two projections span
cohomology of the product. The coefficient change in Künneth is the left unitor. -/
theorem bigJFixed_kunneth_span (X Y : TopCat.{0}) (n : ℕ)
    (hX : ∀ p ≤ n, Module.Finite ℂ (((singularHomologyFunctor (ModuleCat.{0} ℂ) p).obj R).obj X))
    (P : Submodule ℂ ((X ⊗ Y).singularCohomology R ℂ R n : Type))
    (h : ∀ p q (e : p + q = n) (a : X.singularCohomology R ℂ R p)
      (b : Y.singularCohomology R ℂ R q),
      (X ⊗ Y).singularCup ℂ (λ_ R).inv (λ_ R).hom p q n e
        (TopCat.singularCohomologyMap (fst X Y) p a)
        (TopCat.singularCohomologyMap (snd X Y) q b) ∈ P) :
    ∀ x, x ∈ P := by
  let T := (X ⊗ Y).singularCohomology R ℂ R n
  let u : (X ⊗ Y).singularCohomology (R ⊗ R) ℂ R n ⟶ T :=
    homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor ℂ R).map
      (((SSet.chainComplexFunctor (ModuleCat ℂ)).map (λ_ R).inv).app (TopCat.toSSet.obj (X ⊗ Y))).op) n
  have hu : IsIso u := by
    unfold u
    apply (quasiIsoAt_iff_isIso_homologyMap _ _).mp
    infer_instance
  let K := TopCat.singularCohomologyKunneth X Y R R ℂ (λ_ R).hom n
  have hK : IsIso K := TopCat.isIso_singularCohomologyKunneth X Y n hX
  let f : T ⟶ ModuleCat.of ℂ (_ ⧸ P) := ModuleCat.ofHom P.mkQ
  have hf : f = 0 := by
    apply (cancel_epi (K ≫ u)).mp
    rw [comp_zero]
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q e =>
      ModuleCat.MonoidalCategory.tensor_ext fun a b => ?_
    rw [Category.assoc, comp_zero]
    refine (congrArg (fun v => f (u v))
      (TopCat.singularCohomologyKunneth_ιTensorObj_tmul X Y («R» := R) (S := R)
        (k := ℂ) (λ_ R).hom p q n e a b)).trans ?_
    have hh := h p q e a b
    rw [TauCeti.singularCup_fst_snd_eq_homologyMap_singularCross] at hh
    exact (Submodule.Quotient.mk_eq_zero P).mpr hh
  intro x
  exact (Submodule.Quotient.mk_eq_zero P).mp (ConcreteCategory.congr_hom hf x)
end HodgeAtoms

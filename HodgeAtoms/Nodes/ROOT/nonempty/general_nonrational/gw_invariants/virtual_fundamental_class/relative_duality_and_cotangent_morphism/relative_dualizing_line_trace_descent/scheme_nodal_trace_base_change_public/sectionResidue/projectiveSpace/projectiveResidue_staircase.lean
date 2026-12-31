module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.strictCechStaircase

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.projectiveResidue_coordinateFractions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.projectiveResidue_localHomotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.koszulCechCochains

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))


open CategoryTheory.Limits TauCeti.CategoryTheory
open AlgebraicGeometry.Scheme.Modules (pushforward pullbackObjUnitIso pullbackPushforwardAdjunction)
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n
local notation "O[" X "]" => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "pc[" x "]" =>
  (@Ideal.primeCompl _ _ (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x))
    (ProjectiveSpectrum.isPrime x))

/-- For the ordered coordinate equations on the full standard chart, a chain representative of the Koszul map into an injective resolution, precomposed with the ordinary unit, admits the signed staircase to the cochain with value the reciprocal coordinate product. -/
theorem projectiveResidue_staircase {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (ρ : R[σ].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R M), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))))
    (j : ULift.{u} (Fin (n + 1)))
    (hj : ∀ z, σ z ∈ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j)))
    (A : CommRingCat.{u}) (g : Fin n → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
      (k : V[A, g] ⟶ Spec (CommRingCat.of R)) (sq : IsPullback k quot[A, g] σ a)
      (t : (Scheme.Modules.pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A A))
    (hk : IsIso k)
    (hg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g))
    (ht : IsFrameOfSection a t ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g)))
    (hρ : IsKoszulTraceDegreeZero σ _ _ (by omega) ρ g a k sq (structureSheafFrame k) t)
    (hcoord : 
        let H := homogeneousSubmodule R M
        let x (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b (ULift.up i))
        let hx (i : Fin (n + 1)) : x i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
        let y (i : Fin n) := (Proj.awayToSection H (x j.down))
          (HomogeneousLocalization.Away.mk H (hx j.down) 1 (x (j.down.succAbove i)) (by simpa using hx _))
        a ''ᵁ ⊤ = Proj.basicOpen H (x j.down) ∧ ∀ i, HEq (affineChartSection a (g i)) (y i))
    (I : CochainComplex (Proj (homogeneousSubmodule R M)).Modules ℤ) (e : (K[(Proj (homogeneousSubmodule R M)), -(n : ℤ)]).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ⟶ I)
    (he : QuasiIso e)
    (φ : (K[(Proj (homogeneousSubmodule R M)), 0]).obj ((pushforward σ).obj O[(Spec (CommRingCat.of R))]) ⟶ I)
    (hi : ∀ i, Injective (I.X i)) (hb : ∀ i, i < -(n : ℤ) → IsZero (I.X i))
    (hφ : DerivedCategory.Q.map φ = DerivedCategory.Q.map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward σ)
          (ComplexShape.up ℤ) 0).app O[(Spec (CommRingCat.of R))]).inv) ≫
        (Scheme.Modules.rightDerivedPushforwardUnit σ).app ((K[(Spec (CommRingCat.of R)), 0]).obj O[(Spec (CommRingCat.of R))]) ≫ ρ ≫ DerivedCategory.Q.map e) :
    let A := homogeneousSubmodule R M
    let U (i : ULift.{u} (Fin (n + 1))) := Proj.basicOpen A (SymmetricAlgebra.ι R M (b i))
    let F := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let P := ((SheafOfModules.toSheaf (Proj A).ringCatSheaf).obj F).obj
    let K := (strictMonoCechComplexFunctor U).obj P
    ∀ (z : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ K.X n),
      (∀ a : {a : Fin (n + 1) → ULift.{u} (Fin (n + 1)) // StrictMono a},
        ∀ x : (∏ᶜ fun j ↦ U (a.val j) : (Proj A).Opens),
        ∀ hx : (∏ i, SymmetricAlgebra.ι R M (b i)) ∈ pc[x.1],
        ((show Γ(F, ∏ᶜ fun j ↦ U (a.val j)) from
            (strictMonoCechComplexπ U P a) (z (ULift.up 1))).val x : Localization pc[x.1]) =
          Localization.mk 1 (⟨_, hx⟩ : pc[x.1])) →
      strictCechStaircase U e ((K[(Proj (homogeneousSubmodule R M)), 0]).map ((pullbackPushforwardAdjunction σ).homEquiv _ _ (pullbackObjUnitIso σ).hom) ≫ φ) z := by
  intro H U F B C z hz
  obtain ⟨hv, hd, hy, ht'⟩ :=
    projectiveResidue_coordinateFractions n b σ hσ j hj A g a k sq hk hcoord z hz
  have hlocal := projectiveResidue_localHomotopy n b σ hσ ρ A g a k sq t hk hg ht hρ I e he φ hi hb hφ
  exact koszulCechCochains (T := F) σ U j (a ''ᵁ ⊤) (fun i => affineChartSection a (g i)) _ e φ z hv hd hy ht' hlocal

end HodgeAtoms

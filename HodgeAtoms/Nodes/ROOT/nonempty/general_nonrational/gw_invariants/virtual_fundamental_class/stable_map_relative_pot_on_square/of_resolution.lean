module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.etale_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_composite_test_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

/-! # The relative data of a family of maps from a two-term resolution

`M` is a stack over `S` with a family of curves pulled back from `C ⟶ B` and a map from the total space
to a smooth `S`-scheme `Y`. Once the obstruction complex has a two-term resolution by finite locally
free modules on `M` and satisfies the conditions on `H⁰` and `H⁻¹`, all the data of a relative perfect
obstruction theory exist, for every choice of atlases. -/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

/-- On a Cartesian square of a flat family of curves with a map to a smooth scheme, the obstruction
complex satisfies all the conditions on the square, except those on its low-degree cohomology, as soon
as it has perfect amplitude. -/
theorem stableMapObstructionComplexWith_of_cartesian
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y] {M U B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (ρ : StackInGroupoids.Hom U C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hcart : ∀ Z : Scheme.{0},
      (squareComparison fib[π,⟨op Z⟩] fib[ρ,⟨op Z⟩] fib[p,⟨op Z⟩] fib[q,⟨op Z⟩]
        cell[e,⟨op Z⟩]).IsEquivalence)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S)) (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π) (htr : IsNormalizedSchemeTraceFamily tr)
    (s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hperf : PerfectAmplitudeComplex M hM (relativeMapObstructionComplex F π (SDM Y) hU hM
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM S) (SDM Y)).structureMap).1)) :
    StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
      (fun condition => ∀ a a' aS, condition a a' aS) (fun _ _ _ _ => True) := by
  have hd := cotangentMorphismDescentOnSquare_of_cartesian y hM hU hB hC p q π ρ e hq hcart
    (SDM Y) (SDM S) hρ h F eF system hc htr s
  have h1 := (cotangentMorphismDescentOnSquare_iff y p q π ρ e hM hU hB hC (SDM Y) (SDM S) hρ h F eF
    system hc).mp hd
  have hiso := EtaleSingleDualComparison.nonempty_iso_relativeMapObstructionComplex _ _ _ _ _ _ _ _
    h1.1
  exact (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF system hc _ _).mpr
    ⟨hd, hiso, hiso.elim fun i => perfectAmplitudeComplex_of_iso i.symm hperf, fun a a' aS =>
      h1.2.elim fun hbc h2 => h2.elim fun hproj _ => ⟨hbc a a', hproj a, trivial⟩⟩

/-- The conditions on the square, with extra conditions, exhibit a presentation `I`, an object `E` and a
morphism `φ` as the ones of the square at the chosen atlases. -/
theorem exists_stableMapObstructionComplexWith_eq
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y] {M U B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (ρ : StackInGroupoids.Hom U C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S)) (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    {extra : SmoothAtlas B.toSchPseudofunctor → ∀ (I : RelativeDmCotangentPresentation p)
        (E : Der[M]), (E ⟶ I.cotangentObject hM hB) → Prop}
    (hObs : StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
      (fun condition => ∀ a a' aS, condition a a' aS) extra)
    (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor) :
    ∃ (I : RelativeDmCotangentPresentation p) (E : Der[M]) (φ : E ⟶ I.cotangentObject hM hB),
      extra a I E φ ∧
      Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y) hU hM
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
          (SDM S) (SDM Y)).structureMap).1) ∧
      StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
        (fun condition => condition a a' aS)
        (fun _ I' E' φ' => (⟨I', E', φ'⟩ : Σ (I : RelativeDmCotangentPresentation p) (E : Der[M]),
          E ⟶ I.cotangentObject hM hB) = ⟨I, E, φ⟩) := by
  have h1 := (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF system hc
    (fun condition => ∀ a a' aS, condition a a' aS) _).mp hObs
  exact (h1.2.2.2 a a' aS).elim fun hbc h2 => h2.elim fun hproj hEx =>
    ⟨_, _, _, hEx, h1.2.1, (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF
      system hc (fun condition => condition a a' aS) _).mpr
        ⟨h1.1, h1.2.1, h1.2.2.1, hbc, hproj, rfl⟩⟩

/-- At one choice of atlases the extra condition on the square may be replaced by a weaker one. -/
theorem stableMapObstructionComplexWith_mono
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y] {M U B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (ρ : StackInGroupoids.Hom U C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S)) (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    {a : SmoothAtlas B.toSchPseudofunctor} {a' : SmoothAtlas C.toSchPseudofunctor}
    {aS : SmoothAtlas (schemeStack S).toSchPseudofunctor}
    {extra extra' : SmoothAtlas B.toSchPseudofunctor → ∀ (I : RelativeDmCotangentPresentation p)
        (E : Der[M]), (E ⟶ I.cotangentObject hM hB) → Prop}
    (hImp : ∀ I E φ, extra a I E φ → extra' a I E φ)
    (hObs : StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
      (fun condition => condition a a' aS) extra) :
    StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
      (fun condition => condition a a' aS) extra' := by
  have h1 := (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF system hc
    (fun condition => condition a a' aS) _).mp hObs
  exact h1.2.2.2.elim fun hbc h2 => h2.elim fun hproj hEx =>
    (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF
      system hc (fun condition => condition a a' aS) _).mpr
        ⟨h1.1, h1.2.1, h1.2.2.1, hbc, hproj, hImp _ _ _ hEx⟩

/-- A two-term resolution of an object with a map to the cotangent object which satisfies the
conditions on `H⁰` and `H⁻¹` is an obstruction theory; its presentation, resolution and morphism are the
given ones, so it has every property `Good` which these have. -/
theorem exists_relativePerfectObstructionTheory_of_resolution {M B : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B)
    (Good : ∀ (I : RelativeDmCotangentPresentation p) (R : CochainComplex (Modules M) ℤ),
      (DerivedCategory.Q.obj R ⟶ I.cotangentObject hM hB) → Prop)
    (R : CochainComplex (Modules M) ℤ) (hge : R.IsStrictlyGE (-1)) (hle : R.IsStrictlyLE 0)
    (hR : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) (R.X n))
    (I : RelativeDmCotangentPresentation p) (E : Der[M]) (e : DerivedCategory.Q.obj R ≅ E)
    (φ : E ⟶ I.cotangentObject hM hB) (hgood : Good I R (e.hom ≫ φ))
    (h0 : IsIso ((DerivedCategory.homologyFunctor (Modules M) 0).map φ))
    (h1 : Epi ((DerivedCategory.homologyFunctor (Modules M) (-1)).map φ)) :
    ∃ pot : RelativePerfectObstructionTheory p hM hB,
      Good pot.presentation pot.resolution pot.morphism ∧
      ∃ (hPres : pot.presentation = I) (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
        eE.hom ≫ φ = pot.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres) := by
  refine ⟨{ presentation := I
            resolution := R
            boundedBelow := hge
            boundedAbove := hle
            finiteLocallyFreeMinusOne := hR _ (Or.inl rfl)
            finiteLocallyFreeZero := hR _ (Or.inr rfl)
            morphism := e.hom ≫ φ
            isoH0 := by rw [Functor.map_comp]; infer_instance
            epiHMinus1 := by rw [Functor.map_comp]; infer_instance }, hgood, rfl, e, ?_⟩
  simp

/-- The conditions on the square, with those on `H⁰` and `H⁻¹`, and a two-term resolution of the
obstruction complex give for every choice of atlases an obstruction theory whose morphism is the one of
the square. The resolution `R`, with its isomorphism to the object `E` of the square, is supplied by
`hres`, which may use that `(I, E, φ)` is the presentation, object and morphism of the square; the
property `Good` of the resulting arrow is kept. -/
theorem exists_relativePOT_on_square_of_resolution
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y] {M U B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (ρ : StackInGroupoids.Hom U C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S)) (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (hObs : StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
      (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Modules M) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Modules M) (-1)).map φ)))
    (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (Good : ∀ (I : RelativeDmCotangentPresentation p) (R : CochainComplex (Modules M) ℤ),
      (DerivedCategory.Q.obj R ⟶ I.cotangentObject hM hB) → Prop)
    (hres : ∀ (I : RelativeDmCotangentPresentation p) (E : Der[M]) (φ : E ⟶ I.cotangentObject hM hB),
      Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y) hU hM
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
          (SDM S) (SDM Y)).structureMap).1) →
      StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
        (fun condition => condition a a' aS)
        (fun _ I' E' φ' => (⟨I', E', φ'⟩ : Σ (I : RelativeDmCotangentPresentation p) (E : Der[M]),
          E ⟶ I.cotangentObject hM hB) = ⟨I, E, φ⟩) →
      ∃ (R : CochainComplex (Modules M) ℤ) (_ : R.IsStrictlyGE (-1)) (_ : R.IsStrictlyLE 0)
        (_ : ∀ n : ℤ, n = -1 ∨ n = 0 →
          SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) (R.X n))
        (i : DerivedCategory.Q.obj R ≅ E), Good I R (i.hom ≫ φ)) :
    ∃ pot : RelativePerfectObstructionTheory p hM hB,
      Good pot.presentation pot.resolution pot.morphism ∧
      StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
        (fun condition => condition a a' aS)
        (fun _ I E φ => ∃ (hPres : pot.presentation = I)
          (eE : DerivedCategory.Q.obj pot.resolution ≅ E), eE.hom ≫ φ = pot.morphism ≫
            eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres)) := by
  obtain ⟨I, E, φ, hx, hE, hself⟩ := exists_stableMapObstructionComplexWith_eq y p q π ρ e hM hU hB hC
    hρ h F eF system hc hObs a a' aS
  obtain ⟨R, hge, hle, hR, i, hgood⟩ := hres I E φ hE hself
  obtain ⟨pot, hpot, hpres⟩ := exists_relativePerfectObstructionTheory_of_resolution p hM hB Good R hge
    hle hR I E i φ hgood hx.1 hx.2
  refine ⟨pot, hpot, stableMapObstructionComplexWith_mono y p q π ρ e hM hU hB hC hρ h F eF system hc
    (fun I' E' φ' heq => ?_) hself⟩
  cases heq
  exact hpres

/-- All the data of a relative perfect obstruction theory for a family of maps to a smooth scheme over
`S`, with prescribed atlases and prescribed two-term resolution. The square is the fibre product of
the map `p : M ⟶ B` and a flat family of curves `q : C ⟶ B` over a smooth algebraic stack `B`. -/
theorem exists_stableMapRelativePOTData_of_resolution
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y] (d : ℤ) (moduli : StackOver S)
    {B C : StackInGroupoids.{0}} (b : StackInGroupoids.Hom B (schemeStack S))
    (hd : SmoothAlgebraicStackOfDimension (⟨B, b⟩ : StackOver S) d)
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (hp : p.vcomp b = moduli.toBase)
    (hM : IsDeligneMumford moduli.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack moduli)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack moduli)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hdiag : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) C))
    (h : StackInGroupoids.Hom C (schemeStack S)) (hq : q.vcomp b = h)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (eF : Cell(twoFibreProductStack p q, schemeStack S; F.vcomp (schemeStackMap y),
      (TauCeti.Stack.twoFiberProduct.snd p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) C).vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (htr : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q) (S := moduli.X)
      (TauCeti.Stack.twoFiberProduct.fst p q))
    (target : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y) → Prop) (hF : target h F)
    (hObs : StableMapObstructionComplexWith (U := twoFibreProductStack p q) y p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q) hM hU hB hC hρ h F eF system hc
      (fun condition => ∀ a a' aS, condition a a' aS)
      (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Modules moduli.X) 0).map φ) ∧
        Epi ((DerivedCategory.homologyFunctor (Modules moduli.X) (-1)).map φ)))
    (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (Good : ∀ (I : RelativeDmCotangentPresentation p) (R : CochainComplex (Modules moduli.X) ℤ),
      (DerivedCategory.Q.obj R ⟶ I.cotangentObject hM hB) → Prop)
    (hres : ∀ (I : RelativeDmCotangentPresentation p) (E : Der[moduli.X])
      (φ : E ⟶ I.cotangentObject hM hB),
      Nonempty (E ≅ relativeMapObstructionComplex F
        (TauCeti.Stack.twoFiberProduct.fst p q : StackInGroupoids.Hom (twoFibreProductStack p q)
          moduli.X) (SDM Y) hU hM
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
          (SDM S) (SDM Y)).structureMap).1) →
      StableMapObstructionComplexWith (U := twoFibreProductStack p q) y p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q) hM hU hB hC hρ h F eF system hc
        (fun condition => condition a a' aS)
        (fun _ I' E' φ' => (⟨I', E', φ'⟩ : Σ (I : RelativeDmCotangentPresentation p)
          (E : Der[moduli.X]), E ⟶ I.cotangentObject hM hB) = ⟨I, E, φ⟩) →
      ∃ (R : CochainComplex (Modules moduli.X) ℤ) (_ : R.IsStrictlyGE (-1)) (_ : R.IsStrictlyLE 0)
        (_ : ∀ n : ℤ, n = -1 ∨ n = 0 →
          SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[moduli.X])) (R.X n))
        (i : DerivedCategory.Q.obj R ≅ E), Good I R (i.hom ≫ φ)) :
    ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q) y d moduli p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q) target,
      D.b = b ∧ D.F = F ∧ D.a = a ∧ D.a' = a' ∧ D.aS = aS ∧
        Good D.pot.presentation D.pot.resolution D.pot.morphism := by
  have hpot := exists_relativePOT_on_square_of_resolution y p q _ _ (twoFibreProductComm p q) hM hU
    hB hC hρ h F eF system hc hObs a a' aS Good hres
  exact hpot.elim fun pot hw => ⟨{
    hM := hM, hSep := hSep, hFT := hFT
    hU := hU, hB := hB, hC := hC, h := h, b := b, F := F, eF := eF, hp := hdiag, hρ := hρ
    tr := tr, system := system, hc := hc, hB_dim := hd
    pOver := Over.homMk p hp, hpOver := rfl
    a := a, a' := a', aS := aS, pot := pot
    valid := ⟨hF, ⟨eqToIso hq⟩, ⟨eqToIso hp⟩, htr,
      nodalTraceCompositeTestCompatibility _ p hU hM hB hc system, hw.2⟩ },
    rfl, rfl, rfl, rfl, rfl, hw.1⟩

end HodgeAtoms.Stack

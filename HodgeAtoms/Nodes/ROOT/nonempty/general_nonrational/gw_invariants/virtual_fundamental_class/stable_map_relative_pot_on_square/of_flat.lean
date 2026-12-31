module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.base_change
import HodgeAtoms.Nodes.«def».stack_layer.has_separated_unramified_diagonal.of_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square.of_resolution

/-! # The relative data of a flat family of maps on a separated stack

`M` is a separated Deligne–Mumford stack of finite type over `S` with a family of curves pulled back
from a flat family `C ⟶ B` over a smooth algebraic stack, and with a map from the total space to a
smooth `S`-scheme `Y`. -/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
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

/-- Let `M` be a separated Deligne–Mumford stack of finite type over a complex scheme `S`, with a map to
a smooth algebraic stack `B` over `S`, let `C ⟶ B` be flat, and let `F` map the pulled back family to a
smooth `S`-scheme. Assume that the obstruction morphism of the family can be chosen to be an
isomorphism on `H⁰` and an epimorphism on `H⁻¹` as soon as it exists. Then a two-term resolution of the
obstruction complex gives all the data of a relative perfect obstruction theory. -/
theorem exists_stableMapRelativePOTData_of_flat
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y] (g : S ⟶ Spec (CommRingCat.of ℂ)) (d : ℤ)
    (moduli : StackOver S)
    {B C : StackInGroupoids.{0}} (b : StackInGroupoids.Hom B (schemeStack S))
    (hd : SmoothAlgebraicStackOfDimension (⟨B, b⟩ : StackOver S) d)
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (hp : p.vcomp b = moduli.toBase)
    (hM : IsSeparatedDMFiniteType moduli)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) q)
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
    (hlow : StableMapObstructionComplexWith (U := twoFibreProductStack p q) y p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q) hM.1 hU hB hC hρ h F eF system hc
        (fun condition => ∀ a a' aS, condition a a' aS)
        (fun _ _ _ _ => True) →
      StableMapObstructionComplexWith (U := twoFibreProductStack p q) y p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q) hM.1 hU hB hC hρ h F eF system hc
        (fun condition => ∀ a a' aS, condition a a' aS)
        (fun _ _ _ φ => IsIso ((DerivedCategory.homologyFunctor (Modules moduli.X) 0).map φ) ∧
          Epi ((DerivedCategory.homologyFunctor (Modules moduli.X) (-1)).map φ)))
    (R₀ : CochainComplex (Modules moduli.X) ℤ) (hge : R₀.IsStrictlyGE (-1)) (hle : R₀.IsStrictlyLE 0)
    (hR : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[moduli.X])) (R₀.X n))
    (eR : Nonempty (DerivedCategory.Q.obj R₀ ≅ relativeMapObstructionComplex F
      (TauCeti.Stack.twoFiberProduct.fst p q : StackInGroupoids.Hom (twoFibreProductStack p q)
        moduli.X) (SDM Y) hU hM.1
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
        (SDM S) (SDM Y)).structureMap).1))
    (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (Good : ∀ (I : RelativeDmCotangentPresentation p) (R : CochainComplex (Modules moduli.X) ℤ),
      (DerivedCategory.Q.obj R ⟶ I.cotangentObject hM.1 hB) → Prop)
    (hres : ∀ (I : RelativeDmCotangentPresentation p) (E : Der[moduli.X])
      (φ : E ⟶ I.cotangentObject hM.1 hB),
      Nonempty (E ≅ relativeMapObstructionComplex F
        (TauCeti.Stack.twoFiberProduct.fst p q : StackInGroupoids.Hom (twoFibreProductStack p q)
          moduli.X) (SDM Y) hU hM.1
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
          (SDM S) (SDM Y)).structureMap).1) →
      StableMapObstructionComplexWith (U := twoFibreProductStack p q) y p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q) hM.1 hU hB hC hρ h F eF system hc
        (fun condition => condition a a' aS)
        (fun _ I' E' φ' => (⟨I', E', φ'⟩ : Σ (I : RelativeDmCotangentPresentation p)
          (E : Der[moduli.X]), E ⟶ I.cotangentObject hM.1 hB) = ⟨I, E, φ⟩) →
      ∃ (R : CochainComplex (Modules moduli.X) ℤ) (_ : R.IsStrictlyGE (-1)) (_ : R.IsStrictlyLE 0)
        (_ : ∀ n : ℤ, n = -1 ∨ n = 0 →
          SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[moduli.X])) (R.X n))
        (i : DerivedCategory.Q.obj R ≅ E), Good I R (i.hom ≫ φ)) :
    ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q) y d moduli p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q) target,
      D.b = b ∧ D.F = F ∧ D.a = a ∧ D.a' = a' ∧ D.aS = aS ∧
        Good D.pot.presentation D.pot.resolution D.pot.morphism := by
  have hdiag : HasSeparatedUnramifiedDiagonal p :=
    hasSeparatedUnramifiedDiagonal_of_base hM.1 hM.2.1 hB p b ⟨eqToIso hp⟩
  have hperf := perfectAmplitudeComplex_of_iso eR.some
    (perfectAmplitudeComplex_of_twoTerm hM.1 R₀ hge hle hR)
  have hTrue := stableMapObstructionComplexWith_of_cartesian y hM.1 hU hB hC p q
    (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
    (twoFibreProductComm p q) hflat (twoFibreProduct_squareComparison_isEquivalence p q) hρ
    h F eF system hc htr (moduli.toBase.vcomp (schemeStackMap g)) hperf
  exact exists_stableMapRelativePOTData_of_resolution y d moduli b hd p q hp hM.1 hM.2.1 hM.2.2 hU
    hB hC hdiag hρ h hq F eF htr system hc target hF (hlow hTrue) a a' aS Good hres

end HodgeAtoms.Stack

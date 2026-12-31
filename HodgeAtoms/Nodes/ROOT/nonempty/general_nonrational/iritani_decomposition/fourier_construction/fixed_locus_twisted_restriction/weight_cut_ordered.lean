module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_weight_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_fibres
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.CategoryTheory.Preadditive.Biproducts

public section
open CategoryTheory.Pretriangulated

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)

open CategoryTheory.Pretriangulated

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "real" => complexAlgebraicSpaceRealization
local notation "Laur" => LaurentPolynomial ℂ

local notation "PB(" a ")" => (ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map a).hom).toRingHom

local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

open CategoryTheory.Pretriangulated

/-- Move the centre of the tower from the last slot to the first
slot in the section normalization. -/
theorem towerRotate {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
    {m : ℕ} (R : Fin m → C) (T : C) :
    Nonempty ((⨁ (Fin.lastCases (motive := fun _ => C) T R)) ≅
      ⨁ (Fin.cons (α := fun _ => C) T R)) := by
  have eq : Fin.lastCases (motive := fun _ => C) T R =
      (Fin.cons (α := fun _ => C) T R) ∘ finRotate (m+1) := by
    rw [← show Fin.snoc (α := fun _ => C) R T =
      (Fin.cons (α := fun _ => C) T R) ∘ finRotate (m+1) from Fin.snoc_eq_cons_rotate R T]
    funext j
    cases j using Fin.lastCases <;> simp
  rw [eq]
  exact ⟨biproduct.reindex _ _⟩

/-- Assemble an ordered weight comparison from the actual normalization,
the two obstruction triangles and the path of node smoothings. -/
theorem weightCutOrdered
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    (g : StackOver.Hom (OnBase G) (OnBase F))
    (q₀ : ℕ)
    (N S : Fin q₀ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (K : (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase G).X) ℤ)
    (R : (Fin 1 →₀ ℤ) → Fin q₀ → DerivedCategory (DifferentialStackModules (OnBase G).X))
    (T : (Fin 1 →₀ ℤ) → DerivedCategory (DifferentialStackModules (OnBase G).X))
    (tower : ∀ i, i ≠ 0 → Nonempty (DerivedCategory.Q.obj (K i) ≅
      ⨁ (Fin.lastCases (motive := fun _ => DerivedCategory (DifferentialStackModules (OnBase G).X)) (T i) (R i))))
    (diagrams :
    let D := DifferentialStackModules (OnBase G).X
    ∀ i : Fin 1 →₀ ℤ, i ≠ 0 →
      ∃ (A₀ A₁ : DerivedCategory D),
        (∀ j, emb j = i → Nonempty ((dmStackDerivedPullback g.left hF.1 hg.1).obj
          ((mkSplitTorusWeightSummandsObjData 1 F hF.1 E desc).summand (Multiplicative.ofAdd j)) ≅ A₀)) ∧
        (i ∉ Set.range emb → IsZero A₀) ∧
        Nonempty (A₁ ≅ ⨁ (Fin.cons (α := fun _ => DerivedCategory D) (T i) (R i))) ∧
        ∃ (NT : DerivedCategory D) (WN : Fin q₀ → DerivedCategory D)
          (P R₀ : Fin q₀ → D) (V W X Y : DerivedCategory D)
          (n : NT ⟶ V) (a : V ⟶ W) (δ : W ⟶ NT⟦(1 : ℤ)⟧)
          (l : A₀ ⟶ W) (t : W ⟶ X) (u : X ⟶ A₀⟦(1 : ℤ)⟧)
          (j : A₁ ⟶ V) (b : V ⟶ Y) (v : Y ⟶ A₁⟦(1 : ℤ)⟧) (d : X ⟶ Y),
          Triangle.mk n a δ ∈ distTriang (DerivedCategory D) ∧
          Triangle.mk l t u ∈ distTriang (DerivedCategory D) ∧
          Triangle.mk j b v ∈ distTriang (DerivedCategory D) ∧
          TrianglePath ((List.ofFn fun k => (DerivedCategory.singleFunctor D 0).obj (R₀ k)).map
            fun O => O⟦(1 : ℤ)⟧) d ∧ a ≫ t ≫ d = b ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor D 0).obj (P j))) ∧
          (∀ j, FLF[P j]) ∧ (∀ j, FLF[R₀ j]) ∧
          (∀ j, Nonempty (EtaleOf (N j i) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (S j i) ≅ (R₀ j).dual))) :
    WeightCut emb F hF E desc G hg g q₀ N S K := by
  constructor
  intro D i hi
  obtain ⟨A₀,A₁,ha,hz,⟨h⟩,NT,WN,P,R₀,V,W,X,Y,n,a,δ,l,t,u,j,b,v,d,
    norm,glued,prod,path,eq,rest⟩ := diagrams i hi
  obtain ⟨e⟩ := tower i hi
  obtain ⟨w⟩ := towerRotate (R i) (T i)
  obtain ⟨M,m,k,o,c,tri,p⟩ := cutPath norm glued prod path eq
  exact ⟨A₀,A₁,ha,hz,⟨h ≪≫ w.symm ≪≫ e.symm⟩,
    Or.inr ⟨NT,WN,P,R₀,M,m,k,o,c,tri,p,rest⟩⟩

end HodgeAtoms.BigJAssembly

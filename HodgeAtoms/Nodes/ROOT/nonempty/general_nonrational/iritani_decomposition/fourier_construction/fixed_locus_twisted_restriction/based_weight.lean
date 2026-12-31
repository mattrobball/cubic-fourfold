module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_select
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_joint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_sum_triangle
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.BigJAssembly

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X

local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

open TauCeti.SheafOfModules
set_option quotPrecheck false in
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)

/-- Moving diagram for one character, in the original arm order after cutting backwards. -/
theorem bigJFixed_based_weight {Q : StackInGroupoids.{0}}
    {n : ℕ} {I : Type*} {U Xc G Pt : D[Q]} (src : Prop)
    (Bi Pi Gi : Fin ((n+1)+1) → D[Q]) (τ : ∀ i, Gi i ⟶ Pi i) (li : ∀ i, Gi i ⟶ Gi i)
    (ψi : ∀ i, complexDual (Bi i) ⟶ Gi i) (pi : ∀ i, Xc ⟶ Gi i)
    (mi : ∀ i, Pi i ⟶ (shiftFunctor D[Q] (1 : ℤ)).obj Xc)
    (pG : Xc ⟶ G) (tG : G ⟶ Pt) (l : G ⟶ G) (ψ : complexDual U ⟶ G)
    (sI : I → ∀ X : D[Q], X ⟶ X) (Lc : Fin (n+1) → I → D[Q]) (res : ∀ i, U ⟶ Bi i)
    (chain : bigJFixed_based_chain src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res)
    (ι₀ : I) (hs : ∀ {X Y : D[Q]} (f : X ⟶ Y), sI ι₀ X ≫ f = f ≫ sI ι₀ Y)
    (hQ : IsDeligneMumford Q)
    {ι : Type*} (r : ι → D[Q] → ℤ) (laws : ∀ x, bigJFixed_amplitude_rank hQ (r x))
    (detect : ∀ A : DifferentialStackModules Q, Vec[Q] A →
      (∀ x, r x ((shiftFunctor D[Q] (1 : ℤ)).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules Q) 0).obj A)) = 0) → IsZero A)
    (tri : ∀ i, Triangle.mk (pi i) (τ i) (mi i) ∈ distTriang D[Q])
    (u : Pt ⟶ Pt) (hu : tG ≫ u = l ≫ tG)
    (vi : ∀ i, Pi i ⟶ Pi i) (hvi : ∀ i, τ i ≫ vi i = li i ≫ τ i)
    (hvm : ∀ i, vi i ≫ mi i = mi i)
    (hH : ∀ i, Epi ((homologyFunctor (DifferentialStackModules Q) 0).map (τ i)))
    (hPt : PerfectAmplitudeComplex Q hQ Pt) (hY : PerfectAmplitudeComplex Q hQ (⨁ Pi))
    (hl : ∀ A ∈ (List.ofFn fun j => Lc j ι₀).reverse, ∃ M : DifferentialStackModules Q,
      Vec[Q] M ∧ Nonempty ((singleFunctor _ (-1)).obj M ≅ A))
    (kc : ℕ) {X : D[Q]} (Pt' : Retract X Pt) (Yi : Fin ((n+1)+1) → D[Q])
    (Ti : ∀ i, Retract (Yi i) (Pi i))
    (hp : bigJFixed_spectral_retract ((fun v : Pt ⟶ Pt => v ≫ v)^[kc] (u - sI ι₀ Pt)) Pt')
    (hti : ∀ i, bigJFixed_spectral_retract
      ((fun v : Pi i ⟶ Pi i => v ≫ v)^[kc] (vi i - sI ι₀ (Pi i))) (Ti i))
    [IsIso (𝟙 (⨁ Pi) - sI ι₀ (⨁ Pi))]
    (hr : ∀ x, r x X = (((List.ofFn fun j => Lc j ι₀).reverse).map (r x)).sum + r x (⨁ Yi))
    {W : D[Q]} {Fi : Fin ((n+1)+1) → D[Q]} (Pw : Retract W U)
    (R : ∀ i, Retract (Fi i) (Bi i)) (s : ∀ i, W ⟶ Fi i)
    (hw : ∀ i, res i ≫ (R i).r = Pw.r ≫ s i)
    (hf : complexDualMap Pw.r ≫ (ψ ≫ tG) ≫ Pt'.r ≫ Pt'.i = complexDualMap Pw.r ≫ (ψ ≫ tG))
    (A₀ : D[Q]) (hit miss : D[Q] → Prop) (ha : hit A₀) (hz : miss A₀)
    (T : D[Q]) (Rarm : Fin (n+1) → D[Q]) (Ei : Fin ((n+1)+1) → D[Q])
    (he₀ : Nonempty (Ei 0 ≅ T)) (he : ∀ j, Nonempty (Ei (Fin.revPerm j).succ ≅ Rarm j))
    (NT : D[Q]) (WN : Fin (n+1) → D[Q]) (Pn R₀ : Fin (n+1) → Mod[Q])
    (N S : Fin (n+1) → StackFiniteLocallyFreeModule Q)
    (hn : Nonempty (NT ≅ ⨁ WN))
    (hwN : ∀ j, Nonempty (WN j ≅ (singleFunctor _ 0).obj (Pn j)))
    (hsL : ∀ j, Nonempty (Lc (Fin.revPerm j) ι₀ ≅ ((singleFunctor _ 0).obj (R₀ j))⟦(1 : ℤ)⟧))
    (hpN : ∀ j, Vec[Q] (Pn j)) (hpS : ∀ j, Vec[Q] (R₀ j))
    (hdN : ∀ j, Nonempty (EtaleOf (N j) ≅ (Pn j).dual))
    (hdS : ∀ j, Nonempty (EtaleOf (S j) ≅ (R₀ j).dual))
    (hNT : ∃ (a : NT ⟶ ⨁ (fun i => complexDual (Fi i))) (δ : complexDual W ⟶ NT⟦(1 : ℤ)⟧),
      Triangle.mk a (biproduct.desc (fun i => complexDualMap (s i))) δ ∈ distTriang D[Q])
    (hA : ∃ (a : A₀ ⟶ complexDual W) (δ : X ⟶ A₀⟦(1 : ℤ)⟧),
      Triangle.mk a (complexDualMap Pw.r ≫ (ψ ≫ tG) ≫ Pt'.r) δ ∈ distTriang D[Q])
    (hE : ∀ i, ∃ (a : Ei i ⟶ complexDual (Fi i)) (δ : Yi i ⟶ (Ei i)⟦(1 : ℤ)⟧),
      Triangle.mk a (complexDualMap (R i).r ≫ (ψi i ≫ τ i) ≫ (Ti i).r) δ ∈ distTriang D[Q]) :
    ∃ A₀ A₁ : D[Q], hit A₀ ∧ miss A₀ ∧
        Nonempty (A₁ ≅ ⨁ (Fin.cons (α := fun _ => D[Q]) T Rarm)) ∧
        ∃ (NT : D[Q]) (WN : Fin (n+1) → D[Q])
          (P R₀ : Fin (n+1) → Mod[Q]) (V W X Y : D[Q])
          (n : NT ⟶ V) (a : V ⟶ W) (δ : W ⟶ NT⟦(1 : ℤ)⟧)
          (l : A₀ ⟶ W) (t : W ⟶ X) (u : X ⟶ A₀⟦(1 : ℤ)⟧)
          (j : A₁ ⟶ V) (b : V ⟶ Y) (v : Y ⟶ A₁⟦(1 : ℤ)⟧) (d : X ⟶ Y),
          Triangle.mk n a δ ∈ distTriang (D[Q]) ∧
          Triangle.mk l t u ∈ distTriang (D[Q]) ∧
          Triangle.mk j b v ∈ distTriang (D[Q]) ∧
          TrianglePath ((List.ofFn fun k => (DerivedCategory.singleFunctor Mod[Q] 0).obj (R₀ k)).map
            fun O => O⟦(1 : ℤ)⟧) d ∧ a ≫ t ≫ d = b ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor Mod[Q] 0).obj (P j))) ∧
          (∀ j, Vec[Q] (P j)) ∧ (∀ j, Vec[Q] (R₀ j)) ∧
          (∀ j, Nonempty (EtaleOf (N j) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (S j) ≅ (R₀ j).dual)) := by
  obtain ⟨d,path,sq⟩ := bigJFixed_weight_select src Bi Pi Gi τ li ψi pi mi pG tG l ψ sI Lc res
    chain ι₀ @hs hQ r laws detect tri u hu vi hvi hvm hH hPt hY hl kc Pt' Yi Ti hp hti hr Pw R s hw hf
  obtain ⟨a,δ,haδ⟩ := hNT
  obtain ⟨c,v,hcv⟩ := hA
  obtain ⟨j,w,hjw⟩ := bigJFixed_weight_sum_triangle
    (fun i => complexDualMap (R i).r ≫ (ψi i ≫ τ i) ≫ (Ti i).r) hE
  refine ⟨A₀, ⨁ Ei, ha, hz, bigJFixed_weight_permute Ei T Rarm he₀ he, NT, WN, Pn, R₀,
    _, _, _, _, a, _, δ, c, _, v, j, _, w, d, haδ, hcv, hjw, ?_, sq, hn, hwN, hpN, hpS, hdN, hdS⟩
  rw [List.map_ofFn]
  exact bigJFixed_weight_path path (bigJFixed_weight_order _ _ hsL)

end HodgeAtoms.Stack

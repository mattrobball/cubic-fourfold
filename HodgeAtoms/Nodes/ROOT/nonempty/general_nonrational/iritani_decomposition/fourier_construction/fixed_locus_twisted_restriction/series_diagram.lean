module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.equivariant_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_nonzero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_smoothing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_law
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_central
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_selected
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data.unit_action_shift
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

local notation "base" => Spec (CommRingCat.of ℂ)
local notation "Rk(" hQ "," x "," M ")" => bigJFixed_point_rank hQ x M
open scoped ZeroObject

/-- The moving diagram for one nonzero character on an actual series of arms: every choice made in
the normalization is hidden, and only the weights of the pieces and the total rank are used. -/
theorem bigJFixed_series_diagram {Q : StackOver base} (hQ : IsDeligneMumford Q.X)
    {n : ℕ} (z : Over.mk (𝟙 base) ⟶ (splitTorusOver base (ULift.{0} (Fin 1))).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial base v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (i : Fin 1 →₀ ℤ) (hi : i ≠ 0) (src : Prop) {H A : D[Q.X]}
    (B : Fin ((n+1)+1) → D[Q.X]) (Z : Fin (n+1) → D[Q.X])
    (D : ∀ k, BigJFixedBasedPiece H (B k)) (F : BigJFixedBasedPiece H A)
    (Cn Bn : Fin (n+1) → StackFiniteLocallyFreeModule Q.X)
    (hc : ∀ j x t, ((Cn j).pullback x).rank t = 1)
    (hb : ∀ j x t, ((Bn j).pullback x).rank t = 1)
    (κ : Fin (n+1) → Fin 1 →₀ ℤ) :
    let σ := fun ι : Fin 1 →₀ ℤ => dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) ι
    let sI := fun (ι : Fin 1 →₀ ℤ) (X : D[Q.X]) => derivedUnitAction (Z := Q.X) (σ ι) X
    let Lc := fun (j : Fin (n+1)) (ι : Fin 1 →₀ ℤ) => ((singleFunctor Mod[Q.X] 0).obj
      (if ι = κ (Fin.revPerm j) then EtaleOf (Cn (Fin.revPerm j)) ⊗ EtaleOf (Bn (Fin.revPerm j))
        else 0))⟦(1 : ℤ)⟧
    ∀ (res : ∀ k, A ⟶ B k)
    (_ : bigJFixed_based_series src B (D 0) (fun j => D j.succ) F sI Lc res)
    {x : A ⟶ A} {d : ∀ k, B k ⟶ B k} {e : ∀ j, Z j ⟶ Z j}
    {b : ∀ j, B 0 ⟶ Z j} {c : ∀ j, B j.succ ⟶ Z j}
    (_ : bigJFixed_equivariant_normalization B Z x d e res b c)
    (_ : ∀ k, Triangle.mk (D k).p (D k).t (D k).m ∈ distTriang D[Q.X])
    (u : F.P ⟶ F.P) (_ : F.t ≫ u = F.l ≫ F.t)
    (vi : ∀ k, (D k).P ⟶ (D k).P) (_ : ∀ k, (D k).t ≫ vi k = (D k).l ≫ (D k).t)
    (_ : ∀ k, vi k ≫ (D k).m = (D k).m) (_ : vi 0 = 𝟙 _)
    (_ : ∀ k, Epi ((homologyFunctor Mod[Q.X] 0).map (D k).t))
    (_ : PerfectAmplitudeComplex Q.X hQ F.P)
    (_ : PerfectAmplitudeComplex Q.X hQ (⨁ fun k => (D k).P))
    {Fi : Fin ((n+1)+1) → D[Q.X]} (Rb : ∀ k, Retract (Fi k) (B k))
    (_ : ∀ k, bigJFixed_spectral_retract (d k - sI i (B k)) (Rb k))
    {Nd : Fin (n+1) → D[Q.X]} (Tn : ∀ j, Retract (Nd j) (Z j))
    (_ : ∀ j, bigJFixed_spectral_retract (e j - sI i (Z j)) (Tn j))
    (N : Fin (n+1) → StackFiniteLocallyFreeModule Q.X) (Pn : Fin (n+1) → Mod[Q.X])
    (_ : ∀ j, Vec[Q.X] (Pn j)) (_ : ∀ j, Nonempty (EtaleOf (N j) ≅ (Pn j).dual))
    (_ : ∀ j, Nonempty (complexDual (Nd (Fin.revPerm j)) ≅ (singleFunctor _ 0).obj (Pn j)))
    {Ya Ea : Fin (n+1) → D[Q.X]} (Ta : ∀ j, Retract (Ya j) (D j.succ).P)
    (_ : ∀ j, bigJFixed_spectral_retract ((fun v : (D j.succ).P ⟶ (D j.succ).P => v ≫ v)^[2]
      (vi j.succ - sI i (D j.succ).P)) (Ta j))
    (_ : ∀ j, ∃ (a : Ea j ⟶ complexDual (Fi j.succ)) (δ : Ya j ⟶ (Ea j)⟦(1 : ℤ)⟧),
      Triangle.mk a (complexDualMap (Rb j.succ).r ≫ ((D j.succ).ψ ≫ (D j.succ).t) ≫ (Ta j).r) δ ∈
        distTriang D[Q.X])
    {X : D[Q.X]} (Pt : Retract X F.P)
    (_ : bigJFixed_spectral_retract ((fun v : F.P ⟶ F.P => v ≫ v)^[2] (u - sI i F.P)) Pt)
    (_ : ∀ y : GeometricPoint Q.X, Rk(hQ,y,X) =
      ((List.ofFn fun j => Lc j i).reverse.map (bigJFixed_point_rank hQ y)).sum +
        Rk(hQ,y,(⨁ (Fin.cons (α := fun _ => D[Q.X]) 0 Ya))))
    (_ : ∃ K : (etaleLocallyPerfect Q.X.toSchPseudofunctor).FullSubcategory,
      Nonempty (A ≅ (etaleDerivedModuleEquivalence Q.X hQ).functor.obj K.obj.obj))
    {Rc R₀ A₀ : D[Q.X]} (Θ : Rc ≅ complexDual A) (Pr : Retract R₀ Rc) (a : Rc ⟶ Rc)
    (_ : bigJFixed_spectral_retract (a - sI i Rc) Pr) (_ : a ≫ Θ.hom = Θ.hom ≫ complexDualMap x)
    (_ : Θ.hom ≫ (F.ψ ≫ F.t) ≫ Pt.r ≫ Pt.i = Pr.r ≫ Pr.i ≫ Θ.hom ≫ (F.ψ ≫ F.t))
    {l : A₀ ⟶ R₀} {δ : X ⟶ A₀⟦(1 : ℤ)⟧}
    (_ : Triangle.mk l (Pr.i ≫ Θ.hom ≫ (F.ψ ≫ F.t) ≫ Pt.r) δ ∈ distTriang D[Q.X])
    (hit miss : D[Q.X] → Prop) (_ : hit A₀) (_ : miss A₀)
    (T : D[Q.X]) (Rarm : Fin (n+1) → D[Q.X]) (_ : Nonempty (complexDual (Fi 0) ≅ T))
    (_ : ∀ j, Nonempty (Ea (Fin.revPerm j) ≅ Rarm j)),
    let S := fun j => if i = κ j then stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_tensor (Cn j) (Bn j)) else stackFiniteLocallyFree_zero Q.X
    ∃ A₀ A₁ : D[Q.X], hit A₀ ∧ miss A₀ ∧
        Nonempty (A₁ ≅ ⨁ (Fin.cons (α := fun _ => D[Q.X]) T Rarm)) ∧
        ∃ (NT : D[Q.X]) (WN : Fin (n+1) → D[Q.X])
          (P R₀ : Fin (n+1) → Mod[Q.X]) (V W X Y : D[Q.X])
          (n : NT ⟶ V) (a : V ⟶ W) (δ : W ⟶ NT⟦(1 : ℤ)⟧)
          (l : A₀ ⟶ W) (t : W ⟶ X) (u : X ⟶ A₀⟦(1 : ℤ)⟧)
          (j : A₁ ⟶ V) (b : V ⟶ Y) (v : Y ⟶ A₁⟦(1 : ℤ)⟧) (d : X ⟶ Y),
          Triangle.mk n a δ ∈ distTriang (D[Q.X]) ∧
          Triangle.mk l t u ∈ distTriang (D[Q.X]) ∧
          Triangle.mk j b v ∈ distTriang (D[Q.X]) ∧
          TrianglePath ((List.ofFn fun k => (DerivedCategory.singleFunctor Mod[Q.X] 0).obj (R₀ k)).map
            fun O => O⟦(1 : ℤ)⟧) d ∧ a ≫ t ≫ d = b ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor Mod[Q.X] 0).obj (P j))) ∧
          (∀ j, Vec[Q.X] (P j)) ∧ (∀ j, Vec[Q.X] (R₀ j)) ∧
          (∀ j, Nonempty (EtaleOf (N j) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (S j) ≅ (R₀ j).dual)) := by
  intro σ sI Lc
  refine @fun res hser x d e b c hnorm tri u hu vi hvi hvm hv0 hH hPt hY Fi Rb hRb Nd Tn hTn
    N Pn hpN hdN hwN Ya Ea Ta hTa hEa X Pt hPt' hr perf Rc R₀ A₀ Θ Pr a hPr hΘ hf l δ htri
    hit miss ha hm T Rarm hT hR => ?_
  have chain := (bigJFixed_based_series_iff ..).mp hser D rfl (fun _ => rfl)
  obtain ⟨W,M,s,hM,hw,hn,hNT⟩ := bigJFixed_series_weight B Z x d e res b c hnorm (sI i)
    (fun f => derivedUnitAction_naturality f) (fun X => derivedUnitAction_shift (σ i) X 1) Rb Tn hRb hTn
  obtain ⟨hpS,hdS,hsL,hl⟩ := bigJFixed_series_smoothing hQ Cn Bn hc hb κ i
  have := bigJFixed_series_nonzero Q z hz (⨁ fun k => (D k).P) i hi
  obtain ⟨T₀,hT₀,hz₀⟩ := bigJFixed_series_central (sI i (D 0).P)
    (bigJFixed_series_nonzero Q z hz (D 0).P i hi) 2
  obtain ⟨hf',hA⟩ := bigJFixed_series_selected hQ perf Θ Pr a x (σ i) hPr hΘ Pt (F.ψ ≫ F.t) hf htri
    M (n+1) hM
  refine bigJFixed_based_weight src B (fun k => (D k).P) (fun k => (D k).G) (fun k => (D k).t)
    (fun k => (D k).l) (fun k => (D k).ψ) (fun k => (D k).p) (fun k => (D k).m)
    F.p F.t F.l F.ψ sI Lc res chain i (fun f => derivedUnitAction_naturality f) hQ
    (bigJFixed_point_rank hQ) (bigJFixed_point_rank_law hQ) (bigJFixed_point_rank_detect hQ)
    tri u hu vi hvi hvm hH hPt hY hl 2 Pt (Fin.cons (α := fun _ => D[Q.X]) 0 Ya)
    (Fin.cons (α := fun k => Retract (Fin.cons (α := fun _ => D[Q.X]) 0 Ya k) (D k).P) T₀ Ta)
    hPt' ?_ hr M Rb s hw hf' A₀ hit miss ha hm T Rarm
    (Fin.cons (α := fun _ => D[Q.X]) (complexDual (Fi 0)) Ea) hT hR _ _ Pn _ N _ hn hwN hsL hpN hpS
    hdN hdS hNT hA ?_
  · refine Fin.cases ?_ hTa
    rw [hv0]
    exact hT₀
  · refine Fin.cases ?_ hEa
    exact hz₀ (complexDualMap (Rb 0).r ≫ ((D 0).ψ ≫ (D 0).t) ≫ T₀.r)

end HodgeAtoms.Stack

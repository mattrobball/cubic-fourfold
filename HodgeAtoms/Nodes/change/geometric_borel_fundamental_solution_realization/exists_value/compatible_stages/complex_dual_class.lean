module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_cap_coefficients
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "H_ℂ[" q "](" X ")" => TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X q
local notation "capℂ" => fun (X : TopCat) (p q n : ℕ) (h : p + q = n) (u : H_ℂ[p](X)) =>
  ModuleCat.Hom.hom (TopCat.singularCap X ℂ (Iso.inv (λ_ (ModuleCat.of ℂ ℂ))) (Iso.hom (λ_ (ModuleCat.of ℂ ℂ))) p q n h u)

/-- A rational dual class on an algebraic base gives a complex dual class on any homeomorphic
oriented model of it, with the same relations for the base and for the total space. -/
theorem exists_complex_dualClass_of_rational (B B' P P' : Over S) (b b' m m' d : ℕ)
    {Z Z' : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [TopologicalSpace Z'] [T2Space Z']
    [CompactSpace Z'] [ChartedSpace (Fin (2 * b) → ℝ) Z] [ChartedSpace (Fin (2 * b') → ℝ) Z']
    (o : TauCeti.HomologicalOrientation Z (Fin (2 * b) → ℝ) (2 * b))
    (o' : TauCeti.HomologicalOrientation Z' (Fin (2 * b') → ℝ) (2 * b'))
    (e : ComplexPoint B ≃ₜ Z) (e' : ComplexPoint B' ≃ₜ Z')
    (i : B ⟶ B') (f : P ⟶ P') (p' : P' ⟶ B') (incl : TopCat.of Z ⟶ TopCat.of Z')
    (hincl : ∀ x, e' (Point.map i x) = incl (e x))
    (fB : Homology ℚ (TopCat.of (ComplexPoint B)) (2 * b)) (fB' : Homology ℚ (TopCat.of (ComplexPoint B')) (2 * b'))
    (fP : Homology ℚ (TopCat.of (ComplexPoint P)) (2 * m)) (fP' : Homology ℚ (TopCat.of (ComplexPoint P')) (2 * m'))
    (ho : homologyMap ℂ (2 * b) (TopCat.ofHom ⟨e, e.continuous⟩) (qToCHomology _ _ fB) =
      coefficientFundamentalClass ℂ (2 * b) Z o)
    (ho' : homologyMap ℂ (2 * b') (TopCat.ofHom ⟨e', e'.continuous⟩) (qToCHomology _ _ fB') =
      coefficientFundamentalClass ℂ (2 * b') Z' o')
    (hb : 2 * d + 2 * b = 2 * b') (hd : 2 * d + 2 * m = 2 * m')
    (w : (TopCat.of (ComplexPoint B')).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * d))
    (hw : ((TopCat.of (ComplexPoint B')).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * d) (2 * b) (2 * b') hb w).hom fB' =
      homologyMap ℚ (2 * b) (TopCat.ofHom (Point.continuousMap i)) fB)
    (hwP : ((TopCat.of (ComplexPoint P')).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * d) (2 * m) (2 * m') hd
          ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap p')) (2 * d)).hom w)).hom fP' =
      homologyMap ℚ (2 * m) (TopCat.ofHom (Point.continuousMap f)) fP) :
    ∃ W : H_ℂ[2 * d](TopCat.of Z'),
      capℂ _ _ _ _ hb W (coefficientFundamentalClass ℂ (2 * b') Z' o') =
        homologyMap ℂ (2 * b) incl (coefficientFundamentalClass ℂ (2 * b) Z o) ∧
      capℂ _ _ _ _ hd (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
          (2 * d)).map (TopCat.ofHom (Point.continuousMap p') ≫
            TopCat.ofHom ⟨e', e'.continuous⟩).op).hom W) (qToCHomology _ _ fP') =
        homologyMap ℂ (2 * m) (TopCat.ofHom (Point.continuousMap f)) (qToCHomology _ _ fP) := by
  classical
  let XB : TopCat := TopCat.of (ComplexPoint B)
  let XB' : TopCat := TopCat.of (ComplexPoint B')
  let XP : TopCat := TopCat.of (ComplexPoint P)
  let XP' : TopCat := TopCat.of (ComplexPoint P')
  let eTop : XB ⟶ TopCat.of Z := TopCat.ofHom ⟨e, e.continuous⟩
  let eTop' : XB' ⟶ TopCat.of Z' := TopCat.ofHom ⟨e', e'.continuous⟩
  let eInv' : TopCat.of Z' ⟶ XB' := TopCat.ofHom ⟨e'.symm, e'.symm.continuous⟩
  let iTop : XB ⟶ XB' := TopCat.ofHom (Point.continuousMap i)
  let fTop : XP ⟶ XP' := TopCat.ofHom (Point.continuousMap f)
  let p'Top : XP' ⟶ XB' := TopCat.ofHom (Point.continuousMap p')
  let w' : H_ℂ[2 * d](XB') := rationalToComplexCohomology XB' (2 * d) w
  let W : H_ℂ[2 * d](TopCat.of Z') :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) eInv' (2 * d)).hom w'
  have hcompInv : eTop' ≫ eInv' = 𝟙 XB' := by
    apply TopCat.ext
    intro x
    change e'.symm (e' x) = x
    exact e'.symm_apply_apply x
  have hcompInv2 : eInv' ≫ eTop' = 𝟙 (TopCat.of Z') := by
    apply TopCat.ext
    intro x
    change e' (e'.symm x) = x
    exact e'.apply_symm_apply x
  have hW_pull :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) eTop' (2 * d)).hom W = w' := by
    have hcomp := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) eTop' eInv' (2 * d)
    rw [hcompInv] at hcomp
    calc
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) eTop' (2 * d)).hom W
          = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) eTop' (2 * d)).hom
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) eInv' (2 * d)).hom w') := rfl
      _ = ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) eInv' (2 * d) ≫
            TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) eTop' (2 * d)).hom) w' := by
              rw [ModuleCat.hom_comp, LinearMap.comp_apply]
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (eTop' ≫ eInv') (2 * d)).hom w' := by
              rw [TopCat.singularCohomologyMap_comp eTop' eInv' (2 * d)]
      _ = w' := by
              rw [hcompInv, TopCat.singularCohomologyMap_id]
              rfl
  have hwQ : ((XB'.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
      (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * d) (2 * b) (2 * b') hb w).hom fB') =
      homologyMap ℚ (2 * b) iTop fB := hw
  have hwPQ : ((XP'.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
      (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * d) (2 * m) (2 * m') hd
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
          (M := ModuleCat.of ℚ ℚ) p'Top (2 * d)).hom w)).hom fP') =
      homologyMap ℚ (2 * m) fTop fP := hwP
  have hoB : homologyMap ℂ (2 * b) eTop (qToCHomology XB (2 * b) fB) =
      coefficientFundamentalClass ℂ (2 * b) Z o := ho
  have hoB' : homologyMap ℂ (2 * b') eTop' (qToCHomology XB' (2 * b') fB') =
      coefficientFundamentalClass ℂ (2 * b') Z' o' := ho'
  have hstepA : capℂ XB' (2 * d) (2 * b) (2 * b') hb w'
      (qToCHomology XB' (2 * b') fB') =
      homologyMap ℂ (2 * b) iTop (qToCHomology XB (2 * b) fB) := by
    have hq := qToCHomology_singularCap XB' (2 * d) (2 * b) (2 * b') hb w fB'
    rw [hwQ, qToCHomology_homologyMap] at hq
    exact hq.symm
  let wP : H_ℂ[2 * d](XP') :=
    rationalToComplexCohomology XP' (2 * d)
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) p'Top (2 * d)).hom w)
  have hpull_rational :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) p'Top (2 * d)).hom w' = wP := by
    exact rationalToComplexCohomology_naturality p'Top (2 * d) w
  have hpullW :
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (p'Top ≫ eTop') (2 * d)).hom W =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) p'Top (2 * d)).hom w' := by
    have hcomp := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) p'Top eTop' (2 * d)
    rw [hcomp, ModuleCat.hom_comp, LinearMap.comp_apply, hW_pull]
  have hstepB : capℂ XP' (2 * d) (2 * m) (2 * m') hd wP
      (qToCHomology XP' (2 * m') fP') =
      homologyMap ℂ (2 * m) fTop (qToCHomology XP (2 * m) fP) := by
    have hq := qToCHomology_singularCap XP' (2 * d) (2 * m) (2 * m') hd
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) p'Top (2 * d)).hom w) fP'
    rw [hwPQ, qToCHomology_homologyMap] at hq
    exact hq.symm
  have hnat := TopCat.singularCap_naturality eTop' ℂ
    (Iso.inv (λ_ (ModuleCat.of ℂ ℂ))) (Iso.hom (λ_ (ModuleCat.of ℂ ℂ)))
    (2 * d) (2 * b) (2 * b') hb W
  have hnat_apply := congrArg
    (fun φ => ModuleCat.Hom.hom φ (qToCHomology XB' (2 * b') fB')) hnat
  have hnat' :
      homologyMap ℂ (2 * b) eTop'
        (capℂ XB' (2 * d) (2 * b) (2 * b') hb
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) eTop' (2 * d)).hom W)
          (qToCHomology XB' (2 * b') fB')) =
      capℂ (TopCat.of Z') (2 * d) (2 * b) (2 * b') hb W
        (homologyMap ℂ (2 * b') eTop' (qToCHomology XB' (2 * b') fB')) := by
    simp only [homologyMap] at hnat_apply ⊢
    exact hnat_apply
  have h1 : homologyMap ℂ (2 * b) eTop'
      (capℂ XB' (2 * d) (2 * b) (2 * b') hb w'
        (qToCHomology XB' (2 * b') fB')) =
      capℂ (TopCat.of Z') (2 * d) (2 * b) (2 * b') hb W
        (coefficientFundamentalClass ℂ (2 * b') Z' o') := by
    rw [hW_pull] at hnat'
    rw [hoB'] at hnat'
    exact hnat'
  have h_i_e : iTop ≫ eTop' = eTop ≫ incl := by
    apply TopCat.ext
    intro x
    change e' (Point.map i x) = incl (e x)
    exact hincl x
  have hgoal1 : capℂ (TopCat.of Z') (2 * d) (2 * b) (2 * b') hb W
      (coefficientFundamentalClass ℂ (2 * b') Z' o') =
      homologyMap ℂ (2 * b) incl (coefficientFundamentalClass ℂ (2 * b) Z o) := by
    rw [← h1, hstepA]
    calc
      homologyMap ℂ (2 * b) eTop'
          (homologyMap ℂ (2 * b) iTop (qToCHomology XB (2 * b) fB))
          = homologyMap ℂ (2 * b) (iTop ≫ eTop') (qToCHomology XB (2 * b) fB) := by
              rw [AlgebraicTopology.Singular.homologyMap_comp ℂ (2 * b) iTop eTop']
              rfl
      _ = homologyMap ℂ (2 * b) (eTop ≫ incl) (qToCHomology XB (2 * b) fB) := by
              rw [h_i_e]
      _ = homologyMap ℂ (2 * b) incl
            (homologyMap ℂ (2 * b) eTop (qToCHomology XB (2 * b) fB)) := by
              rw [AlgebraicTopology.Singular.homologyMap_comp ℂ (2 * b) eTop incl]
              rfl
      _ = homologyMap ℂ (2 * b) incl (coefficientFundamentalClass ℂ (2 * b) Z o) := by
              rw [hoB]
  have hpullW_fun :
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d)).map (p'Top ≫ eTop').op).hom W) = wP := by
    have hmap : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d)).map (p'Top ≫ eTop').op =
        TopCat.singularCohomologyMap (p'Top ≫ eTop') (2 * d) := by
      rw [TauCeti.singularCohomologyFunctor_map]
      rfl
    rw [hmap]
    exact hpullW.trans hpull_rational
  have hgoal2 : capℂ XP' (2 * d) (2 * m) (2 * m') hd
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (2 * d)).map (p'Top ≫ eTop').op).hom W)
      (qToCHomology XP' (2 * m') fP') =
      homologyMap ℂ (2 * m) fTop (qToCHomology XP (2 * m) fP) := by
    rw [hpullW_fun]
    exact hstepB
  exact ⟨W, hgoal1, hgoal2⟩

end HodgeAtoms

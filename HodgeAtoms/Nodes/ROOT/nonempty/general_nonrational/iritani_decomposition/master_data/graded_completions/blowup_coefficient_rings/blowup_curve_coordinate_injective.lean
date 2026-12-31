module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.one_cycle_pairing_picard_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The numerical curve coordinate homomorphism `c : N₁(W) →+ N₁(X) × (Fin 3 → ℤ)` of the
degeneration blowup `W = Bl_{Z × {0}}(X × ℙ¹_K)` is injective. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective"]
theorem blowupCurveCoordinate_injective
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    Function.Injective
      (blowupCurveCoordinateHomomorphism (K := K) R X I r hr hcodim model g).1 := by
  classical
  open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
    HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward in
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  let pr1 := (fst X Pline[S[K]]).left
  have hpr1 : IsProper pr1 := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline[S[K]])]
    infer_instance
  let phiHat := C[X,I].blowUpπ
  have hphiHat : IsProper phiHat := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  have hphiBase : phiHat ≫ XP1.hom = w := rfl
  let c := (blowupCurveCoordinateHomomorphism (K := K) R X I r hr hcodim model g).1
  refine (injective_iff_map_eq_zero c).2 ?_
  intro δ hδ
  induction δ using QuotientAddGroup.induction_on with
  | H z =>
    let zXP : oneCycleGroup XP1.left :=
      ⟨AlgebraicCycle.map phiHat (fun x => Order.height x) (fun y => Order.height y) z.1,
        properCycleMap_support phiHat hphiBase z⟩
    let zX : oneCycleGroup X.left :=
      ⟨AlgebraicCycle.map pr1 (fun x => Order.height x) (fun y => Order.height y) zXP.1,
        properCycleMap_support pr1 (Over.w (fst X Pline[S[K]])) zXP⟩
    have h1 : (QuotientAddGroup.mk zX :
        oneCycleGroup X.left ⧸ (⨅ L : InvertibleSheaf X.left,
          (oneCyclePairing X.hom L).ker)) = 0 := congrArg Prod.fst hδ
    have hzX := (QuotientAddGroup.eq_zero_iff zX).1 h1
    have hInf : oneCyclePairing w
        (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model
          g).toInvertibleSheaf.dual z = 0 := congrFun (congrArg Prod.snd hδ) 0
    have hD : oneCyclePairing w g.deformationCartier.toInvertibleSheaf.dual z = 0 :=
      neg_eq_zero.mp (congrFun (congrArg Prod.snd hδ) 1)
    refine (QuotientAddGroup.eq_zero_iff z).2 (AddSubgroup.mem_iInf.2 fun L => ?_)
    obtain ⟨M, a, b, hL⟩ := degenerationBlowup_picard_generated X I r hr hcodim model g L
    obtain ⟨φ, hφ⟩ := oneCyclePairing_picardHom w
    have hM : oneCyclePairing w
        ((InvertibleSheaf.pullback phiHat).obj ((InvertibleSheaf.pullback pr1).obj M)) z = 0 := by
      rw [← properCyclePairing_projection_formula phiHat hphiBase _ z]
      change oneCyclePairing XP1.hom ((InvertibleSheaf.pullback pr1).obj M) zXP = 0
      rw [← properCyclePairing_projection_formula pr1 (Over.w (fst X Pline[S[K]])) M zXP]
      exact (AddSubgroup.mem_iInf.1 hzX M)
    change oneCyclePairing w L z = 0
    rw [← hφ L, hL, ofMul_mul, ofMul_mul, ofMul_zpow, ofMul_zpow, map_add, map_add, map_zsmul,
      map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      AddMonoidHom.smul_apply, hφ, hφ, hφ, hM, hInf, hD]
    simp

end HodgeAtoms.BlowupCoefficientRings

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusAction
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

section

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]

/-- Scalar multiplication of a nonzero vector by a nonzero complex number is continuous. -/
@[blueprint "nonZeroSubMul_continuous_smul"]
theorem nonZeroSubMul_continuous_smul (n : ℕ) :
    Continuous (fun p : ℂˣ × 𝔼[n] => p.1 • p.2) := by
  have heq : (fun p : ℂˣ × 𝔼[n] => p.1 • p.2) =
      fun p => (⟨(p.1 : ℂ) • p.2.val, smul_ne_zero p.1.ne_zero p.2.2⟩ : 𝔼[n]) :=
    funext fun p => Subtype.ext rfl
  rw [heq]
  exact Continuous.subtype_mk
    ((Units.continuous_val.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd)) _

/-- The stage-`m` Borel model of `Y × ℂˣ` for the product Boolean action is homeomorphic to
`𝔼[m] ×` the stage-`m` model of `Y` for the one-coordinate action: forward sends
`[v, (y, c)]` to `(c⁻¹ • v false, [v true, y])`, backward sends `(w, [u, y])` to
`[fun i => if i then u () else w, (y, 1)]`. -/
@[blueprint "seidel_prod_stage_homeomorph"]
def seidelProdStageHomeomorph (m : ℕ) :
    ↥(torusBorelApproximation Bool (Y × ℂˣ) m) ≃ₜ
      (𝔼[m] × ↥(@torusBorelApproximation Unit Y _ (unitTorusAction Y) m)) where
  toFun := letI := unitTorusAction Y; Quotient.lift
    (fun p : TorusVectors Bool m × (Y × ℂˣ) =>
      (p.2.2⁻¹ • p.1 false, TauCeti.BalancedProduct.mk (Unit → ℂˣ) (fun _ => p.1 true) p.2.1))
    (by
      letI := unitTorusAction Y
      rintro ⟨v, y, c⟩ ⟨v', y', c'⟩ ⟨t, ht⟩
      obtain rfl : t • v' = v := congrArg Prod.fst ht
      obtain ht2 : t • (y', c') = (y, c) := congrArg Prod.snd ht
      apply Prod.ext
      · have hc : c = t false * c' := by
          apply Units.ext
          have hcc := congrArg (fun p => (p.2 : ℂˣ)) ht2
          simp only [Prod.smul_snd, MulAction.compHom_smul_def, Pi.evalMonoidHom_apply,
            smul_eq_mul, Units.val_mul] at hcc
          exact congrArg Units.val hcc.symm
        show c⁻¹ • (t false • v' false) = c'⁻¹ • v' false
        rw [hc, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      · apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
        refine ⟨fun _ => t true, ?_, ?_⟩
        · funext i
          rfl
        · exact congrArg Prod.fst ht2)
  invFun := letI := unitTorusAction Y; fun q => Quotient.lift
    (fun r : TorusVectors Unit m × Y =>
      TauCeti.BalancedProduct.mk (Bool → ℂˣ) (fun i => if i then r.1 () else q.1) (r.2, (1 : ℂˣ)))
    (by
      letI := unitTorusAction Y
      rintro ⟨u, y⟩ ⟨u', y'⟩ ⟨s, hs⟩
      obtain rfl : s • u' = u := congrArg Prod.fst hs
      obtain rfl : s • y' = y := congrArg Prod.snd hs
      apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
      refine ⟨fun i => if i then s () else 1, ?_, ?_⟩
      · funext i
        cases i
        · exact (torusVectors_smul_apply m _ _ false).trans (one_smul ℂˣ q.1)
        · exact (torusVectors_smul_apply m _ _ true).trans
            (torusVectors_smul_apply m s u' ()).symm
      · apply Prod.ext
        · show s () • y' = s () • y'
          rfl
        · show (1 : ℂˣ) • (1 : ℂˣ) = 1
          simp) q.2
  left_inv p := by
    letI := unitTorusAction Y
    induction p using TauCeti.BalancedProduct.ind with
    | h v x =>
      obtain ⟨y, c⟩ := x
      change TauCeti.BalancedProduct.mk (Bool → ℂˣ)
          (fun i => if i then v true else c⁻¹ • v false) (y, (1 : ℂˣ)) =
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) v (y, c)
      apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
      refine ⟨fun i => if i then 1 else c⁻¹, ?_, ?_⟩
      · funext i
        cases i
        · exact torusVectors_smul_apply m _ v false
        · exact (torusVectors_smul_apply m _ v true).trans (one_smul ℂˣ (v true))
      · apply Prod.ext
        · show (1 : ℂˣ) • y = y
          exact one_smul _ _
        · show c⁻¹ • c = 1
          simp [smul_eq_mul]
  right_inv q := by
    letI := unitTorusAction Y
    obtain ⟨w, b⟩ := q
    induction b using TauCeti.BalancedProduct.ind with
    | h u y =>
      change ((1 : ℂˣ)⁻¹ • w, TauCeti.BalancedProduct.mk (Unit → ℂˣ) (fun _ => u ()) y) =
        (w, TauCeti.BalancedProduct.mk (Unit → ℂˣ) u y)
      apply Prod.ext
      · simp
      · have hfun : (fun _ => u ()) = u := funext fun i => by
          cases i
          rfl
        rw [hfun]
        rfl
  continuous_toFun := by
    apply Continuous.quotient_lift
    apply Continuous.prodMk
    · exact (nonZeroSubMul_continuous_smul m).comp
        (Continuous.prodMk (continuous_inv.comp (continuous_snd.comp continuous_snd))
          ((continuous_apply (A := fun _ : Bool => 𝔼[m]) false).comp continuous_fst))
    · exact continuous_quotient_mk'.comp
        ((continuous_pi fun _ => (continuous_apply (A := fun _ : Bool => 𝔼[m]) true).comp
          continuous_fst).prodMk
          (continuous_fst.comp continuous_snd))
  continuous_invFun := by
    letI := unitTorusAction Y
    haveI : LocallyCompactSpace 𝔼[m] := isOpen_compl_singleton.locallyCompactSpace
    apply Topology.IsQuotientMap.continuous_lift_prod_right
      (f := fun q : TorusVectors Unit m × Y => TauCeti.BalancedProduct.mk (Unit → ℂˣ) q.1 q.2)
      isQuotientMap_quotient_mk'
    change Continuous (fun p : 𝔼[m] × (TorusVectors Unit m × Y) =>
      TauCeti.BalancedProduct.mk (Bool → ℂˣ) (fun i : Bool => if i then p.2.1 () else p.1)
        (p.2.2, (1 : ℂˣ)))
    apply continuous_quotient_mk'.comp
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      cases i
      · simpa using continuous_fst
      · exact (continuous_apply ()).comp (continuous_fst.comp continuous_snd)
    · exact (continuous_snd.comp continuous_snd).prodMk continuous_const

/-- The product stage homeomorphism at a represented point. -/
@[blueprint "seidel_prod_stage_homeomorph_mk"]
theorem seidelProdStageHomeomorph_mk (m : ℕ) (v : TorusVectors Bool m) (y : Y) (c : ℂˣ) :
    seidelProdStageHomeomorph Y m (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v (y, c)) =
      (c⁻¹ • v false, @TauCeti.BalancedProduct.mk (TorusVectors Unit m) Y (Unit → ℂˣ) _ _
        (unitTorusAction Y) (fun _ => v true) y) := by
  rfl

end

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The stage-`m` Borel model of the overlap is homeomorphic to the stage-`m` Borel model of
`Y × ℂˣ`, by descending the overlap homeomorphism. -/
@[blueprint "seidel_stage_overlap_prod_homeomorph"]
noncomputable def seidelStageOverlapProdHomeomorph (m : ℕ) :
    ↥(torusBorelApproximation Bool (SeidelOverlap k Y) m) ≃ₜ
      ↥(torusBorelApproximation Bool (Y × ℂˣ) m) where
  toFun := (torusBorelDescend (MonoidHom.id _) (ContinuousMap.id _) (fun t v => by simp)
    ⟨⇑(seidelOverlapHomeomorph k Y), (seidelOverlapHomeomorph k Y).continuous_toFun⟩
    (fun t x => seidelOverlapHomeomorph_equivariant k Y t x)).hom
  invFun := (torusBorelDescend (MonoidHom.id _) (ContinuousMap.id _) (fun t v => by simp)
    ⟨⇑(seidelOverlapHomeomorph k Y).symm, (seidelOverlapHomeomorph k Y).continuous_invFun⟩
    (fun t p => by
      show (seidelOverlapHomeomorph k Y).symm (t • p) = t • (seidelOverlapHomeomorph k Y).symm p
      have h1 := seidelOverlapHomeomorph_equivariant k Y t
        ((seidelOverlapHomeomorph k Y).symm p)
      rw [Homeomorph.apply_symm_apply] at h1
      rw [← h1]
      exact Homeomorph.symm_apply_apply _ _)).hom
  left_inv p := by
    induction p using TauCeti.BalancedProduct.ind with
    | h v x =>
      show (torusBorelDescend (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id _) (fun t v => by simp)
            ⟨⇑(seidelOverlapHomeomorph k Y).symm,
              (seidelOverlapHomeomorph k Y).continuous_invFun⟩
            (fun t p => by
              show (seidelOverlapHomeomorph k Y).symm (t • p) =
                t • (seidelOverlapHomeomorph k Y).symm p
              have h1 := seidelOverlapHomeomorph_equivariant k Y t
                ((seidelOverlapHomeomorph k Y).symm p)
              rw [Homeomorph.apply_symm_apply] at h1
              rw [← h1]
              exact Homeomorph.symm_apply_apply _ _)).hom
          ((torusBorelDescend (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id _) (fun t v => by simp)
            ⟨⇑(seidelOverlapHomeomorph k Y), (seidelOverlapHomeomorph k Y).continuous_toFun⟩
            (fun t x => seidelOverlapHomeomorph_equivariant k Y t x)).hom
            (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x)) =
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x
      exact (torusBorelDescend_comp_mk (MonoidHom.id _) (MonoidHom.id _)
        (ContinuousMap.id _) (fun t v => by simp) (ContinuousMap.id _) (fun t v => by simp)
        ⟨⇑(seidelOverlapHomeomorph k Y), (seidelOverlapHomeomorph k Y).continuous_toFun⟩
        (fun t x => seidelOverlapHomeomorph_equivariant k Y t x)
        ⟨⇑(seidelOverlapHomeomorph k Y).symm, (seidelOverlapHomeomorph k Y).continuous_invFun⟩
        (fun t p => by
          show (seidelOverlapHomeomorph k Y).symm (t • p) =
            t • (seidelOverlapHomeomorph k Y).symm p
          have h1 := seidelOverlapHomeomorph_equivariant k Y t
            ((seidelOverlapHomeomorph k Y).symm p)
          rw [Homeomorph.apply_symm_apply] at h1
          rw [← h1]
          exact Homeomorph.symm_apply_apply _ _) v x).trans
        (by congr 1; exact Homeomorph.symm_apply_apply _ _)
  right_inv p := by
    induction p using TauCeti.BalancedProduct.ind with
    | h v x =>
      show (torusBorelDescend (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id _) (fun t v => by simp)
            ⟨⇑(seidelOverlapHomeomorph k Y), (seidelOverlapHomeomorph k Y).continuous_toFun⟩
            (fun t x => seidelOverlapHomeomorph_equivariant k Y t x)).hom
          ((torusBorelDescend (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id _) (fun t v => by simp)
            ⟨⇑(seidelOverlapHomeomorph k Y).symm,
              (seidelOverlapHomeomorph k Y).continuous_invFun⟩
            (fun t p => by
              show (seidelOverlapHomeomorph k Y).symm (t • p) =
                t • (seidelOverlapHomeomorph k Y).symm p
              have h1 := seidelOverlapHomeomorph_equivariant k Y t
                ((seidelOverlapHomeomorph k Y).symm p)
              rw [Homeomorph.apply_symm_apply] at h1
              rw [← h1]
              exact Homeomorph.symm_apply_apply _ _)).hom
            (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x)) =
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x
      exact (torusBorelDescend_comp_mk (MonoidHom.id _) (MonoidHom.id _)
        (ContinuousMap.id _) (fun t v => by simp) (ContinuousMap.id _) (fun t v => by simp)
        ⟨⇑(seidelOverlapHomeomorph k Y).symm, (seidelOverlapHomeomorph k Y).continuous_invFun⟩
        (fun t p => by
          show (seidelOverlapHomeomorph k Y).symm (t • p) =
            t • (seidelOverlapHomeomorph k Y).symm p
          have h1 := seidelOverlapHomeomorph_equivariant k Y t
            ((seidelOverlapHomeomorph k Y).symm p)
          rw [Homeomorph.apply_symm_apply] at h1
          rw [← h1]
          exact Homeomorph.symm_apply_apply _ _)
        ⟨⇑(seidelOverlapHomeomorph k Y), (seidelOverlapHomeomorph k Y).continuous_toFun⟩
        (fun t x => seidelOverlapHomeomorph_equivariant k Y t x) v x).trans
        (by congr 1; exact Homeomorph.apply_symm_apply _ _)
  continuous_toFun := map_continuous _
  continuous_invFun := map_continuous _

/-- The overlap stage homeomorphism at a represented point. -/
@[blueprint "seidel_stage_overlap_prod_homeomorph_mk"]
theorem seidelStageOverlapProdHomeomorph_mk (m : ℕ) (v : TorusVectors Bool m)
    (x : SeidelOverlap k Y) :
    seidelStageOverlapProdHomeomorph k Y m (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x) =
      TauCeti.BalancedProduct.mk (Bool → ℂˣ) v (seidelOverlapHomeomorph k Y x) :=
  torusBorelDescend_mk (MonoidHom.id _) (ContinuousMap.id _) (fun t v => by simp)
    ⟨⇑(seidelOverlapHomeomorph k Y), (seidelOverlapHomeomorph k Y).continuous_toFun⟩
    (fun t x => seidelOverlapHomeomorph_equivariant k Y t x) v x

/-- The stage-`m` Borel model of the overlap, identified with `𝔼[m] ×` the stage-`m` model of
`Y` for the one-coordinate action. -/
@[blueprint "seidel_stage_overlap_homeomorph"]
noncomputable def seidelStageOverlapHomeomorph (m : ℕ) :
    ↥(torusBorelApproximation Bool (SeidelOverlap k Y) m) ≃ₜ
      (𝔼[m] × ↥(@torusBorelApproximation Unit Y _ (unitTorusAction Y) m)) :=
  (seidelStageOverlapProdHomeomorph k Y m).trans (seidelProdStageHomeomorph Y m)

/-- The second coordinate of the overlap stage identification at a represented point is the
unit-torus class of the true vector coordinate at the zero-chart projection. -/
@[blueprint "seidel_stage_overlap_homeomorph_snd_mk"]
theorem seidelStageOverlapHomeomorph_snd_mk (m : ℕ) (v : TorusVectors Bool m)
    (x : SeidelOverlap k Y) :
    (seidelStageOverlapHomeomorph k Y m (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x)).2 =
      @TauCeti.BalancedProduct.mk (TorusVectors Unit m) Y (Unit → ℂˣ) _ _
        (unitTorusAction Y) (fun _ => v true) (seidelOverlapProjZeroMap k Y x) := by
  show ((seidelProdStageHomeomorph Y m) ((seidelStageOverlapProdHomeomorph k Y m)
    (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x))).2 = _
  rw [seidelStageOverlapProdHomeomorph_mk, seidelProdStageHomeomorph_mk,
    seidelOverlapHomeomorph_fst_apply]

end

end HodgeAtoms

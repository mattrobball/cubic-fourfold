module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.diagonal_pairing
public import HodgeAtoms.Nodes.«def».qrr_flow.koszul_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.change_coeff
import HodgeAtoms.Nodes.«def».qrr_flow.grr.reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology
open scoped DirectSum
namespace HodgeAtoms
open QRR

theorem qrrFlowGRRRationalPull {X L R Z : TopCat.{0}} {s : ℕ} (I : Finset (Fin s))
    (f : Fin (s + 1) → (Z ⟶ X)) (g : Fin (I.card + 1) → (L ⟶ X))
    (h : Fin (Iᶜ.card + 2) → (R ⟶ X)) (d : Fin s → ℕ)
    (a : Fin s → OrdinaryCohomologyRing X ℚ) (o : OrdinaryCohomologyRing X ℚ)
    (ha : ∀ i, a i ∈ DirectSum.summand ℚ
      (fun r => ↥(X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) (d i)) :
    let u := Fin.snoc (α := fun _ => OrdinaryCohomologyRing X ℚ) a o
    let A := externalCupProduct ℚ I.card (fun t => g t.castSucc)
      (fun t => a (I.orderEmbOfFin rfl t))
    let B := externalCupProduct ℚ (Iᶜ.card + 1) (fun t => h t.succ)
      (Fin.snoc (α := fun _ => OrdinaryCohomologyRing X ℚ) (fun t => a (Iᶜ.orderEmbOfFin rfl t)) o)
    let sign : ℤ := (-1 : ℤ) ^ inversionCount (fun i => (d i : ℤ)) I Iᶜ
    ∀ (W : TopCat.{0}) (l : W ⟶ L) (r : W ⟶ R) (q : W ⟶ Z),
      q ≫ f (Fin.last s) = r ≫ h (Fin.last _) →
      (∀ t, q ≫ f (I.orderEmbOfFin rfl t).castSucc = l ≫ g t.castSucc) →
      (∀ t, q ≫ f (Iᶜ.orderEmbOfFin rfl t).castSucc = r ≫ h t.castSucc.succ) →
      ordinaryCohomologyPullback ℚ q.hom (sign • externalCupProduct ℚ _ f u) =
        ordinaryCohomologyPullback ℚ l.hom A * ordinaryCohomologyPullback ℚ r.hom B := by
  intro u A B sign W l r q hlast hI hIc
  have hAmap : (fun t => q ≫ f (I.orderEmbOfFin rfl t).castSucc) =
      (fun t => l ≫ g t.castSucc) := funext hI
  have hCmap : (fun t => q ≫ f (Iᶜ.orderEmbOfFin rfl t).castSucc) =
      (fun t => r ≫ h t.castSucc.succ) := funext hIc
  have hReorder : externalCupProduct ℚ I.card
        (fun t => q ≫ f (I.orderEmbOfFin rfl t).castSucc)
        (fun t => a (I.orderEmbOfFin rfl t)) *
      externalCupProduct ℚ Iᶜ.card
        (fun t => q ≫ f (Iᶜ.orderEmbOfFin rfl t).castSucc)
        (fun t => a (Iᶜ.orderEmbOfFin rfl t)) =
      (-1 : ℤ) ^ inversionCount (fun i => (d i : ℤ)) I Iᶜ •
        externalCupProduct ℚ s (fun i => q ≫ f i.castSucc) a :=
    qrrFlowGRRReorder I (fun i => q ≫ f i.castSucc) d a ha
  have hA : externalCupProduct ℚ I.card
        (fun t => q ≫ f (I.orderEmbOfFin rfl t).castSucc)
        (fun t => a (I.orderEmbOfFin rfl t)) =
      ordinaryCohomologyPullback ℚ l.hom A := by
    rw [hAmap, externalCupProduct_precomp]
  have hC : externalCupProduct ℚ Iᶜ.card
        (fun t => q ≫ f (Iᶜ.orderEmbOfFin rfl t).castSucc)
        (fun t => a (Iᶜ.orderEmbOfFin rfl t)) =
      externalCupProduct ℚ Iᶜ.card (fun t => r ≫ h t.castSucc.succ)
        (fun t => a (Iᶜ.orderEmbOfFin rfl t)) := by
    rw [hCmap]
  have hB : externalCupProduct ℚ (Iᶜ.card + 1) (fun t => r ≫ h t.succ)
        (Fin.snoc (α := fun _ => OrdinaryCohomologyRing X ℚ)
          (fun t => a (Iᶜ.orderEmbOfFin rfl t)) o) =
      ordinaryCohomologyPullback ℚ r.hom B := by
    rw [externalCupProduct_precomp]
  have hTotal : externalCupProduct ℚ (s + 1) (fun i => q ≫ f i) u =
      externalCupProduct ℚ s (fun i => q ≫ f i.castSucc) a *
        ordinaryCohomologyPullback ℚ ((q ≫ f (Fin.last s)).hom) o := by
    rw [externalCupProduct_eq_list_prod ℚ (s + 1) (fun i => q ≫ f i) u,
      externalCupProduct_eq_list_prod ℚ s (fun i => q ≫ f i.castSucc) a,
      List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [u, Fin.snoc_castSucc, Fin.snoc_last]
  have hBr : externalCupProduct ℚ (Iᶜ.card + 1) (fun t => r ≫ h t.succ)
        (Fin.snoc (α := fun _ => OrdinaryCohomologyRing X ℚ)
          (fun t => a (Iᶜ.orderEmbOfFin rfl t)) o) =
      externalCupProduct ℚ Iᶜ.card (fun t => r ≫ h t.castSucc.succ)
          (fun t => a (Iᶜ.orderEmbOfFin rfl t)) *
        ordinaryCohomologyPullback ℚ ((r ≫ h (Fin.last (Iᶜ.card + 1))).hom) o := by
    rw [externalCupProduct_eq_list_prod ℚ (Iᶜ.card + 1) (fun t => r ≫ h t.succ)
          (Fin.snoc (α := fun _ => OrdinaryCohomologyRing X ℚ)
            (fun t => a (Iᶜ.orderEmbOfFin rfl t)) o),
      externalCupProduct_eq_list_prod ℚ Iᶜ.card (fun t => r ≫ h t.castSucc.succ)
          (fun t => a (Iᶜ.orderEmbOfFin rfl t)),
      List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, Nat.succ_eq_add_one]
  rw [map_zsmul, ← externalCupProduct_precomp ℚ q (s + 1) f u, hTotal,
    ← smul_mul_assoc]
  show ((-1 : ℤ) ^ inversionCount (fun i => (d i : ℤ)) I Iᶜ) •
      externalCupProduct ℚ s (fun i => q ≫ f i.castSucc) a *
        ordinaryCohomologyPullback ℚ ((q ≫ f (Fin.last s)).hom) o = _
  rw [← hReorder, hlast, mul_assoc, hC, ← hBr, hA, hB]

end HodgeAtoms

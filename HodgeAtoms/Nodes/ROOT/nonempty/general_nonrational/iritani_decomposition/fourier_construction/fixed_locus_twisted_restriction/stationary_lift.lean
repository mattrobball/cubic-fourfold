module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.rigid_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.special_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_root
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Detect a specified torus label after taking a power of any lift of
a suitable root. The lift then acts identically on the stationary
component and induces an automorphism of each adjacent normalization. -/
theorem bigJFixed_stationary_lift (Y : Over S) [ModObj (T).X Y]
    {n : ℕ} (ξ : MarkedMapObject Y.hom (𝟙 S) n) (hs : ξ.of.obj.IsStableMap)
    {E : Set ξ.of.obj.curve.total} (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total)
    (g : Over.mk (𝟙 S) ⟶ (T).X) (hg : IsOfFinOrder g) :
    let A := TargetPresheafAction.ofModObj T Y
    let C := ξ.of.obj.curve
    let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
    (∀ l : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder l →
      ν ≫ ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) l).hom = ν ≫ ξ.of.obj.map) →
    ∃ (h : Over.mk (𝟙 S) ⟶ (T).X) (N : ℕ), IsOfFinOrder h ∧ 0 < N ∧ h ^ N = g ∧
    ∀ φ : C ≅ C,
      φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) h).hom →
    let ψ := (Aut.of φ ^ N).asIso
    ψ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom ∧
    ν ≫ ψ.hom.hom = ν ∧
    ∀ (D : Set C.total) (hD : D ∈ irreducibleComponents C.total),
      let f := C.total.fromSpecResidueField hD.1.genericPoint
      ∃ e : f.normalization ≅ f.normalization,
        e.hom ≫ f.fromNormalization = f.fromNormalization ≫ ψ.hom.hom := by
  intro A C ν fixed
  have := isNoetherian_markedMap_curve_total Y.hom (𝟙 S) n ξ
  obtain ⟨M,hM,period⟩ := bigJFixed_stationary_power Y.hom (𝟙 S) n ξ hs hE
  obtain ⟨l,hl,hlg⟩ := bigJFixed_torus_root g hg M (Nat.pos_of_ne_zero hM)
  obtain ⟨h,N,hh,hN,hn,control⟩ := bigJFixed_rigid_lift Y ξ ∅ Set.finite_empty l hl
  refine ⟨h,N * M,hh,Nat.mul_pos hN (Nat.pos_of_ne_zero hM),by rw [pow_mul,hn,hlg],?_⟩
  intro φ lift ψ
  let e := Aut.of φ ^ N
  obtain ⟨map,comp,_⟩ := control φ lift
  let P : Aut C →* Aut C.total := {
    toFun := fun a => Aut.of (asIso a.asIso.hom.hom)
    map_one' := by apply Aut.ext; apply Iso.ext; rfl
    map_mul' := by intro a b; apply Aut.ext; apply Iso.ext; rfl }
  have stat := period (P e) (comp E hE) e.asIso.hom.hom_comp_toBase
    e.asIso.hom.marking_comp_hom (by
      change ν ≫ e.asIso.hom.hom ≫ ξ.of.obj.map = _
      rw [show e.asIso.hom.hom ≫ ξ.of.obj.map = _ from map]
      exact fixed l hl)
  have he : ψ.hom.hom = (P e ^ M).asIso.hom := by
    rw [← map_pow]
    unfold ψ
    rw [pow_mul]
    rfl
  refine ⟨?_,by rw [he]; exact stat,?_⟩
  · have power (k : ℕ) : (e ^ k).asIso.hom.hom ≫ ξ.of.obj.map =
        ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) (l ^ k)).hom := by
      induction k with
      | zero =>
        erw [pow_zero,pow_zero,A.act_one,Category.comp_id]
        exact Category.id_comp _
      | succ k ih =>
        rw [pow_succ' e,pow_succ' l,A.act_mul]
        change ((e ^ k).asIso.hom.hom ≫ e.asIso.hom.hom) ≫ _ = _
        rw [Category.assoc,show e.asIso.hom.hom ≫ ξ.of.obj.map = _ from map,
          ← Category.assoc,ih,Category.assoc]
    unfold ψ
    rw [pow_mul,← hlg]
    exact power M
  · intro D hD f
    have hc (k : ℕ) : (P e ^ k).asIso.hom '' D = D := by
      induction k with
      | zero => change id '' D = D; exact Set.image_id _
      | succ k ih =>
        rw [pow_succ]
        change ((P e ^ k).asIso.hom ∘ (P e).asIso.hom) '' D = D
        rw [Set.image_comp,show (P e).asIso.hom '' D = D from comp D hD,ih]
    obtain ⟨a,ha,_⟩ := bigJFixed_special_lift Y.hom (𝟙 S) n ξ hD (P (Aut.of φ ^ (N * M)))
      (by change ψ.hom.hom '' D = D; rw [he]; exact hc M)
      ψ.hom.hom_comp_toBase ψ.hom.marking_comp_hom
    exact ⟨a,ha⟩

end HodgeAtoms

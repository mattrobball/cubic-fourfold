module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.restrict.helpers
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

/-- Restricting the affine chart wedge of a family of functions along an affine open immersion
gives the affine chart wedge of the pulled-back functions. -/
theorem affineChartWedge_restrict {P S : Scheme.{u}} (p : P ⟶ S)
    {B B' : CommRingCat.{u}} (φ : B →+* B')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (a : Spec B ⟶ P) [IsOpenImmersion a] {n : ℕ} (y : Fin n → B)
    (hU : (Spec.map (CommRingCat.ofHom φ) ≫ a) ''ᵁ ⊤ ≤ a ''ᵁ ⊤) :
    ((SheafOfModules.exteriorPower P.sheaf n).obj (relativeDifferentialSheaf p)).val.map
        (homOfLE hU).op (affineChartWedge p a y) =
      affineChartWedge p (Spec.map (CommRingCat.ofHom φ) ≫ a) (φ ∘ y) := by
  rw [affineChartWedge_eq, affineChartWedge_eq]
  refine (SheafOfModules.exteriorPower_obj_map_mk (R := P.sheaf) (relativeDifferentialSheaf p)
    (homOfLE hU).op (fun i => affineChartDifferential p a (y i))).trans ?_
  congr 1
  funext i
  exact affineChartDifferential_restrict p φ a (y i) hU

/-- If a sequence `r₁` is expressed as a matrix `c` times a sequence `r₀` on an affine chart, then
the wedge of the differentials of `r₁` equals `det c` times the wedge of the differentials of `r₀`
plus a linear combination of sections with coefficients `r₀`. -/
theorem affineChartWedge_linearComb_mod {P S : Scheme.{u}} (p : P ⟶ S)
    {B : CommRingCat.{u}} (a : Spec B ⟶ P) [IsOpenImmersion a]
    {n : ℕ} (r₀ r₁ : Fin n → B) (c : Matrix (Fin n) (Fin n) B)
    (hr : ∀ m, r₁ m = ∑ l, c m l * r₀ l) :
    ∃ z : Fin n →
        ((SheafOfModules.exteriorPower P.sheaf n).obj (relativeDifferentialSheaf p)).val.obj
          (op (a ''ᵁ ⊤)),
      affineChartWedge p a r₁ =
        affineChartSection a c.det • affineChartWedge p a r₀ +
          ∑ l, affineChartSection a (r₀ l) • z l := by
  let s : B →+* Γ(P, a ''ᵁ ⊤) := (a.appIso ⊤ ≪≫ Scheme.ΓSpecIso B).inv.hom
  have hs (x : B) : affineChartSection a x = s x := affineChartSection_eq a x
  let d : B → (relativeDifferentialSheaf p).val.obj (op (a ''ᵁ ⊤)) :=
    affineChartDifferential p a
  let α := InducedCategory.Hom.hom
    (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      (Scheme.sheaf _) (Scheme.sheaf _)).symm ⟨p.c⟩)
  let D := (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app _)
  have hd_eq (x : B) : d x = D.d (s x) :=
    (affineChartDifferential_eq p a x).trans (congrArg D.d (hs x))
  have hd_mul (x y : B) : d (x * y) = s x • d y + s y • d x := by
    rw [hd_eq, hd_eq, hd_eq, map_mul, D.d_mul]
    rfl
  have hd_sum (f : Fin n → B) : d (∑ i, f i) = ∑ i, d (f i) := by
    rw [hd_eq, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => (hd_eq (f i)).symm
  let A : Fin n → (relativeDifferentialSheaf p).val.obj (op (a ''ᵁ ⊤)) :=
    fun m => ∑ l, s (c m l) • d (r₀ l)
  let E : Fin n → (relativeDifferentialSheaf p).val.obj (op (a ''ᵁ ⊤)) :=
    fun m => ∑ l, s (r₀ l) • d (c m l)
  have hdr₁ (m : Fin n) : d (r₁ m) = A m + E m := by
    calc d (r₁ m) = d (∑ l, c m l * r₀ l) := congrArg d (hr m)
      _ = ∑ l, d (c m l * r₀ l) := hd_sum (fun l => c m l * r₀ l)
      _ = ∑ l, (s (c m l) • d (r₀ l) + s (r₀ l) • d (c m l)) :=
          Finset.sum_congr rfl fun l _ => hd_mul (c m l) (r₀ l)
      _ = A m + E m := Finset.sum_add_distrib
  let alt := (relativeDifferentialSheaf p).exteriorPowerAlternatingMap (R := P.sheaf) n
    (op (a ''ᵁ ⊤))
  have hstep : ∀ k : ℕ, k ≤ n →
      ∃ z : Fin n →
          ((SheafOfModules.exteriorPower P.sheaf n).obj (relativeDifferentialSheaf p)).val.obj
            (op (a ''ᵁ ⊤)),
        alt (fun m => if (m : ℕ) < k then A m + E m else A m) =
          alt A + ∑ l, s (r₀ l) • z l := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, ?_⟩
      simp
    | succ k ih =>
      intro hk
      obtain ⟨z, hz⟩ := ih (Nat.le_of_succ_le hk)
      let f : Fin n → (relativeDifferentialSheaf p).val.obj (op (a ''ᵁ ⊤)) :=
        fun m => if (m : ℕ) < k then A m + E m else A m
      let idx : Fin n := ⟨k, hk⟩
      have hf_eq : (fun m : Fin n => if (m : ℕ) < k + 1 then A m + E m else A m) =
          Function.update f idx (A idx + E idx) := by
        funext m
        by_cases hm : m = idx
        · subst hm; simp [idx]
        · rw [Function.update_of_ne hm]
          have hne : (m : ℕ) ≠ k := fun h => hm (Fin.ext h)
          have hiff : (m : ℕ) < k + 1 ↔ (m : ℕ) < k := by omega
          simp [f, hiff]
      have hf_base : Function.update f idx (A idx) = f := by
        funext m
        by_cases hm : m = idx
        · subst hm; simp [f, idx]
        · rw [Function.update_of_ne hm]
      have hupd : alt (Function.update f idx (E idx)) =
          ∑ l, s (r₀ l) • alt (Function.update f idx (d (c idx l))) := by
        dsimp only [E]
        rw [alt.map_update_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        exact alt.map_update_smul f idx (s (r₀ l)) (d (c idx l))
      refine ⟨fun l => z l + alt (Function.update f idx (d (c idx l))), ?_⟩
      rw [hf_eq, alt.map_update_add, hf_base, hz, hupd]
      simp_rw [smul_add, Finset.sum_add_distrib]
      abel
  obtain ⟨z, hz⟩ := hstep n le_rfl
  refine ⟨z, ?_⟩
  have hfn : (fun m : Fin n => if (m : ℕ) < n then A m + E m else A m) = fun m => d (r₁ m) := by
    funext m
    simp [m.isLt, hdr₁ m]
  have hA : alt A = (c.map s).det • alt (fun l => d (r₀ l)) :=
    AlternatingMap.map_sum_smul (R := Γ(P, a ''ᵁ ⊤)) alt (c.map s) (fun l => d (r₀ l))
  have hdet : (c.map s).det = s c.det := (RingHom.map_det s c).symm
  have hL : affineChartWedge p a r₁ = alt (fun m => d (r₁ m)) :=
    (affineChartWedge_eq p a r₁).trans
      (SheafOfModules.exteriorPowerAlternatingMap_apply (R := P.sheaf)
        (relativeDifferentialSheaf p) n (op (a ''ᵁ ⊤)) (fun m => d (r₁ m))).symm
  have hR : affineChartWedge p a r₀ = alt (fun l => d (r₀ l)) :=
    (affineChartWedge_eq p a r₀).trans
      (SheafOfModules.exteriorPowerAlternatingMap_apply (R := P.sheaf)
        (relativeDifferentialSheaf p) n (op (a ''ᵁ ⊤)) (fun l => d (r₀ l))).symm
  rw [hL, hR, ← hfn, hz, hA, hdet]
  simp_rw [hs]

/-- If two frames of a module on an affine open are related by an automorphism `ψ` of `B` and send
sections `w₀` and `w₁` to `1`, where `w₁ = detVal • w₀ + ∑ r₀ l • z l`, then `ψ 1 * detVal = 1`
modulo the ideal generated by `r₀`. -/
theorem isFrameOfSection_det_unit_mod {P : Scheme.{u}} {B : CommRingCat.{u}}
    (a : Spec B ⟶ P) [IsOpenImmersion a] {M : P.Modules}
    (t₀ t₁ : (pullback a).obj M ≅ tilde (ModuleCat.of B B))
    (ψ : ModuleCat.of B B ≅ ModuleCat.of B B)
    (ht : t₁.hom = t₀.hom ≫ (tilde.functor B).map ψ.hom)
    {n : ℕ} (r₀ : Fin n → B) (detVal : B)
    (w₀ w₁ : Γ(M, a ''ᵁ ⊤)) (z : Fin n → Γ(M, a ''ᵁ ⊤))
    (hw : w₁ = affineChartSection a detVal • w₀ + ∑ l, affineChartSection a (r₀ l) • z l)
    (h₀ : IsFrameOfSection a t₀ w₀) (h₁ : IsFrameOfSection a t₁ w₁) :
    Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv B (Fin n) r₀)))
      (ψ.hom (1 : B) * detVal) = 1 := by
  have hf₀ := (isFrameOfSection_iff a t₀ w₀).mp h₀
  have hf₁ := (isFrameOfSection_iff a t₁ w₁).mp h₁
  let toTop (x : B) : Γ(tilde (ModuleCat.of B B), ⊤) :=
    tilde.toOpen (ModuleCat.of B B) ⊤ x
  have htoTop_bij : Function.Bijective toTop :=
    (ConcreteCategory.isIso_iff_bijective (tilde.toOpen (ModuleCat.of B B) ⊤)).mp inferInstance
  have htoTop_smul (u x : B) :
      ((Scheme.ΓSpecIso B).inv u) • toTop x = toTop (u * x) := by
    have hsm : ((Scheme.ΓSpecIso B).inv u) • toTop x = u • toTop x := by
      rw [Scheme.Modules.smul_Spec_def,
        show (⊤ : (Spec B).Opens).leTop = 𝟙 ⊤ from Subsingleton.elim _ _, op_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [hsm]
    exact ((tilde.toOpen (ModuleCat.of B B) ⊤).hom.map_smul u x).symm
  have htoTop_add (x₁ x₂ : B) : toTop x₁ + toTop x₂ = toTop (x₁ + x₂) :=
    ((tilde.toOpen (ModuleCat.of B B) ⊤).hom.map_add x₁ x₂).symm
  have htoTop_sum (f : Fin n → B) : ∑ i, toTop (f i) = toTop (∑ i, f i) :=
    (map_sum (tilde.toOpen (ModuleCat.of B B) ⊤).hom f Finset.univ).symm
  have htoTop_map (x : B) :
      ((tilde.functor B).map ψ.hom).app ⊤ (toTop x) = toTop (ψ.hom x) :=
    congrArg (fun g : ModuleCat.of B B ⟶ _ => g x) (tilde.toOpen_map_app ψ.hom ⊤)
  have ht₁_smul (r : Γ(Spec B, ⊤)) (x : Γ((pullback a).obj M, ⊤)) :
      t₁.hom.app ⊤ (r • x) = r • t₁.hom.app ⊤ x :=
    (t₁.hom.val.app (op ⊤)).hom.map_smul r x
  have happLE (u : B) :
      a.appLE (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge (affineChartSection a u) =
        (Scheme.ΓSpecIso B).inv u := by
    rw [affineChartSection_eq]
    change ((a.appIso ⊤).inv ≫ a.appLE (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge)
      ((Scheme.ΓSpecIso B).inv u) = _
    rw [Scheme.Hom.appIso_inv_appLE]
    simp
  let p := a.pullbackSectionsLE M (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge
  have hp₁ : p w₁ = (Scheme.ΓSpecIso B).inv detVal • p w₀ +
      ∑ l, (Scheme.ΓSpecIso B).inv (r₀ l) • p (z l) := by
    calc p w₁
        = p (affineChartSection a detVal • w₀ + ∑ l, affineChartSection a (r₀ l) • z l) :=
          congrArg p hw
      _ = p (affineChartSection a detVal • w₀) + p (∑ l, affineChartSection a (r₀ l) • z l) :=
          p.map_add _ _
      _ = (a.appLE (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge (affineChartSection a detVal)) • p w₀ +
            ∑ l, (a.appLE (a ''ᵁ ⊤) ⊤ (a.preimage_image_eq ⊤).ge (affineChartSection a (r₀ l))) •
              p (z l) := by
          rw [p.map_smulₛₗ, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ => p.map_smulₛₗ _ _
      _ = (Scheme.ΓSpecIso B).inv detVal • p w₀ +
            ∑ l, (Scheme.ΓSpecIso B).inv (r₀ l) • p (z l) := by
          simp_rw [happLE]
  have ht₁_w₀ : t₁.hom.app ⊤ (p w₀) = toTop (ψ.hom (1 : B)) := by
    have hcomp : t₁.hom.app ⊤ (p w₀) =
        ((tilde.functor B).map ψ.hom).app ⊤ (t₀.hom.app ⊤ (p w₀)) := by
      rw [ht]
      rfl
    rw [hcomp, hf₀]
    exact htoTop_map (1 : B)
  choose ζ hζ using fun l : Fin n => htoTop_bij.2 (t₁.hom.app ⊤ (p (z l)))
  have h1_eq : toTop (1 : B) = toTop (detVal * ψ.hom (1 : B) + ∑ l, r₀ l * ζ l) := by
    calc toTop (1 : B)
        = t₁.hom.app ⊤ (p w₁) := hf₁.symm
      _ = t₁.hom.app ⊤ ((Scheme.ΓSpecIso B).inv detVal • p w₀ +
            ∑ l, (Scheme.ΓSpecIso B).inv (r₀ l) • p (z l)) := congrArg (t₁.hom.app ⊤) hp₁
      _ = (Scheme.ΓSpecIso B).inv detVal • t₁.hom.app ⊤ (p w₀) +
            ∑ l, (Scheme.ΓSpecIso B).inv (r₀ l) • t₁.hom.app ⊤ (p (z l)) := by
          rw [map_add, ht₁_smul, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ht₁_smul _ _
      _ = (Scheme.ΓSpecIso B).inv detVal • toTop (ψ.hom (1 : B)) +
            ∑ l, (Scheme.ΓSpecIso B).inv (r₀ l) • toTop (ζ l) := by
          rw [ht₁_w₀]
          congr 1
          refine Finset.sum_congr rfl fun l _ => by rw [← hζ l]
      _ = toTop (detVal * ψ.hom (1 : B)) + ∑ l, toTop (r₀ l * ζ l) := by
          rw [htoTop_smul]
          congr 1
          refine Finset.sum_congr rfl fun l _ => htoTop_smul (r₀ l) (ζ l)
      _ = toTop (detVal * ψ.hom (1 : B) + ∑ l, r₀ l * ζ l) := by
          rw [htoTop_sum (fun l => r₀ l * ζ l), htoTop_add]
  have hring : (1 : B) = detVal * ψ.hom (1 : B) + ∑ l, r₀ l * ζ l := htoTop_bij.1 h1_eq
  let I := Ideal.span (Set.range (dotProductEquiv B (Fin n) r₀))
  have hr₀_mem (l : Fin n) : r₀ l ∈ I := by
    refine Ideal.subset_span ⟨Pi.single l 1, ?_⟩
    simp [dotProductEquiv_apply_apply, dotProduct, Pi.single_apply]
  have hmem : ψ.hom (1 : B) * detVal - 1 ∈ I := by
    have heq : ψ.hom (1 : B) * detVal - 1 = ∑ l, (-ζ l) * r₀ l := by
      have : detVal * ψ.hom (1 : B) - 1 = -(∑ l, r₀ l * ζ l) := by
        linear_combination -hring
      rw [mul_comm, this, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [heq]
    exact Ideal.sum_mem I fun l _ => I.mul_mem_left (-ζ l) (hr₀_mem l)
  rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact hmem

end HodgeAtoms

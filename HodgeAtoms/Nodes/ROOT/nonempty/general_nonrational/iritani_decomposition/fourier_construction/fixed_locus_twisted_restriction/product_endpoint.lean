module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_split
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i

/-- On a tower of exterior products starting with the final arm, the
simultaneous endpoint map to the scheme power is smooth of the sum
relative dimension, independently of the chosen product models. -/
theorem bigJFixed_product_endpoint {S : Scheme.{0}} (F : Over S) {m : ℕ}
    (K : Fin m → Over S) (a : ∀ i, K i ⟶ F)
    (d : Fin m → ℕ) (h : ∀ i, SmoothOfRelativeDimension (d i) (a i).left)
    (L : ∀ k, (Fin k → Fin m) → Over S)
    (A : ∀ k e, Fin (k+1) → (L k e ⟶ F))
    (l : ℕ) (base : ∀ e, SmoothOfRelativeDimension l (A 0 e 0).left)
    (step : ∀ k (e : Fin (k+1) → Fin m),
      let t := fun i : Fin k => e i.succ
      ∃ (p : L (k+1) e ⟶ L k t) (q : L (k+1) e ⟶ K (e 0)),
        IsPullback p.left q.left (L k t).hom (K (e 0)).hom ∧
        A (k+1) e 0 = q ≫ a (e 0) ∧
        ∀ i : Fin (k+1), A (k+1) e i.succ = p ≫ A k t i)
    (k : ℕ) (e : Fin k → Fin m) :
    SmoothOfRelativeDimension (l + ∑ i, d (e i)) (schemePowerLift F (k+1) (A k e)).left := by
  have proj {X : Over S} {n : ℕ} (f : Fin n → (X ⟶ F)) (i : Fin n) :
      (schemePowerLift F n f).left ≫ pr(F,n,i) = (f i).left :=
    WidePullback.lift_π (fun _ : Fin n => F.hom) X.hom (fun i => (f i).left) (fun i => Over.w (f i)) i
  induction k with
  | zero =>
    let u := schemePowerLift F 1 (T := F) (fun _ => 𝟙 _)
    have hu : u.left ≫ pr(F,1,0) = 𝟙 _ := proj (fun _ => 𝟙 _) 0
    have : IsIso u.left := by
      refine ⟨pr(F,1,0),hu,?_⟩
      apply WidePullback.hom_ext (arrows := fun _ : Fin 1 => F.hom)
      · intro i
        rw [Subsingleton.elim i 0,Category.assoc,hu,Category.comp_id,Category.id_comp]
      · change (pr(F,1,0) ≫ u.left) ≫ (schemePower F 1).hom = _
        rw [Category.assoc,Over.w,WidePullback.π_arrow,Category.id_comp]
    have eq : (schemePowerLift F 1 (A 0 e)).left = (A 0 e 0).left ≫ u.left := by
      apply WidePullback.hom_ext (arrows := fun _ : Fin 1 => F.hom)
      · intro i
        rw [Subsingleton.elim i 0,proj,Category.assoc,hu,Category.comp_id]
      · change _ ≫ (schemePower F 1).hom = _ ≫ (schemePower F 1).hom
        rw [Over.w,Category.assoc,Over.w,Over.w]
    have := base e
    rw [eq,Fin.sum_univ_zero]
    exact smoothOfRelativeDimension_comp l 0 _ _
  | succ k ih =>
    let t (i : Fin k) := e i.succ
    obtain ⟨p,q,hpq,h₀,hs⟩ := step k e
    obtain ⟨p',hsq,hp'⟩ := bigJFixed_power_split F (k+1)
    let q' : schemePower F (k+2) ⟶ F := Over.homMk pr(F,k+2,0) (WidePullback.π_arrow _ _)
    let g := schemePowerLift F (k+2) (A (k+1) e)
    let f := schemePowerLift F (k+1) (A k t)
    have ht : g.left ≫ p'.left = p.left ≫ f.left := by
      apply WidePullback.hom_ext (arrows := fun _ : Fin (k+1) => F.hom)
      · intro i
        unfold g f
        rw [Category.assoc,hp',proj,hs,Over.comp_left,Category.assoc,proj]
      · change _ ≫ (schemePower F (k+1)).hom = _ ≫ (schemePower F (k+1)).hom
        rw [Category.assoc,Over.w,Over.w,Category.assoc,Over.w,Over.w]
    have hh : g.left ≫ q'.left = q.left ≫ (a (e 0)).left := by
      exact (proj (A (k+1) e) 0).trans (congrArg Over.Hom.left h₀)
    have := ih t
    have := h (e 0)
    rw [Fin.sum_univ_succ,add_comm (d (e 0)),← add_assoc]
    exact bigJFixed_product_smooth (a := l + ∑ i, d (t i)) (b := d (e 0))
      (p := p) (q := q) (p' := p') (q' := q') hpq hsq f (a (e 0)) g ht hh
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.Algebra.DirectSum.Internal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality

public noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

universe u

namespace HodgeAtoms.NativeFilteredGradedModuleCompletion

section

variable {C K : Type u} [Ring C] [AddCommGroup K] [Module C K]
  (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F)


/-- The projection of the limit in degree `w` to its `n`th quotient. -/
def limitProj (w : ℤ) (n : ℕ) :
    ↥(Limits.limit (tower G F hF w)) →ₗ[C] G w ⧸ (F n).comap (G w).subtype :=
  (Limits.limit.π (tower G F hF w) (Opposite.op n)).hom

/-- The truncations of an element of a limit are compatible. -/
theorem limit_factor (w : ℤ) (m n : ℕ) (h : n ≤ m) (a : ↥(Limits.limit (tower G F hF w))) :
    (Submodule.factor (Submodule.comap_mono (f := (G w).subtype) (hF h)))
      (limitProj G F hF w m a) = limitProj G F hF w n a :=
  congrArg (fun k => k.hom a) (Limits.limit.w (tower G F hF w) (homOfLE h).op)

/-- The completion is the direct sum of the limits of its towers. -/
def equiv : completion G F hF ≃ₗ[C] ⨁ w : ℤ, ↥(Limits.limit (tower G F hF w)) :=
  LinearEquiv.refl C (completion G F hF)

/-- The degree-`w` component of an element of the completion, modulo the `n`th filtration step. -/
def proj (w : ℤ) (n : ℕ) :
    completion G F hF →ₗ[C] G w ⧸ (F n).comap (G w).subtype :=
  (limitProj G F hF w n ∘ₗ
    DirectSum.component C ℤ (fun w => ↥(Limits.limit (tower G F hF w))) w) ∘ₗ
      (equiv G F hF).toLinearMap

/-- An element of the completion is determined by its truncations in all degrees. -/
theorem ext {x y : completion G F hF} (h : ∀ w n, proj G F hF w n x = proj G F hF w n y) :
    x = y := by
  apply (equiv G F hF).injective
  apply DFinsupp.ext
  intro w
  apply Limits.Concrete.limit_ext
  intro n
  exact h w n.unop

/-- The submodule of elements of the completion that are homogeneous of degree `w`. -/
def piece (w : ℤ) : Submodule C (completion G F hF) :=
  (DirectSum.summand C (fun w => ↥(Limits.limit (tower G F hF w))) w).comap
    (equiv G F hF).toLinearMap

/-- The homogeneous submodules form an internal grading of the completion. -/
theorem piece_isInternal : DirectSum.IsInternal (piece G F hF) :=
  DirectSum.isInternal_summand (R := C) (M := fun w => ↥(Limits.limit (tower G F hF w)))

/-- An element is homogeneous of degree `w` exactly when its truncations in every other degree
vanish. -/
theorem mem_piece_iff (w : ℤ) (x : completion G F hF) :
    x ∈ piece G F hF w ↔ ∀ v n, v ≠ w → proj G F hF v n x = 0 := by
  classical
  constructor
  · intro hx v n hv
    obtain ⟨a, ha⟩ : ∃ a, DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G F hF w))) w a =
      equiv G F hF x := DirectSum.mem_summand.1 hx
    change limitProj G F hF v n ((equiv G F hF x) v) = 0
    rw [← show _ = equiv G F hF x from ha]
    have h0 : (DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G F hF w))) w a) v = 0 :=
      DirectSum.of_eq_of_ne _ _ _ hv
    rw [h0, map_zero]
  · intro h
    refine DirectSum.mem_summand.2 ⟨(equiv G F hF x) w, ?_⟩
    change DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G F hF w))) w _ = equiv G F hF x
    apply DFinsupp.ext
    intro v
    by_cases hv : v = w
    · subst v
      exact DirectSum.of_eq_same _ _
    · refine (DirectSum.of_eq_of_ne _ _ _ hv).trans ?_
      symm
      apply Limits.Concrete.limit_ext
      intro n
      exact (h v n.unop hv).trans (map_zero (limitProj G F hF v n.unop)).symm

/-- Two homogeneous elements of the same degree with the same truncations in that degree are
equal. -/
theorem ext_piece (w : ℤ) {x y : completion G F hF} (hx : x ∈ piece G F hF w)
    (hy : y ∈ piece G F hF w) (h : ∀ n, proj G F hF w n x = proj G F hF w n y) : x = y := by
  apply ext
  intro v n
  by_cases hv : v = w
  · subst v
    exact h n
  · rw [(mem_piece_iff G F hF w x).1 hx v n hv, (mem_piece_iff G F hF w y).1 hy v n hv]

variable {A : Type u} [AddCommGroup A] [Module C A]

/-- The linear map into the degree-`w` piece of the completion given by a compatible family of
linear maps into the quotients `G_w / (F_n ∩ G_w)`. -/
def lift (w : ℤ) (φ : ∀ n : ℕ, A →ₗ[C] G w ⧸ (F n).comap (G w).subtype)
    (hφ : ∀ (m n : ℕ) (h : n ≤ m),
      (Submodule.factor (Submodule.comap_mono (f := (G w).subtype) (hF h))) ∘ₗ φ m = φ n) :
    A →ₗ[C] completion G F hF :=
  (equiv G F hF).symm.toLinearMap ∘ₗ
    DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G F hF w))) w ∘ₗ
    (Limits.limit.lift (tower G F hF w)
      { pt := ModuleCat.of C A
        π :=
          { app := fun n => ModuleCat.ofHom (φ n.unop)
            naturality := fun i j f => by
              apply ModuleCat.hom_ext
              exact (hφ i.unop j.unop (leOfHom f.unop)).symm } }).hom

/-- The truncations of a lifted element. -/
theorem proj_lift_same (w : ℤ) (φ : ∀ n : ℕ, A →ₗ[C] G w ⧸ (F n).comap (G w).subtype)
    (hφ : ∀ (m n : ℕ) (h : n ≤ m),
      (Submodule.factor (Submodule.comap_mono (f := (G w).subtype) (hF h))) ∘ₗ φ m = φ n)
    (n : ℕ) (a : A) : proj G F hF w n (lift G F hF w φ hφ a) = φ n a := by
  classical
  let cone : Limits.Cone (tower G F hF w) :=
    { pt := ModuleCat.of C A
      π :=
        { app := fun n => ModuleCat.ofHom (φ n.unop)
          naturality := fun i j f => by
            apply ModuleCat.hom_ext
            exact (hφ i.unop j.unop (leOfHom f.unop)).symm } }
  have h1 : (DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G F hF w))) w
      ((Limits.limit.lift (tower G F hF w) cone).hom a)) w =
      (Limits.limit.lift (tower G F hF w) cone).hom a := DirectSum.of_eq_same _ _
  change limitProj G F hF w n ((DirectSum.lof C ℤ
      (fun w => ↥(Limits.limit (tower G F hF w))) w
      ((Limits.limit.lift (tower G F hF w) cone).hom a)) w) = φ n a
  rw [h1]
  exact congrArg (fun k => k.hom a) (Limits.limit.lift_π cone (Opposite.op n))

/-- The lift in degree `w` takes values in the degree-`w` piece. -/
theorem lift_mem_piece (w : ℤ) (φ : ∀ n : ℕ, A →ₗ[C] G w ⧸ (F n).comap (G w).subtype)
    (hφ : ∀ (m n : ℕ) (h : n ≤ m),
      (Submodule.factor (Submodule.comap_mono (f := (G w).subtype) (hF h))) ∘ₗ φ m = φ n)
    (a : A) : lift G F hF w φ hφ a ∈ piece G F hF w := by
  change (equiv G F hF) ((equiv G F hF).symm _) ∈ _
  rw [LinearEquiv.apply_symm_apply]
  exact DirectSum.lof_mem_summand _ _

/-- The canonical map from the graded module to its completion. -/
def of (w : ℤ) : G w →ₗ[C] completion G F hF :=
  lift G F hF w (fun _ => Submodule.mkQ _) (fun _ _ _ => by
    apply LinearMap.ext
    intro x
    rfl)

/-- The canonical map in degree `w` takes values in the degree-`w` piece. -/
theorem of_mem_piece (w : ℤ) (x : G w) : of G F hF w x ∈ piece G F hF w :=
  lift_mem_piece G F hF w _ _ x

/-- The truncations of the canonical map are the quotient maps. -/
theorem proj_of (w : ℤ) (n : ℕ) (x : G w) :
    proj G F hF w n (of G F hF w x) = Submodule.Quotient.mk x :=
  proj_lift_same G F hF w _ _ n x

end

section Map

variable {C K K' : Type u} [Ring C] [AddCommGroup K] [Module C K]
  [AddCommGroup K'] [Module C K']
  (G : ℤ → Submodule C K) (F : ℕ → Submodule C K) (hF : Antitone F)
  (G' : ℤ → Submodule C K') (F' : ℕ → Submodule C K') (hF' : Antitone F')

/-- The continuous extension to completions of a linear map that shifts degrees by `c` and carries
the `(n + s)`th filtration step into the `n`th one. -/
@[blueprint "shifted_completion_map"]
def shiftedMap (f : K →ₗ[C] K') (c : ℤ) (s : ℕ) (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F (n + s) → f x ∈ F' n) :
    completion G F hF →ₗ[C] completion G' F' hF' :=
  (DirectSum.toModule C ℤ _ fun w =>
    lift G' F' hF' (w + c) (A := ↥(Limits.limit (tower G F hF w)))
      (fun n => (Submodule.mapQ ((F (n + s)).comap (G w).subtype)
          ((F' n).comap (G' (w + c)).subtype)
          (f.restrict (hG w)) (fun x hx => hFF n _ hx)) ∘ₗ
        (limitProj G F hF w (n + s)))
      (fun m n h => by
        apply LinearMap.ext
        intro a
        simp only [LinearMap.comp_apply]
        rw [← limit_factor G F hF w (m + s) (n + s) (Nat.add_le_add_right h s) a]
        generalize limitProj G F hF w (m + s) a = q
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl)) ∘ₗ (equiv G F hF).toLinearMap

/-- The extended map shifts the homogeneous pieces by `c`. -/
theorem shiftedMap_mem_piece (f : K →ₗ[C] K') (c : ℤ) (s : ℕ)
    (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F (n + s) → f x ∈ F' n) (w : ℤ) (x : completion G F hF)
    (hx : x ∈ piece G F hF w) :
    shiftedMap G F hF G' F' hF' f c s hG hFF x ∈ piece G' F' hF' (w + c) := by
  obtain ⟨a, ha⟩ : ∃ a, DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G F hF w))) w a =
      equiv G F hF x := DirectSum.mem_summand.1 hx
  change (DirectSum.toModule C ℤ _ _) (equiv G F hF x) ∈ _
  rw [← show _ = equiv G F hF x from ha, DirectSum.toModule_lof]
  exact lift_mem_piece G' F' hF' (w + c) _ _ a

/-- The truncations of the extended map on a homogeneous element. -/
theorem proj_shiftedMap (f : K →ₗ[C] K') (c : ℤ) (s : ℕ)
    (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F (n + s) → f x ∈ F' n) (w : ℤ) (x : completion G F hF)
    (hx : x ∈ piece G F hF w) (n : ℕ) :
    proj G' F' hF' (w + c) n (shiftedMap G F hF G' F' hF' f c s hG hFF x) =
      Submodule.mapQ ((F (n + s)).comap (G w).subtype) ((F' n).comap (G' (w + c)).subtype)
        (f.restrict (hG w)) (fun _ hx => hFF n _ hx) (proj G F hF w (n + s) x) := by
  obtain ⟨a, ha⟩ : ∃ a, DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G F hF w))) w a =
      equiv G F hF x := DirectSum.mem_summand.1 hx
  have h1 : (equiv G F hF x) w = a := by
    rw [← show _ = equiv G F hF x from ha]
    exact DirectSum.of_eq_same _ _
  have h2 : proj G F hF w (n + s) x = limitProj G F hF w (n + s) a :=
    congrArg (limitProj G F hF w (n + s)) h1
  rw [h2]
  change proj G' F' hF' (w + c) n
    ((DirectSum.toModule C ℤ (completion G' F' hF') _) (equiv G F hF x)) = _
  rw [← show _ = equiv G F hF x from ha, DirectSum.toModule_lof]
  exact proj_lift_same G' F' hF' (w + c) _ _ n a

/-- The continuous extension to completions of a linear map that shifts degrees by `c` and
preserves the filtrations. -/
def map (f : K →ₗ[C] K') (c : ℤ) (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F n → f x ∈ F' n) :
    completion G F hF →ₗ[C] completion G' F' hF' :=
  shiftedMap G F hF G' F' hF' f c 0 hG hFF

/-- The extended map shifts the homogeneous pieces by `c`. -/
theorem map_mem_piece (f : K →ₗ[C] K') (c : ℤ) (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F n → f x ∈ F' n) (w : ℤ) (x : completion G F hF)
    (hx : x ∈ piece G F hF w) :
    map G F hF G' F' hF' f c hG hFF x ∈ piece G' F' hF' (w + c) :=
  shiftedMap_mem_piece G F hF G' F' hF' f c 0 hG hFF w x hx

/-- The truncations of the extended map on a homogeneous element. -/
theorem proj_map (f : K →ₗ[C] K') (c : ℤ) (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F n → f x ∈ F' n) (w : ℤ) (x : completion G F hF)
    (hx : x ∈ piece G F hF w) (n : ℕ) :
    proj G' F' hF' (w + c) n (map G F hF G' F' hF' f c hG hFF x) =
      Submodule.mapQ ((F n).comap (G w).subtype) ((F' n).comap (G' (w + c)).subtype)
        (f.restrict (hG w)) (fun _ hx => hFF n _ hx) (proj G F hF w n x) :=
  proj_shiftedMap G F hF G' F' hF' f c 0 hG hFF w x hx n

/-- The extended map agrees with the original map on the graded module. -/
theorem map_of (f : K →ₗ[C] K') (c : ℤ) (hG : ∀ w x, x ∈ G w → f x ∈ G' (w + c))
    (hFF : ∀ n x, x ∈ F n → f x ∈ F' n) (w : ℤ) (x : G w) :
    map G F hF G' F' hF' f c hG hFF (of G F hF w x) =
      of G' F' hF' (w + c) ⟨f x, hG w x x.2⟩ := by
  apply ext_piece G' F' hF' (w + c)
    (map_mem_piece G F hF G' F' hF' f c hG hFF w _ (of_mem_piece G F hF w x))
    (of_mem_piece G' F' hF' (w + c) _)
  intro n
  rw [proj_map G F hF G' F' hF' f c hG hFF w _ (of_mem_piece G F hF w x), proj_of, proj_of]
  rfl

end Map

section Bilinear

variable {C K₁ K₂ K₃ : Type u} [CommRing C]
  [AddCommGroup K₁] [Module C K₁] [AddCommGroup K₂] [Module C K₂]
  [AddCommGroup K₃] [Module C K₃]
  (G₁ : ℤ → Submodule C K₁) (F₁ : ℕ → Submodule C K₁) (hF₁ : Antitone F₁)
  (G₂ : ℤ → Submodule C K₂) (F₂ : ℕ → Submodule C K₂) (hF₂ : Antitone F₂)
  (G₃ : ℤ → Submodule C K₃) (F₃ : ℕ → Submodule C K₃) (hF₃ : Antitone F₃)

/-- The bilinear map induced by `β` on one pair of homogeneous quotients. -/
def quotientBilinear (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) (u v : ℤ) (n : ℕ) :
    (G₁ u ⧸ (F₁ n).comap (G₁ u).subtype) →ₗ[C]
      (G₂ v ⧸ (F₂ n).comap (G₂ v).subtype) →ₗ[C]
        (G₃ (u + v + c) ⧸ (F₃ n).comap (G₃ (u + v + c)).subtype) :=
  Submodule.liftQ _
    (LinearMap.mk₂ C
      (fun (x : G₁ u) (y : G₂ v ⧸ (F₂ n).comap (G₂ v).subtype) =>
        Submodule.mapQ ((F₂ n).comap (G₂ v).subtype) ((F₃ n).comap (G₃ (u + v + c)).subtype)
          ((β x.1).restrict (fun y hy => hG u v x.1 y x.2 hy)) (fun y hy => h₂ n x.1 y.1 hy) y)
      (fun x x' y => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
        exact congrArg (Submodule.mkQ _) (Subtype.ext (by simp)))
      (fun a x y => by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
        exact congrArg (Submodule.mkQ _) (Subtype.ext (by simp)))
      (fun x y y' => map_add _ y y')
      (fun a x y => map_smul _ a y))
    (fun x hx => by
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      exact (Submodule.Quotient.mk_eq_zero _).2 (h₁ n x.1 y.1 hx))

/-- The bilinear map induced by `β` on the limits in degrees `u` and `v`. -/
def limitBilinear (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) (u v : ℤ) :
    ↥(Limits.limit (tower G₁ F₁ hF₁ u)) →ₗ[C] ↥(Limits.limit (tower G₂ F₂ hF₂ v)) →ₗ[C]
      completion G₃ F₃ hF₃ :=
  TensorProduct.curry <|
    lift G₃ F₃ hF₃ (u + v + c)
      (A := ↥(Limits.limit (tower G₁ F₁ hF₁ u)) ⊗[C] ↥(Limits.limit (tower G₂ F₂ hF₂ v)))
      (fun n => TensorProduct.lift
        ((quotientBilinear G₁ F₁ G₂ F₂ G₃ F₃ β c hG h₁ h₂ u v n).compl₁₂
          (limitProj G₁ F₁ hF₁ u n)
          (limitProj G₂ F₂ hF₂ v n)))
      (fun m n h => by
        apply TensorProduct.ext'
        intro a b
        simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]
        rw [← limit_factor G₁ F₁ hF₁ u m n h a, ← limit_factor G₂ F₂ hF₂ v m n h b]
        generalize limitProj G₁ F₁ hF₁ u m a = p
        generalize limitProj G₂ F₂ hF₂ v m b = q
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ p
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        rfl)

/-- The bilinear map on limits takes values in the piece of degree `u + v + c`. -/
theorem limitBilinear_mem_piece (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) (u v : ℤ)
    (a : ↥(Limits.limit (tower G₁ F₁ hF₁ u))) (b : ↥(Limits.limit (tower G₂ F₂ hF₂ v))) :
    limitBilinear G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v a b ∈
      piece G₃ F₃ hF₃ (u + v + c) := by
  rw [limitBilinear, TensorProduct.curry_apply]
  exact lift_mem_piece G₃ F₃ hF₃ (u + v + c) _ _ _

/-- The truncations of the bilinear map on limits. -/
theorem proj_limitBilinear (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) (u v : ℤ)
    (a : ↥(Limits.limit (tower G₁ F₁ hF₁ u))) (b : ↥(Limits.limit (tower G₂ F₂ hF₂ v)))
    (n : ℕ) :
    proj G₃ F₃ hF₃ (u + v + c) n
        (limitBilinear G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v a b) =
      quotientBilinear G₁ F₁ G₂ F₂ G₃ F₃ β c hG h₁ h₂ u v n (limitProj G₁ F₁ hF₁ u n a)
        (limitProj G₂ F₂ hF₂ v n b) := by
  rw [limitBilinear, TensorProduct.curry_apply, proj_lift_same, TensorProduct.lift.tmul,
    LinearMap.compl₁₂_apply]

/-- The continuous extension to completions of a bilinear map that shifts degrees by `c` and is
compatible with the filtrations in each variable. -/
def bilinearMap (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) :
    completion G₁ F₁ hF₁ →ₗ[C] completion G₂ F₂ hF₂ →ₗ[C] completion G₃ F₃ hF₃ :=
  LinearMap.compl₁₂
    (DirectSum.toModule C ℤ ((⨁ w : ℤ, ↥(Limits.limit (tower G₂ F₂ hF₂ w))) →ₗ[C]
        completion G₃ F₃ hF₃)
      fun u => LinearMap.flip <| DirectSum.toModule C ℤ _ fun v =>
        LinearMap.flip <| limitBilinear G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v)
    (equiv G₁ F₁ hF₁).toLinearMap (equiv G₂ F₂ hF₂).toLinearMap

/-- The extended bilinear map on homogeneous elements. -/
theorem bilinearMap_eq_limitBilinear (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) (u v : ℤ)
    (x : completion G₁ F₁ hF₁) (y : completion G₂ F₂ hF₂)
    (a : ↥(Limits.limit (tower G₁ F₁ hF₁ u))) (b : ↥(Limits.limit (tower G₂ F₂ hF₂ v)))
    (ha : DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G₁ F₁ hF₁ w))) u a =
      equiv G₁ F₁ hF₁ x)
    (hb : DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G₂ F₂ hF₂ w))) v b =
      equiv G₂ F₂ hF₂ y) :
    bilinearMap G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ x y =
      limitBilinear G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v a b := by
  rw [bilinearMap, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← ha, ← hb,
    DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.flip_apply]

/-- The extended bilinear map sends homogeneous elements of degrees `u` and `v` to homogeneous
elements of degree `u + v + c`. -/
theorem bilinearMap_mem_piece (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) (u v : ℤ)
    (x : completion G₁ F₁ hF₁) (y : completion G₂ F₂ hF₂)
    (hx : x ∈ piece G₁ F₁ hF₁ u) (hy : y ∈ piece G₂ F₂ hF₂ v) :
    bilinearMap G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ x y ∈
      piece G₃ F₃ hF₃ (u + v + c) := by
  obtain ⟨a, ha⟩ : ∃ a, DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G₁ F₁ hF₁ w))) u a =
      equiv G₁ F₁ hF₁ x := DirectSum.mem_summand.1 hx
  obtain ⟨b, hb⟩ : ∃ b, DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G₂ F₂ hF₂ w))) v b =
      equiv G₂ F₂ hF₂ y := DirectSum.mem_summand.1 hy
  rw [bilinearMap_eq_limitBilinear G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v x y a b ha hb]
  exact limitBilinear_mem_piece G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v a b

/-- The truncations of the extended bilinear map on homogeneous elements. -/
theorem proj_bilinearMap (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) (u v : ℤ)
    (x : completion G₁ F₁ hF₁) (y : completion G₂ F₂ hF₂)
    (hx : x ∈ piece G₁ F₁ hF₁ u) (hy : y ∈ piece G₂ F₂ hF₂ v) (n : ℕ) :
    proj G₃ F₃ hF₃ (u + v + c) n
        (bilinearMap G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ x y) =
      quotientBilinear G₁ F₁ G₂ F₂ G₃ F₃ β c hG h₁ h₂ u v n (proj G₁ F₁ hF₁ u n x)
        (proj G₂ F₂ hF₂ v n y) := by
  obtain ⟨a, ha⟩ : ∃ a, DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G₁ F₁ hF₁ w))) u a =
      equiv G₁ F₁ hF₁ x := DirectSum.mem_summand.1 hx
  obtain ⟨b, hb⟩ : ∃ b, DirectSum.lof C ℤ (fun w => ↥(Limits.limit (tower G₂ F₂ hF₂ w))) v b =
      equiv G₂ F₂ hF₂ y := DirectSum.mem_summand.1 hy
  have hx2 : proj G₁ F₁ hF₁ u n x = limitProj G₁ F₁ hF₁ u n a := by
    refine congrArg (limitProj G₁ F₁ hF₁ u n) ?_
    change (equiv G₁ F₁ hF₁ x) u = a
    rw [← show _ = equiv G₁ F₁ hF₁ x from ha]
    exact DirectSum.of_eq_same _ _
  have hy2 : proj G₂ F₂ hF₂ v n y = limitProj G₂ F₂ hF₂ v n b := by
    refine congrArg (limitProj G₂ F₂ hF₂ v n) ?_
    change (equiv G₂ F₂ hF₂ y) v = b
    rw [← show _ = equiv G₂ F₂ hF₂ y from hb]
    exact DirectSum.of_eq_same _ _
  rw [hx2, hy2,
    bilinearMap_eq_limitBilinear G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v x y a b ha hb,
    proj_limitBilinear]

/-- The extended bilinear map agrees with the original one on the graded modules. -/
theorem bilinearMap_of (β : K₁ →ₗ[C] K₂ →ₗ[C] K₃) (c : ℤ)
    (hG : ∀ u v x y, x ∈ G₁ u → y ∈ G₂ v → β x y ∈ G₃ (u + v + c))
    (h₁ : ∀ n x y, x ∈ F₁ n → β x y ∈ F₃ n)
    (h₂ : ∀ n x y, y ∈ F₂ n → β x y ∈ F₃ n) (u v : ℤ) (x : G₁ u) (y : G₂ v) :
    bilinearMap G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ (of G₁ F₁ hF₁ u x)
        (of G₂ F₂ hF₂ v y) =
      of G₃ F₃ hF₃ (u + v + c) ⟨β x y, hG u v x y x.2 y.2⟩ := by
  apply ext_piece G₃ F₃ hF₃ (u + v + c)
    (bilinearMap_mem_piece G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v _ _
      (of_mem_piece G₁ F₁ hF₁ u x) (of_mem_piece G₂ F₂ hF₂ v y))
    (of_mem_piece G₃ F₃ hF₃ (u + v + c) _)
  intro n
  rw [proj_bilinearMap G₁ F₁ hF₁ G₂ F₂ hF₂ G₃ F₃ hF₃ β c hG h₁ h₂ u v _ _
      (of_mem_piece G₁ F₁ hF₁ u x) (of_mem_piece G₂ F₂ hF₂ v y), proj_of, proj_of, proj_of]
  rfl

end Bilinear

end HodgeAtoms.NativeFilteredGradedModuleCompletion

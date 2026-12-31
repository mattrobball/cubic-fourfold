module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.graded_subalgebra
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizeAffine
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.AnnihilatorSheaf
import StacksFrontier.AlgebraicGeometry.ModuleHomGlue.Basis

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry Opposite
open Scheme.Modules
open scoped MonObj TensorProduct

namespace HodgeAtoms

universe u

/-- Two morphisms out of a tensor product of sheaves of modules on a scheme are equal if they
agree on the pure tensors of sections over every affine open. -/
theorem tensor_hom_ext_affineOpens {X : Scheme.{u}} {F L G : X.Modules} (f g : F ⊗ L ⟶ G)
    (h : ∀ (W : X.affineOpens) (t : Γ(F, W.1)) (e : Γ(L, W.1)),
      f.app W.1 (tmulRight F e t) = g.app W.1 (tmulRight F e t)) :
    f = g := by
  have key : ∀ (U : X.Opens) (t : Γ(F, U)) (e : Γ(L, U)),
      f.app U (tmulRight F e t) = g.app U (tmulRight F e t) := by
    intro U t e
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, G.isSheaf⟩
      (fun W : {W : X.affineOpens // W.1 ≤ U} => W.1.1) U (fun W => homOfLE W.2) ?_ _ _
      fun W => ?_
    · intro x hx
      obtain ⟨W, hW, hxW, hWU⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hWU⟩, hxW⟩
    · have hnat (φ : F ⊗ L ⟶ G) :
          G.presheaf.map (homOfLE W.2).op (φ.app U (tmulRight F e t)) =
            φ.app W.1.1 (tmulRight F (L.presheaf.map (homOfLE W.2).op e)
              (F.presheaf.map (homOfLE W.2).op t)) := by
        rw [← map_tmulRight]
        exact (PresheafOfModules.naturality_apply φ.val (homOfLE W.2).op _).symm
      change G.presheaf.map (homOfLE W.2).op (f.app U (tmulRight F e t)) =
        G.presheaf.map (homOfLE W.2).op (g.app U (tmulRight F e t))
      rw [hnat, hnat]
      exact h W.1 _ _
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf) ?_
  refine PresheafOfModules.hom_ext fun U => ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun t e => ?_
  exact (congrArg (f.app U.unop) (tmulRight_apply F e t)).symm.trans
    ((key U.unop t e).trans (congrArg (g.app U.unop) (tmulRight_apply F e t)))

/-- Two morphisms out of the structure sheaf of a scheme are equal if they agree on the unit
section over every affine open. -/
theorem unit_hom_ext_affineOpens {X : Scheme.{u}} {G : X.Modules} (f g : 𝟙_ X.Modules ⟶ G)
    (h : ∀ W : X.affineOpens,
      f.app W.1 (1 : Γ(X, W.1)) = g.app W.1 (1 : Γ(X, W.1))) :
    f = g := by
  refine Stacks.AlgebraicGeometry.ModuleHomGlue.hom_ext_of_isBasis
    (B := fun W : X.affineOpens => W.1) (by simpa using X.isBasis_affineOpens) fun W s => ?_
  let r : Γ(X, W.1) := s
  have hs : s = r • (show Γ(𝟙_ X.Modules, W.1) from (1 : Γ(X, W.1))) := (mul_one r).symm
  rw [hs, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  exact congrArg (r • ·) (h W)

/-- Let `res n : M n ⟶ N n` and `emb n : B n ⟶ N n` be morphisms of quasi-coherent modules, where
`B` is a graded quasi-coherent algebra. If the local sections of `B` whose image in `N` comes from
`M` contain the unit and are closed under multiplication, then they are the sections of a graded
quasi-coherent subalgebra of `B`. -/
theorem exists_gradedSubalgebra_of_mem_image {Y : Scheme.{u}}
    (B : TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra Y)
    (M N : ℕ → Y.Modules) [∀ n, (M n).IsQuasicoherent] [∀ n, (N n).IsQuasicoherent]
    (res : ∀ n, M n ⟶ N n) (emb : ∀ n, B.obj.toMon.X n ⟶ N n)
    (hone : ∀ W : Y.affineOpens, ∃ a : Γ(M 0, W.1),
      (res 0).app W.1 a = (emb 0).app W.1 (B.obj.toMon.one.app W.1 (1 : Γ(Y, W.1))))
    (hmul : ∀ (W : Y.affineOpens) (i j : ℕ) (s : Γ(B.obj.toMon.X i, W.1))
      (t : Γ(B.obj.toMon.X j, W.1)),
      (∃ a, (res i).app W.1 a = (emb i).app W.1 s) →
      (∃ b, (res j).app W.1 b = (emb j).app W.1 t) →
      ∃ c, (res (i + j)).app W.1 c = (emb (i + j)).app W.1
        ((B.obj.toMon.mul i j).app W.1 (tmulRight (B.obj.toMon.X i) t s))) :
    ∃ (D : TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra Y) (φ : D ⟶ B),
      (∀ n, Mono (φ.hom.hom.hom n)) ∧
      ∀ (W : Y.affineOpens) (n : ℕ) (t : Γ(B.obj.toMon.X n, W.1)),
        t ∈ Set.range ((φ.hom.hom.hom n).app W.1) ↔
          ∃ a, (res n).app W.1 a = (emb n).app W.1 t := by
  have : ∀ n, (B.obj.toMon.X n).IsQuasicoherent := fun n =>
    inferInstanceAs (B.obj.X n).IsQuasicoherent
  let g : ∀ n, B.obj.toMon.X n ⟶ cokernel (res n) := fun n => emb n ≫ cokernel.π (res n)
  have hzero : ∀ (W : Y.affineOpens) (n : ℕ) (t : Γ(B.obj.toMon.X n, W.1)),
      (g n).app W.1 t = 0 ↔ ∃ a, (res n).app W.1 a = (emb n).app W.1 t := fun W n t =>
    Stacks.Algebraization.affine_sections_cokernel_exact (res n) W ((emb n).app W.1 t)
  have mem : ∀ (W : Y.affineOpens) (n : ℕ) (t : Γ(B.obj.toMon.X n, W.1)),
      t ∈ Set.range ((kernel.ι (g n)).app W.1) ↔ ∃ a, (res n).app W.1 a = (emb n).app W.1 t :=
    fun W n t =>
      (Stacks.Algebraization.sections_exact_kernel (g n) W.1 t).symm.trans (hzero W n t)
  have h1 : B.obj.toMon.one ≫ g 0 = 0 := by
    refine unit_hom_ext_affineOpens _ _ fun W => ?_
    exact (hzero W 0 _).2 (hone W)
  have h2 : ∀ i j, ((kernel.ι (g i) ⊗ₘ kernel.ι (g j)) ≫ B.obj.toMon.mul i j) ≫ g (i + j) =
      0 := by
    intro i j
    refine tensor_hom_ext_affineOpens _ _ fun W t e => ?_
    have h3 : (kernel.ι (g i) ⊗ₘ kernel.ι (g j)).app W.1 (tmulRight (kernel (g i)) e t) =
        tmulRight (B.obj.toMon.X i) ((kernel.ι (g j)).app W.1 e)
          ((kernel.ι (g i)).app W.1 t) := by
      rw [tmulRight_apply, tmulRight_apply]
      have h := congrArg (fun φ => φ.hom (t ⊗ₜ e))
        (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W.1)
          (kernel.ι (g i)) (kernel.ι (g j)))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
      exact h.symm
    change (g (i + j)).app W.1 ((B.obj.toMon.mul i j).app W.1
      ((kernel.ι (g i) ⊗ₘ kernel.ι (g j)).app W.1 (tmulRight (kernel (g i)) e t))) = 0
    rw [h3]
    exact (hzero W (i + j) _).2 (hmul W i j _ _ ((mem W i _).1 ⟨t, rfl⟩)
      ((mem W j _).1 ⟨e, rfl⟩))
  obtain ⟨D, hD, φ, hφ⟩ := exists_gradedSubalgebra B (fun n => kernel (g n))
    (fun n => kernel.ι (g n)) (kernel.lift (g 0) B.obj.toMon.one h1) (kernel.lift_ι _ _ _)
    (fun i j => kernel.lift (g (i + j))
      ((kernel.ι (g i) ⊗ₘ kernel.ι (g j)) ≫ B.obj.toMon.mul i j) (h2 i j))
    (fun i j => kernel.lift_ι _ _ _)
  have cast : ∀ {Z K B' : Y.Modules} (e : Z = K) (k : K ⟶ B') [Mono k] (U : Y.Opens),
      Mono (eqToHom e ≫ k) ∧ Set.range ((eqToHom e ≫ k).app U) = Set.range (k.app U) := by
    intro Z K B' e k _ U
    subst e
    rw [eqToHom_refl, Category.id_comp]
    exact ⟨inferInstance, rfl⟩
  have e : ∀ n, D.obj.toMon.X n = kernel (g n) := fun n => congrFun hD n
  have hφ' : ∀ n, φ.hom.hom.hom n = eqToHom (e n) ≫ kernel.ι (g n) := fun n => hφ n
  refine ⟨D, φ, fun n => ?_, fun W n t => ?_⟩
  · rw [hφ' n]
    exact (cast (e n) (kernel.ι (g n)) ⊤).1
  · rw [hφ' n, (cast (e n) (kernel.ι (g n)) W.1).2]
    exact mem W n t

end HodgeAtoms

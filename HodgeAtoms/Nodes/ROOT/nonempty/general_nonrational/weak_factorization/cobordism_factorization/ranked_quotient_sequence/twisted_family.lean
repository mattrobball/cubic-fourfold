module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.tensor_power_section_algebra
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_comparison
import TauCeti.AlgebraicGeometry.Modules.GlobalSections

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Scheme.Modules

universe v₁ v₂ u₁ u₂

namespace HodgeAtoms

/-- A strong monoidal functor carries the block decomposition of tensor powers to the block
decomposition of the tensor powers of the image. -/
private theorem map_tensorPowAddIso_comp_mapTensorPowIso
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (X : C) (m n : ℕ) :
    F.map (TauCeti.tensorPowAddIso X m n).hom ≫ (F.mapTensorPowIso X (n + m)).hom =
      Functor.OplaxMonoidal.δ F (TauCeti.tensorPow X m) (TauCeti.tensorPow X n) ≫
        ((F.mapTensorPowIso X m).hom ⊗ₘ (F.mapTensorPowIso X n).hom) ≫
        (TauCeti.tensorPowAddIso (F.obj X) m n).hom := by
  induction m with
  | zero =>
    have h : (F.mapTensorPowIso X 0).hom = Functor.OplaxMonoidal.η F := by
      rw [Functor.mapTensorPowIso_zero]
      rfl
    rw [TauCeti.tensorPowAddIso_zero, TauCeti.tensorPowAddIso_zero, h]
    change F.map (λ_ (TauCeti.tensorPow X n)).hom ≫ (F.mapTensorPowIso X n).hom =
      Functor.OplaxMonoidal.δ F (𝟙_ C) (TauCeti.tensorPow X n) ≫
        (Functor.OplaxMonoidal.η F ⊗ₘ (F.mapTensorPowIso X n).hom) ≫
        (λ_ (TauCeti.tensorPow (F.obj X) n)).hom
    rw [← Functor.OplaxMonoidal.left_unitality_hom, tensorHom_def]
    simp only [Category.assoc, leftUnitor_naturality]
  | succ m ih =>
    have h1 : F.map (TauCeti.tensorPowAddIso X (m + 1) n).hom ≫
          (F.mapTensorPowIso X (n + (m + 1))).hom =
        F.map (α_ X (TauCeti.tensorPow X m) (TauCeti.tensorPow X n)).hom ≫
          Functor.OplaxMonoidal.δ F X (TauCeti.tensorPow X m ⊗ TauCeti.tensorPow X n) ≫
          F.obj X ◁ (F.map (TauCeti.tensorPowAddIso X m n).hom ≫
            (F.mapTensorPowIso X (n + m)).hom) := by
      rw [TauCeti.tensorPowAddIso_succ_hom, F.map_comp, Category.assoc]
      congr 1
      change F.map (X ◁ (TauCeti.tensorPowAddIso X m n).hom) ≫
          (F.mapTensorPowIso X (n + m + 1)).hom = _
      rw [Functor.mapTensorPowIso_succ_hom, whiskerLeft_comp,
        ← Functor.OplaxMonoidal.δ_natural_right_assoc]
    rw [h1, ih, TauCeti.tensorPowAddIso_succ_hom, Functor.mapTensorPowIso_succ_hom]
    change _ = Functor.OplaxMonoidal.δ F (X ⊗ TauCeti.tensorPow X m) (TauCeti.tensorPow X n) ≫
      ((Functor.OplaxMonoidal.δ F X (TauCeti.tensorPow X m) ≫
          F.obj X ◁ (F.mapTensorPowIso X m).hom) ⊗ₘ (F.mapTensorPowIso X n).hom) ≫
        (α_ (F.obj X) (TauCeti.tensorPow (F.obj X) m) (TauCeti.tensorPow (F.obj X) n)).hom ≫
          F.obj X ◁ (TauCeti.tensorPowAddIso (F.obj X) m n).hom
    have h2 : (Functor.OplaxMonoidal.δ F X (TauCeti.tensorPow X m) ≫
          F.obj X ◁ (F.mapTensorPowIso X m).hom) ⊗ₘ (F.mapTensorPowIso X n).hom =
        Functor.OplaxMonoidal.δ F X (TauCeti.tensorPow X m) ▷ F.obj (TauCeti.tensorPow X n) ≫
          (F.obj X ◁ (F.mapTensorPowIso X m).hom ⊗ₘ (F.mapTensorPowIso X n).hom) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    rw [h2, Category.assoc, ← id_tensorHom (F.obj X) (F.mapTensorPowIso X m).hom,
      associator_naturality_assoc, Functor.OplaxMonoidal.associativity_assoc]
    simp only [id_tensorHom, whiskerLeft_comp]

private theorem pullbackTensorPowComparison_eq_mapTensorPowIso_hom {X Z : Scheme.{0}}
    (f : Z ⟶ X) (E : X.Modules) (d : ℕ) :
    pullbackTensorPowComparison f E d = ((pullback f).mapTensorPowIso E d).hom := by
  induction d with
  | zero =>
    rw [pullbackTensorPowComparison_zero, Functor.mapTensorPowIso_zero]
    rfl
  | succ d ih =>
    rw [pullbackTensorPowComparison_succ, Functor.mapTensorPowIso_succ_hom, ih]

/-- The pullback tensor-power comparisons commute with the multiplication of tensor powers. -/
private theorem pullbackTensorPowComparison_tensorMul {X Z : Scheme.{0}} (f : Z ⟶ X)
    (E : X.Modules) (m n : ℕ) :
    (pullback f).map (HilbertGraph.tensorMul E m n) ≫ pullbackTensorPowComparison f E (m + n) =
      Functor.OplaxMonoidal.δ (pullback f) (TauCeti.tensorPow E m) (TauCeti.tensorPow E n) ≫
        (pullbackTensorPowComparison f E m ⊗ₘ pullbackTensorPowComparison f E n) ≫
        HilbertGraph.tensorMul ((pullback f).obj E) m n := by
  have hcast : ∀ {i j : ℕ} (h : i = j),
      (pullback f).map (eqToHom (congrArg (TauCeti.tensorPow E) h)) ≫
          pullbackTensorPowComparison f E j =
        pullbackTensorPowComparison f E i ≫
          eqToHom (congrArg (TauCeti.tensorPow ((pullback f).obj E)) h) := by
    intro i j h
    subst h
    simp
  rw [HilbertGraph.tensorMul_def, HilbertGraph.tensorMul_def, Functor.map_comp,
    Category.assoc, hcast (Nat.add_comm n m)]
  simp only [pullbackTensorPowComparison_eq_mapTensorPowIso_hom]
  rw [← Category.assoc, map_tensorPowAddIso_comp_mapTensorPowIso]
  simp only [Category.assoc]

private theorem tensorPowMap_tensorMul {X : Scheme.{0}} {E E' : X.Modules} (φ : E ⟶ E')
    (m n : ℕ) :
    (TauCeti.tensorPowMap φ m ⊗ₘ TauCeti.tensorPowMap φ n) ≫ HilbertGraph.tensorMul E' m n =
      HilbertGraph.tensorMul E m n ≫ TauCeti.tensorPowMap φ (m + n) := by
  rw [HilbertGraph.tensorMul_def, HilbertGraph.tensorMul_def,
    TauCeti.tensorPowAddIso_hom_naturality_assoc, Category.assoc,
    TauCeti.tensorPowMap_eqToHom φ (Nat.add_comm n m)]

/-- The tensor product of multiplications by two global functions is multiplication by their
product. -/
private theorem globalSectionsSmul_tensorHom {X : Scheme.{0}} (M N : X.Modules)
    (r s : Γ(X, ⊤)) :
    (globalSectionsSmul M r ⊗ₘ globalSectionsSmul N s) = globalSectionsSmul (M ⊗ N) (r * s) := by
  refine TauCeti.SheafOfModules.tensor_hom_ext (R := X.sheaf) ?_
  refine (Functor.LaxMonoidal.μ_natural (SheafOfModules.forget _)
    (globalSectionsSmul M r) (globalSectionsSmul N s)).symm.trans ?_
  refine PresheafOfModules.hom_ext fun U => ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
  have hsm : ∀ (K : X.Modules) (t : Γ(X, ⊤)) (z : K.val.obj U),
      ((SheafOfModules.forget _).map (globalSectionsSmul K t)).app U z =
        X.presheaf.map (TopologicalSpace.Opens.leTop U.unop).op t • z := by
    intro K t z
    exact congrArg (fun (φ : Γ(K, U.unop) ⟶ Γ(K, U.unop)) => φ z)
      (globalSectionsSmul_app K t U.unop)
  change (Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U
      (((SheafOfModules.forget _).map (globalSectionsSmul M r)).app U x ⊗ₜ
        ((SheafOfModules.forget _).map (globalSectionsSmul N s)).app U y) =
    ((SheafOfModules.forget _).map (globalSectionsSmul (M ⊗ N) (r * s))).app U
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U (x ⊗ₜ y))
  refine (congrArg₂ (fun z w => (Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U
    (z ⊗ₜ w)) (hsm M r x) (hsm N s y)).trans (Eq.trans ?_ (hsm (M ⊗ N) (r * s) _).symm)
  refine Eq.trans ?_ (map_smul ((Functor.LaxMonoidal.μ (SheafOfModules.forget _) M N).app U).hom
    _ _)
  rw [map_mul]
  exact congrArg _ (TensorProduct.smul_tmul_smul _ _ x y)

/-- A family of isomorphisms between the two pullbacks of the tensor powers of a module which is
the tensor power of one isomorphism, scaled by the rank-one torus character of weight `-d r` in
degree `d`, respects the unit and the multiplication of tensor powers. -/
theorem characterTwistedFamily_unit_mul {X P : Scheme.{0}} {a q : P ⟶ X} (E : X.Modules)
    (φ : (pullback a).obj E ≅ (pullback q).obj E)
    {R : Type} [CommRing R]
    (g : P ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))).left) (r : ℤ)
    (ψ : ∀ d : ℕ, (pullback a).obj (TauCeti.tensorPow E d) ≅
      (pullback q).obj (TauCeti.tensorPow E d))
    (hψ : ∀ (d : ℕ) (U : P.Opens)
      (m : Γ((pullback a).obj (TauCeti.tensorPow E d), U)),
      (pullbackTensorPowComparison q E d).app U ((ψ d).hom.app U m) =
        rankOneTorusCharacterOnOpen g U (-((d : ℤ) * r)) •
          (TauCeti.tensorPowMap φ.hom d).app U ((pullbackTensorPowComparison a E d).app U m)) :
    ((ψ 0).hom : (pullback a).obj (𝟙_ X.Modules) ⟶ (pullback q).obj (𝟙_ X.Modules)) ≫
        Functor.OplaxMonoidal.η (pullback q) = Functor.OplaxMonoidal.η (pullback a) ∧
      ∀ m n : ℕ,
        (pullback a).map (HilbertGraph.tensorMul E m n) ≫ (ψ (m + n)).hom =
          Functor.OplaxMonoidal.δ (pullback a) (TauCeti.tensorPow E m)
              (TauCeti.tensorPow E n) ≫
            ((ψ m).hom ⊗ₘ (ψ n).hom) ≫
            inv (Functor.OplaxMonoidal.δ (pullback q) (TauCeti.tensorPow E m)
              (TauCeti.tensorPow E n)) ≫
            (pullback q).map (HilbertGraph.tensorMul E m n) := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Γ(P, ⊤),
      c = fun d : ℕ => rankOneTorusCharacterOnOpen g ⊤ (-((d : ℤ) * r)) := ⟨_, rfl⟩
  have hres : ∀ (U : P.Opens) (b : ℤ), rankOneTorusCharacterOnOpen g U b =
      P.presheaf.map U.leTop.op (rankOneTorusCharacterOnOpen g ⊤ b) := by
    intro U b
    have h := rankOneTorusCharacterOnOpen_comp (𝟙 P) g U b
    rw [Category.id_comp] at h
    simpa using h
  have hmor : ∀ d : ℕ, (ψ d).hom ≫ pullbackTensorPowComparison q E d =
      (pullbackTensorPowComparison a E d ≫ TauCeti.tensorPowMap φ.hom d) ≫
        globalSectionsSmul _ (c d) := by
    intro d
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext m
    refine (hψ d U m).trans ?_
    rw [hres, hc, Scheme.Modules.Hom.comp_app, globalSectionsSmul_app]
    rfl
  have hc0 : c 0 = 1 := by
    simp [hc, rankOneTorusCharacterOnOpen_zero]
  have hcadd : ∀ m n : ℕ, c (m + n) = c m * c n := by
    intro m n
    have h : -(((m + n : ℕ) : ℤ) * r) = -((m : ℤ) * r) + -((n : ℤ) * r) := by
      push_cast
      ring
    simp only [hc]
    rw [h, rankOneTorusCharacterOnOpen_add]
  constructor
  · have h := hmor 0
    rw [pullbackTensorPowComparison_zero, pullbackTensorPowComparison_zero, hc0,
      globalSectionsSmul_one, TauCeti.tensorPowMap_zero] at h
    exact h.trans ((Category.comp_id _).trans (Category.comp_id _))
  · intro m n
    rw [← cancel_mono (pullbackTensorPowComparison q E (m + n))]
    have hL : ((pullback a).map (HilbertGraph.tensorMul E m n) ≫ (ψ (m + n)).hom) ≫
          pullbackTensorPowComparison q E (m + n) =
        Functor.OplaxMonoidal.δ (pullback a) (TauCeti.tensorPow E m) (TauCeti.tensorPow E n) ≫
          ((pullbackTensorPowComparison a E m ≫ TauCeti.tensorPowMap φ.hom m) ⊗ₘ
            (pullbackTensorPowComparison a E n ≫ TauCeti.tensorPowMap φ.hom n)) ≫
          HilbertGraph.tensorMul ((pullback q).obj E) m n ≫
          globalSectionsSmul _ (c m * c n) := by
      rw [Category.assoc, hmor, Category.assoc, ← Category.assoc ((pullback a).map _),
        pullbackTensorPowComparison_tensorMul]
      simp only [Category.assoc]
      rw [← reassoc_of% (tensorPowMap_tensorMul φ.hom m n), hcadd,
        tensorHom_comp_tensorHom_assoc]
    have hR : (Functor.OplaxMonoidal.δ (pullback a) (TauCeti.tensorPow E m)
              (TauCeti.tensorPow E n) ≫ ((ψ m).hom ⊗ₘ (ψ n).hom) ≫
            inv (Functor.OplaxMonoidal.δ (pullback q) (TauCeti.tensorPow E m)
              (TauCeti.tensorPow E n)) ≫
            (pullback q).map (HilbertGraph.tensorMul E m n)) ≫
          pullbackTensorPowComparison q E (m + n) =
        Functor.OplaxMonoidal.δ (pullback a) (TauCeti.tensorPow E m) (TauCeti.tensorPow E n) ≫
          ((pullbackTensorPowComparison a E m ≫ TauCeti.tensorPowMap φ.hom m) ⊗ₘ
            (pullbackTensorPowComparison a E n ≫ TauCeti.tensorPowMap φ.hom n)) ≫
          HilbertGraph.tensorMul ((pullback q).obj E) m n ≫
          globalSectionsSmul _ (c m * c n) := by
      simp only [Category.assoc]
      rw [pullbackTensorPowComparison_tensorMul, IsIso.inv_hom_id_assoc,
        tensorHom_comp_tensorHom_assoc, hmor, hmor, ← tensorHom_comp_tensorHom_assoc,
        globalSectionsSmul_tensorHom, globalSectionsSmul_naturality]
    exact hL.trans hR.symm

end HodgeAtoms

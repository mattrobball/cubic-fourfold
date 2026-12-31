module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import StacksFrontier.RingTheory.Koszul.Defs
public import StacksFrontier.RingTheory.Koszul.FlatBaseChange
public import StacksFrontier.RingTheory.Koszul.Augmentation
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.quotientBaseChange.api

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The image of the span of a family under a ring map is the span of the image family. -/
theorem idealMap_span_range {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B) {r : ℕ}
    (f : Fin r → A) :
    Ideal.map q (Ideal.span (Set.range f)) = Ideal.span (Set.range fun i => q (f i)) := by
  rw [Ideal.map_span, show (fun i => q (f i)) = q ∘ f from rfl, Set.range_comp]

/-- Extension of scalars along a ring map is an additive functor. -/
instance extendScalarsAdditive {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B) :
    (ModuleCat.extendScalars.{u, u, u} q).Additive :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} q).left_adjoint_additive

/-- The span of a family is contained in the comap of the span of its image. -/
theorem span_range_le_comap {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    {r : ℕ} (f : Fin r → A) :
    Ideal.span (Set.range f) ≤ (Ideal.span (Set.range fun i => q (f i))).comap q := by
  rw [← idealMap_span_range q f]
  exact (Ideal.map_le_iff_le_comap (f := q) (I := Ideal.span (Set.range f))).mp le_rfl

/-- The base-change isomorphism of the quotient `A ⧸ Ideal.span (Set.range f)` under a ring map,
as an isomorphism from the extension of scalars of the plain quotient module to the quotient
module of the image ideal. Built from the project's `quotientSpanBaseChange` by transporting
through the `ULift` equivalence on both sides. -/
noncomputable def quotientSpanBaseChangeIso {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    {r : ℕ} (f : Fin r → A) :
    (ModuleCat.extendScalars q).obj (ModuleCat.of A (A ⧸ Ideal.span (Set.range f))) ≅
      ModuleCat.of B (B ⧸ Ideal.span (Set.range fun i => q (f i))) :=
  have hIJ : Ideal.span (Set.range f) ≤
      (Ideal.span (Set.range fun i => q (f i))).comap q := span_range_le_comap q f
  have hJ : Ideal.span (Set.range fun i => q (f i)) =
      Ideal.map q (Ideal.span (Set.range f)) := (idealMap_span_range q f).symm
  haveI := HodgeAtoms.quotientSpanBaseChange_isIso q (Ideal.span (Set.range f))
    (Ideal.span (Set.range fun i => q (f i))) hIJ hJ
  (ModuleCat.extendScalars q).mapIso (ULift.moduleEquiv.symm.toModuleIso :
      ModuleCat.of A (A ⧸ Ideal.span (Set.range f)) ≅
        ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range f)))) ≪≫
    asIso (HodgeAtoms.quotientSpanBaseChange q (Ideal.span (Set.range f))
      (Ideal.span (Set.range fun i => q (f i))) hIJ) ≪≫
      (ULift.moduleEquiv.toModuleIso :
        ModuleCat.of B (ULift.{u} (B ⧸ Ideal.span (Set.range fun i => q (f i)))) ≅
          ModuleCat.of B (B ⧸ Ideal.span (Set.range fun i => q (f i))))

/-- The base-change isomorphism of the quotient, on a pure tensor. -/
theorem quotientSpanBaseChangeIso_apply {A B : Type u} [CommRing A] [CommRing B] (q : A →+* B)
    {r : ℕ} (f : Fin r → A) (s : B) (x : A ⧸ Ideal.span (Set.range f)) :
    (quotientSpanBaseChangeIso q f).hom (s ⊗ₜ[A] x) =
      s • Ideal.quotientMap (Ideal.span (Set.range fun i => q (f i))) q
        (span_range_le_comap q f) x := by
  have hq := HodgeAtoms.quotientSpanBaseChange_tmul q (Ideal.span (Set.range f))
    (Ideal.span (Set.range fun i => q (f i))) (span_range_le_comap q f) s (ULift.up x)
  show (ULift.moduleEquiv.toModuleIso.hom
      ((HodgeAtoms.quotientSpanBaseChange q (Ideal.span (Set.range f))
          (Ideal.span (Set.range fun i => q (f i))) (span_range_le_comap q f)).hom
        (s ⊗ₜ[A] ULift.up x))) = _
  rw [show (HodgeAtoms.quotientSpanBaseChange q (Ideal.span (Set.range f))
        (Ideal.span (Set.range fun i => q (f i))) (span_range_le_comap q f)).hom
        (s ⊗ₜ[A] ULift.up x) =
      s • ULift.up (Ideal.quotientMap (Ideal.span (Set.range fun i => q (f i))) q
        (span_range_le_comap q f) x) from hq]
  rfl

/-- The tensor of the generator of the zeroth exterior power with `a` spans the degree-zero
piece: every element is a scalar multiple of `ιMulti A 0 (fun i => i.elim0)`. -/
theorem zeroEquiv_symm_one {A : Type u} [CommRing A] {r : ℕ} :
    (exteriorPower.zeroEquiv A (Fin r → A)).symm 1 =
      exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)) := by
  have h := exteriorPower.zeroEquiv_ιMulti (R := A) (M := Fin r → A) (fun i => i.elim0)
  rw [← h, LinearEquiv.symm_apply_apply]

/-- The exterior-power base change for the Koszul terms, chosen once and for all. -/
noncomputable def extPowBaseChangeIso {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] {r : ℕ} (n : ℕ) :
    (B ⊗[A] (⋀[A]^n (Fin r → A))) ≃ₗ[B] (⋀[B]^n (Fin r → B)) :=
  Classical.choose (Stacks.KoszulC.extPow_baseChange_natEquiv (R := A) (S := B) (r := r) n)

/-- The chosen base change sends the base change of the generator to the generator. -/
theorem extPowBaseChangeIso_pinning {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] {r : ℕ} (n : ℕ) (v : Fin n → (Fin r → A)) :
    extPowBaseChangeIso (A := A) (B := B) (r := r) n
        (1 ⊗ₜ[A] exteriorPower.ιMulti A n v) =
      exteriorPower.ιMulti B n (fun i j => algebraMap A B (v i j)) :=
  Classical.choose_spec
    (Stacks.KoszulC.extPow_baseChange_natEquiv (R := A) (S := B) (r := r) n) v

/-- Extension of scalars carries the Koszul complex of a sequence to the Koszul complex of its
image, as an isomorphism of chain complexes. -/
noncomputable def koszulSeqComplexExtendScalarsIso {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) {r : ℕ} (f : Fin r → A) :
    ((ModuleCat.extendScalars q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (Stacks.Koszul.seqComplex f) ≅
      Stacks.Koszul.seqComplex fun j => q (f j) :=
  letI : Algebra A B := q.toAlgebra
  let F := ModuleCat.extendScalars q
  let e₀ : ∀ n : ℕ, (F.obj (ModuleCat.of A (⋀[A]^n (Fin r → A))) : Type u) ≃ₗ[B]
      (B ⊗[A] (⋀[A]^n (Fin r → A))) := fun n =>
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  HomologicalComplex.Hom.isoOfComponents
    (fun n => ((e₀ n).trans (extPowBaseChangeIso (A := A) (B := B) (r := r) n)).toModuleIso)
    (by
      intro i j hij
      obtain rfl : j + 1 = i := hij
      simp only [Functor.mapHomologicalComplex_obj_d, Stacks.Koszul.seqComplex_d]
      apply ModuleCat.ExtendScalars.hom_ext
      intro z
      change Stacks.Koszul.d (Stacks.Koszul.seqDual fun k => q (f k)) j
          (extPowBaseChangeIso (A := A) (B := B) (r := r) (j + 1) (1 ⊗ₜ[A] z)) =
        extPowBaseChangeIso (A := A) (B := B) (r := r) j
          (1 ⊗ₜ[A] Stacks.Koszul.d (Stacks.Koszul.seqDual f) j z)
      exact (Stacks.KoszulC.d_baseChange_comm f
        (fun n => extPowBaseChangeIso (A := A) (B := B) (r := r) n)
        (fun n v => extPowBaseChangeIso_pinning (A := A) (B := B) (r := r) n v) j z).symm)

/-- The base-change isomorphism on the single-degree target of the Koszul augmentation:
the extension of scalars of the single-degree quotient, compared with the single-degree of the
base-changed quotient via the base-change isomorphism of the quotient module. -/
noncomputable def augmentationBaseChangeIso {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) {r : ℕ} (f : Fin r → A) :
    ((ModuleCat.extendScalars q).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        ((ChainComplex.single₀ (ModuleCat.{u} A)).obj
          (ModuleCat.of A (A ⧸ Ideal.span (Set.range f)))) ≅
      (ChainComplex.single₀ (ModuleCat.{u} B)).obj
        (ModuleCat.of B (B ⧸ Ideal.span (Set.range fun i => q (f i)))) :=
  (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars q)
      (ComplexShape.down ℕ) 0).app
      (ModuleCat.of A (A ⧸ Ideal.span (Set.range f))) ≪≫
    (ChainComplex.single₀ (ModuleCat.{u} B)).mapIso (quotientSpanBaseChangeIso q f)

/-- The augmentation is compatible with base change: the square of comparison maps of the
Koszul resolutions commutes. -/
theorem augmentation_map_baseChangeIso {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) {r : ℕ} (f : Fin r → A) :
    ((ModuleCat.extendScalars q).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (Stacks.Koszul.koszulAugmentation f) ≫ (augmentationBaseChangeIso q f).hom =
      (koszulSeqComplexExtendScalarsIso q f).hom ≫
        Stacks.Koszul.koszulAugmentation (fun j => q (f j)) := by
  letI : Algebra A B := q.toAlgebra
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n = 0
  · subst n
    apply ModuleCat.hom_ext
    let F₁ := ModuleCat.Hom.hom
      (((((ModuleCat.extendScalars q).mapHomologicalComplex (ComplexShape.down ℕ)).map
          (Stacks.Koszul.koszulAugmentation f)) ≫ (augmentationBaseChangeIso q f).hom).f 0)
    let F₂ := ModuleCat.Hom.hom
      (((koszulSeqComplexExtendScalarsIso q f).hom ≫
          Stacks.Koszul.koszulAugmentation fun j => q (f j)).f 0)
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      change F₁ (x + y) = F₂ (x + y)
      exact (map_add F₁ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add F₂ x y).symm)
    | tmul s z =>
      let s' : B := s
      have hz : z = (exteriorPower.zeroEquiv A (Fin r → A) z) •
          (exteriorPower.zeroEquiv A (Fin r → A)).symm 1 := by
        apply (exteriorPower.zeroEquiv A (Fin r → A)).injective
        rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
      rw [hz, zeroEquiv_symm_one (A := A) (r := r)]
      set a := exteriorPower.zeroEquiv A (Fin r → A) z with ha
      have key_left : ∀ (t : B) (c : A),
          (quotientSpanBaseChangeIso q f).hom
              (t ⊗ₜ[A] (Submodule.mkQ (Ideal.span (Set.range f))
                (exteriorPower.zeroEquiv A (Fin r → A)
                  ((exteriorPower.zeroEquiv A (Fin r → A)).symm c)))) =
            t • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q c) := by
        intro t c
        rw [LinearEquiv.apply_symm_apply]
        rw [quotientSpanBaseChangeIso_apply]
        rw [show (Submodule.mkQ (Ideal.span (Set.range f))) c =
            Ideal.Quotient.mk (Ideal.span (Set.range f)) c from rfl, Ideal.quotientMap_mk]
      have key_right : ∀ (t : B) (c : A),
          Submodule.mkQ (Ideal.span (Set.range fun i => q (f i)))
              (exteriorPower.zeroEquiv B (Fin r → B)
                (t • extPowBaseChangeIso (A := A) (B := B) (r := r) 0
                  ((1 : B) ⊗ₜ[A] (c • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))))) =
            t • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q c) := by
        intro t c
        have h₅ : (1 : B) ⊗ₜ[A] (c • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))) =
            q c ⊗ₜ[A] exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)) := by
          have e1 : c • (1 : B) = q c := by
            rw [Algebra.smul_def, mul_one]; rfl
          rw [← e1, TensorProduct.smul_tmul c (1 : B)
            (exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))]
        have h₆ : q c ⊗ₜ[A] exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)) =
            q c • ((1 : B) ⊗ₜ[A] exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))) :=
          TensorProduct.tmul_eq_smul_one_tmul (q c)
            (exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))
        have h₇ : extPowBaseChangeIso (A := A) (B := B) (r := r) 0
            ((1 : B) ⊗ₜ[A] exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))) =
            (exteriorPower.zeroEquiv B (Fin r → B)).symm 1 := by
          rw [zeroEquiv_symm_one (A := B) (r := r), extPowBaseChangeIso_pinning]
          congr 1
          funext i
          exact Fin.elim0 i
        rw [h₅, h₆, map_smul (extPowBaseChangeIso (A := A) (B := B) (r := r) 0) (q c), h₇,
          map_smul (exteriorPower.zeroEquiv B (Fin r → B)) t,
          map_smul (exteriorPower.zeroEquiv B (Fin r → B)) (q c),
          LinearEquiv.apply_symm_apply, smul_eq_mul (q c) (1 : B), mul_one, smul_eq_mul t (q c)]
        change Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (t * q c) =
          t • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q c)
        rw [map_mul]
        rfl
      have e_A : (ModuleCat.Hom.hom ((((ModuleCat.extendScalars q).mapHomologicalComplex
            (ComplexShape.down ℕ)).map (Stacks.Koszul.koszulAugmentation f)).f 0))
          (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))) =
          s ⊗ₜ[A] (Submodule.mkQ (Ideal.span (Set.range f)) a) := by
        rw [CategoryTheory.Functor.mapHomologicalComplex_map_f,
          Stacks.Koszul.koszulAugmentation_f_zero (A := A) (r := r) (f := f)]
        show s ⊗ₜ[A] (Submodule.mkQ (Ideal.span (Set.range f))
          ((exteriorPower.zeroEquiv A (Fin r → A))
            (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))))) = _
        rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
      have e_id : (ModuleCat.Hom.hom (((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.extendScalars q) (ComplexShape.down ℕ) 0).app
          (ModuleCat.of A (A ⧸ Ideal.span (Set.range f)))).hom.f 0))
          (s ⊗ₜ[A] (Submodule.mkQ (Ideal.span (Set.range f)) a)) =
          s ⊗ₜ[A] (Submodule.mkQ (Ideal.span (Set.range f)) a) := by
        show (ModuleCat.Hom.hom (((HomologicalComplex.singleMapHomologicalComplex
          (ModuleCat.extendScalars q) (ComplexShape.down ℕ) 0).hom.app
          (ModuleCat.of A (A ⧸ Ideal.span (Set.range f)))).f 0)) _ = _
        rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
        simp [ChainComplex.single₀ObjXSelf]
        rfl
      have e_L : (ModuleCat.Hom.hom (((((ModuleCat.extendScalars q).mapHomologicalComplex
            (ComplexShape.down ℕ)).map (Stacks.Koszul.koszulAugmentation f)) ≫
              (augmentationBaseChangeIso q f).hom).f 0))
          (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))) =
          s' • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q a) := by
        rw [HomologicalComplex.comp_f, ModuleCat.hom_comp]
        change (ModuleCat.Hom.hom ((augmentationBaseChangeIso q f).hom.f 0))
            (ModuleCat.Hom.hom ((((ModuleCat.extendScalars q).mapHomologicalComplex
              (ComplexShape.down ℕ)).map (Stacks.Koszul.koszulAugmentation f)).f 0)
              (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))))) =
          s' • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q a)
        rw [e_A]
        unfold augmentationBaseChangeIso
        rw [CategoryTheory.Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp]
        change (ModuleCat.Hom.hom (((ChainComplex.single₀ (ModuleCat.{u} B)).mapIso
              (quotientSpanBaseChangeIso q f)).hom.f 0))
            (ModuleCat.Hom.hom (((HomologicalComplex.singleMapHomologicalComplex
              (ModuleCat.extendScalars q) (ComplexShape.down ℕ) 0).app
              (ModuleCat.of A (A ⧸ Ideal.span (Set.range f)))).hom.f 0)
              (s ⊗ₜ[A] (Submodule.mkQ (Ideal.span (Set.range f)) a))) =
          s' • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q a)
        rw [e_id,
          CategoryTheory.Functor.mapIso_hom, ChainComplex.single₀_map_f_zero]
        exact (quotientSpanBaseChangeIso_apply q f s' _).trans (by
          rw [show (Submodule.mkQ (Ideal.span (Set.range f))) a =
              Ideal.Quotient.mk (Ideal.span (Set.range f)) a from rfl, Ideal.quotientMap_mk])
      have h₅' : (1 : B) ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))) =
          q a ⊗ₜ[A] exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)) := by
        have e1 : a • (1 : B) = q a := by
          rw [Algebra.smul_def, mul_one]; rfl
        rw [← e1, TensorProduct.smul_tmul a (1 : B)
          (exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))]
      have h₇' : extPowBaseChangeIso (A := A) (B := B) (r := r) 0
          (1 ⊗ₜ[A] exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))) =
          (exteriorPower.zeroEquiv B (Fin r → B)).symm 1 := by
        rw [zeroEquiv_symm_one (A := B) (r := r), extPowBaseChangeIso_pinning]
        congr 1
        funext i
        exact Fin.elim0 i
      have e_x : s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))) =
          s' • (q a • ((1 : B) ⊗ₜ[A] exteriorPower.ιMulti A 0
            (fun i : Fin 0 => (i.elim0 : Fin r → A)))) := by
        show s' ⊗ₜ[A] (a • exteriorPower.ιMulti A 0
            (fun i : Fin 0 => (i.elim0 : Fin r → A))) = _
        rw [TensorProduct.tmul_eq_smul_one_tmul s'
            (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))),
          h₅', TensorProduct.tmul_eq_smul_one_tmul (q a)
            (exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))]
      have e_img : extPowBaseChangeIso (A := A) (B := B) (r := r) 0
          (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))) =
          s' • (q a • (exteriorPower.zeroEquiv B (Fin r → B)).symm 1) := by
        have himg := congrArg (extPowBaseChangeIso (A := A) (B := B) (r := r) 0) e_x
        rw [map_smul (extPowBaseChangeIso (A := A) (B := B) (r := r) 0) s',
          map_smul (extPowBaseChangeIso (A := A) (B := B) (r := r) 0) (q a), h₇'] at himg
        exact himg
      have e_comp : (ModuleCat.Hom.hom ((koszulSeqComplexExtendScalarsIso q f).hom.f 0))
          (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))) =
          extPowBaseChangeIso (A := A) (B := B) (r := r) 0
            (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))) := by
        unfold koszulSeqComplexExtendScalarsIso
        rfl
      have e_k : (ModuleCat.Hom.hom ((koszulSeqComplexExtendScalarsIso q f).hom.f 0))
          (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))) =
          s' • (q a • (exteriorPower.zeroEquiv B (Fin r → B)).symm 1) :=
        e_comp.trans e_img
      have e_R : (ModuleCat.Hom.hom (((koszulSeqComplexExtendScalarsIso q f).hom ≫
            Stacks.Koszul.koszulAugmentation (fun j => q (f j))).f 0))
          (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A)))) =
          s' • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q a) := by
        rw [HomologicalComplex.comp_f, ModuleCat.hom_comp]
        change (ModuleCat.Hom.hom ((Stacks.Koszul.koszulAugmentation (fun j => q (f j))).f 0))
            (ModuleCat.Hom.hom ((koszulSeqComplexExtendScalarsIso q f).hom.f 0)
              (s ⊗ₜ[A] (a • exteriorPower.ιMulti A 0 (fun i : Fin 0 => (i.elim0 : Fin r → A))))) =
          s' • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q a)
        rw [congrArg (ModuleCat.Hom.hom ((Stacks.Koszul.koszulAugmentation (fun j => q (f j))).f 0)) e_k]
        rw [Stacks.Koszul.koszulAugmentation_f_zero (A := B) (r := r) (f := fun j => q (f j))]
        show Submodule.mkQ (Ideal.span (Set.range fun i => q (f i)))
            ((exteriorPower.zeroEquiv B (Fin r → B))
              (s' • (q a • (exteriorPower.zeroEquiv B (Fin r → B)).symm 1))) =
          s' • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q a)
        have hval : (exteriorPower.zeroEquiv B (Fin r → B))
            (s' • (q a • (exteriorPower.zeroEquiv B (Fin r → B)).symm 1)) = s' * q a := by
          rw [map_smul (exteriorPower.zeroEquiv B (Fin r → B)) s',
            map_smul (exteriorPower.zeroEquiv B (Fin r → B)) (q a),
            LinearEquiv.apply_symm_apply, smul_eq_mul (q a) (1 : B), mul_one,
            smul_eq_mul s' (q a)]
        rw [hval]
        change Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (s' * q a) =
          s' • Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q a)
        change Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (s' * q a) =
          Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) s' *
            Ideal.Quotient.mk (Ideal.span (Set.range fun i => q (f i))) (q a)
        rw [map_mul]
      exact e_L.trans e_R.symm
  · have hX : Limits.IsZero (((ChainComplex.single₀ (ModuleCat.{u} B)).obj
        (ModuleCat.of B (B ⧸ Ideal.span (Set.range fun i => q (f i))))).X n) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 _ n hn
    exact hX.eq_of_tgt _ _

end HodgeAtoms

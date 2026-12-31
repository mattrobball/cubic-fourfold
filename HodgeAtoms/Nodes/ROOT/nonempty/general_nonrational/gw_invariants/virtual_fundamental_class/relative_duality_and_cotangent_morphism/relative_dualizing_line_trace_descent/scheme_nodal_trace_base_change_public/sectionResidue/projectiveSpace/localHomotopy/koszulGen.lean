module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.quotient.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

/-- Positive-degree terms of the Koszul cochain complex `koszulCochain g` are zero. -/
theorem koszulCochain_isZero_pos {A : Type u} [CommRing A] {n : ℕ} (g : Fin n → A)
    (i : ℤ) (hi : 0 < i) : IsZero ((koszulCochain g).X i) := by
  rw [koszulCochain_def]
  exact HomologicalComplex.isZero_extend_X _ _ i fun k hk => by
    simp only [ComplexShape.embeddingDownNat_f] at hk
    omega

/-- In degree `0`, `koszulCochainAug g` sends the degree-0 exterior generator to `ULift.up 1`. -/
theorem koszulCochainAug_f_zero_ιMulti {A : Type u} [CommRing A] {n : ℕ} (g : Fin n → A)
    (s : Fin 0 → Fin n) :
    ((koszulCochainAug g).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom)
      ((koszulCochainXIso g (k := 0) (n := 0) rfl).inv
        (exteriorPower.ιMulti A 0 (fun k => Pi.single (s k) (1 : A)))) =
      ULift.up (1 : A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin n) g))) := by
  let Q := ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin n) g))))
  let aug := koszulAugmentationChainMap A (Fin n → A) (dotProductEquiv A (Fin n) g)
  have hcomp : (koszulCochainXIso g (k := 0) (n := 0) rfl).inv ≫
      (koszulCochainAug g).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 Q).hom =
      aug.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 Q).hom := by
    rw [koszulCochainAug_f_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [Iso.inv_hom_id, Category.comp_id]
  have h1 := ConcreteCategory.congr_hom hcomp
    (exteriorPower.ιMulti A 0 (fun k => Pi.single (s k) (1 : A)))
  refine h1.trans ?_
  rw [ChainComplex.single₀ObjXSelf, Iso.refl_hom, Category.comp_id]
  have haug0 : aug.f 0 = ModuleCat.ofHom {
      toFun := fun x : ⋀[A]^0 (Fin n → A) => ULift.up (koszulDegreeZeroAugmentation A (Fin n → A)
        (Ideal.span (Set.range (dotProductEquiv A (Fin n) g))) x)
      map_add' := by intro x y; apply ULift.ext; simp
      map_smul' := by intro a x; apply ULift.ext; simp } :=
    ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  rw [haug0]
  change ULift.up (koszulDegreeZeroAugmentation A (Fin n → A)
      (Ideal.span (Set.range (dotProductEquiv A (Fin n) g)))
      (exteriorPower.ιMulti A 0 (fun k => Pi.single (s k) (1 : A)))) = _
  apply ULift.ext
  simp only [koszulDegreeZeroAugmentation_def, LinearMap.comp_apply, Submodule.subtype_apply,
    AlgHom.toLinearMap_apply, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply,
    map_one]

/-- The differential of `koszulCochain g` from degree `-(q + 1)` to `-q` on a wedge of standard
basis vectors is the alternating contraction sum. -/
theorem koszulCochain_d_ιMulti {A : Type u} [CommRing A] {n : ℕ} (g : Fin n → A)
    (q : ℕ) (s : Fin (q + 1) → Fin n) :
    ((koszulCochain g).d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)))
      ((koszulCochainXIso g (k := q + 1) (n := -((q + 1 : ℕ) : ℤ)) rfl).inv
        (exteriorPower.ιMulti A (q + 1) (fun k => Pi.single (s k) (1 : A)))) =
      ∑ i : Fin (q + 1), ((-1 : A) ^ (i : ℕ) * g (s i)) •
        ((koszulCochainXIso g (k := q) (n := -(q : ℤ)) rfl).inv
          (exteriorPower.ιMulti A q (fun k => Pi.single (s (i.succAbove k)) (1 : A)))) := by
  let K := TauCeti.koszulComplex (dotProductEquiv A (Fin n) g)
  have hd_eq : (koszulCochainXIso g (k := q + 1) (n := -((q + 1 : ℕ) : ℤ)) rfl).inv ≫
      (koszulCochain g).d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)) =
      K.d (q + 1) q ≫ (koszulCochainXIso g (k := q) (n := -(q : ℤ)) rfl).inv := by
    have h := koszulCochain_def g
    rw [koszulCochainXIso_inv_eq, koszulCochainXIso_inv_eq]
    have hd_tr : ∀ {C₁ C₂ : CochainComplex (ModuleCat.{u} A) ℤ} (heq : C₁ = C₂) (i j : ℤ),
        eqToHom (congrArg (fun C => C.X i) heq).symm ≫ C₁.d i j =
          C₂.d i j ≫ eqToHom (congrArg (fun C => C.X j) heq).symm := by
      intro C₁ C₂ heq i j; subst heq; simp
    have hext : (K.extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f (q + 1) = -((q + 1 : ℕ) : ℤ) from rfl)).inv ≫
        (K.extend ComplexShape.embeddingDownNat).d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)) =
        K.d (q + 1) q ≫ (K.extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f q = -(q : ℤ) from rfl)).inv := by
      rw [HomologicalComplex.extend_d_eq (K := K) (e := ComplexShape.embeddingDownNat)
        (i' := -((q + 1 : ℕ) : ℤ)) (j' := -(q : ℤ)) (i := q + 1) (j := q) rfl rfl,
        Iso.inv_hom_id_assoc]
    rw [Category.assoc, hd_tr h, ← Category.assoc, hext, Category.assoc]
  let f : ⋀[A]^q (Fin n → A) →ₗ[A] (koszulCochain g).X (-(q : ℤ)) :=
    (koszulCochainXIso g (k := q) (n := -(q : ℤ)) rfl).inv.hom
  have h1 : ((koszulCochain g).d (-((q + 1 : ℕ) : ℤ)) (-(q : ℤ)))
      ((koszulCochainXIso g (k := q + 1) (n := -((q + 1 : ℕ) : ℤ)) rfl).inv
        (exteriorPower.ιMulti A (q + 1) (fun k => Pi.single (s k) (1 : A)))) =
      f ((K.d (q + 1) q).hom
        (exteriorPower.ιMulti A (q + 1) (fun k => Pi.single (s k) (1 : A)))) :=
    ConcreteCategory.congr_hom hd_eq
      (exteriorPower.ιMulti A (q + 1) (fun k => Pi.single (s k) (1 : A)))
  refine h1.trans ?_
  rw [TauCeti.koszulComplex_d_apply, TauCeti.koszulDifferential_ιMulti, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  have hdot : (dotProductEquiv A (Fin n) g) (Pi.single (s i) (1 : A)) = g (s i) := by
    simp [dotProductEquiv_apply_apply, dotProduct, Pi.single_apply]
  have hrem : i.removeNth (fun k => (Pi.single (s k) (1 : A) : Fin n → A)) =
      fun k => (Pi.single (s (i.succAbove k)) (1 : A) : Fin n → A) := by
    ext k j
    rfl
  rw [hdot, hrem]
  rfl

end HodgeAtoms

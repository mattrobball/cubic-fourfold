module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.FixedPointIdeal
public import TauCeti.Algebra.MonoidAlgebra.Antipode
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.AlgebraicGeometry.Group.Affine
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.transport_smul
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.affine_presentation

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti
open scoped MonObj CategoryTheory.Obj TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- A point `x` of an affine scheme with values in an affine scheme is fixed by a diagonalizable
group exactly when the functions of nontrivial weight vanish at `x`. -/
@[blueprint "HodgeAtoms.fixed_iff_fixedPointIdeal_le_ker"]
theorem fixed_iff_fixedPointIdeal_le_ker {R Λ : Type u} [CommRing R] [CommGroup Λ]
    {G W : Over (Spec (CommRingCat.of R))} [GrpObj G]
    (e : G ≅ ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X) [IsMonHom e.hom]
    [IsAffine W.left] [ModObj G W] :
    let A := Γ(W.left, ⊤)
    let alg : Algebra R A :=
      (W.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    ∀ (i : W ≅ (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)))
      [inst : ComoduleAlgebra R (MonoidAlgebra R Λ) A], i.hom.left = W.left.isoSpec.hom →
      ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A = ModObj.ofIso e i →
      ∀ (T : Over (Spec (CommRingCat.of R))) [IsAffine T.left] (x : T ⟶ W),
        (G ◁ x) ≫ γ[G, W] = snd G T ≫ x ↔
          Comodule.fixedPointIdeal R Λ A ≤ RingHom.ker x.left.appTop.hom := by
  intro A alg i inst hi hspec T hTaff x
  letI algC : Algebra R Γ(T.left, ⊤) :=
    (T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  letI instMon : MonObj ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
      (op (CommAlgCat.of R (MonoidAlgebra R Λ)))) :=
    inferInstanceAs (MonObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X)
  letI instSpec : ModObj ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R (MonoidAlgebra R Λ))))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) :=
    TauCeti.ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A
  obtain ⟨iT, hiT⟩ := HodgeAtoms.Stack.affine_over_presentation T
  have hcompf : T.hom.appTop = W.hom.appTop ≫ x.left.appTop := by
    rw [← Scheme.Hom.comp_appTop, Over.w x]
  let f : A →ₐ[R] Γ(T.left, ⊤) :=
    { toRingHom := x.left.appTop.hom
      commutes' := fun r => congrArg (fun p : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ(T.left, ⊤) =>
        p.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) hcompf.symm }
  have hSS : ∀ h : MonoidAlgebra R Λ,
      HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)
        (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ) h) = h :=
    fun h => MonoidAlgebra.antipode_antipode h
  have hkey : ∀ t : A ⊗[R] MonoidAlgebra R Λ,
      Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ))
          (AlgHom.id R Γ(T.left, ⊤))
        (Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))
          ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)).comp
            (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)))
          (fun _ _ => Commute.all _ _) t) =
        Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R Λ)) f
          (Algebra.TensorProduct.comm R A (MonoidAlgebra R Λ) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
        simp only [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, Algebra.TensorProduct.lift_tmul,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
          AlgHom.comp_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hSS]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hΦ2 : ∀ z : (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤),
      Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ))
          (AlgHom.id R Γ(T.left, ⊤))
        (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ))
          (AlgHom.id R Γ(T.left, ⊤)) z) = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul h c => simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hSS]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hcomm : ∀ t : A ⊗[R] MonoidAlgebra R Λ,
      Algebra.TensorProduct.comm R Γ(T.left, ⊤) (MonoidAlgebra R Λ)
          (Algebra.TensorProduct.map f (AlgHom.id R (MonoidAlgebra R Λ)) t) =
        Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R Λ)) f
          (Algebra.TensorProduct.comm R A (MonoidAlgebra R Λ) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          Algebra.TensorProduct.comm_tmul]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hCH : (∀ a, Algebra.TensorProduct.map f (AlgHom.id R (MonoidAlgebra R Λ))
        (Comodule.coact (R := R) (C := MonoidAlgebra R Λ) a) =
        f a ⊗ₜ[R] (1 : MonoidAlgebra R Λ)) ↔
      ∀ a, Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R Λ)) f
        (Algebra.TensorProduct.comm R A (MonoidAlgebra R Λ)
          (Comodule.coact (R := R) (C := MonoidAlgebra R Λ) a)) =
        (1 : MonoidAlgebra R Λ) ⊗ₜ[R] f a := by
    constructor
    · intro h a
      rw [← hcomm, h a, Algebra.TensorProduct.comm_tmul]
    · intro h a
      apply (Algebra.TensorProduct.comm R Γ(T.left, ⊤) (MonoidAlgebra R Λ)).injective
      rw [hcomm, h a, Algebra.TensorProduct.comm_tmul]
  have htwist_iff : (∀ a, Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))
        ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)).comp
          (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)))
        (fun _ _ => Commute.all _ _)
        (TauCeti.ComoduleAlgebra.coactAlgHom R (MonoidAlgebra R Λ) A a) =
        ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))) a) ↔
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
          (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op •
        (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
          (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op := by
    have h1 := TauCeti.ComoduleAlgebra.specModObj_smul_map R (MonoidAlgebra R Λ) A
      ((MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)) (Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))
      ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))
    constructor
    · intro h
      have hcomp : (Algebra.TensorProduct.lift
            ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))
            ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)).comp
              (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)))
            (fun _ _ => Commute.all _ _)).comp
          (TauCeti.ComoduleAlgebra.coactAlgHom R (MonoidAlgebra R Λ) A) =
          (Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)) := AlgHom.ext h
      refine h1.trans ?_
      rw [hcomp]
    · intro h
      letI : (AlgebraicGeometry.algSpec (CommRingCat.of R)).Faithful :=
        AlgebraicGeometry.algSpec.instFaithful (R := CommRingCat.of R)
      have h2 : (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CommAlgCat.ofHom ((Algebra.TensorProduct.lift
              ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))
              ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)).comp
                (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)))
              (fun _ _ => Commute.all _ _)).comp
            (TauCeti.ComoduleAlgebra.coactAlgHom R (MonoidAlgebra R Λ) A))).op =
          (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op :=
        h1.symm.trans h
      have h3 := congrArg (fun m : op (CommAlgCat.of R
            ((MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))) ⟶ op (CommAlgCat.of R A) =>
          m.unop.hom)
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map_injective h2)
      have hco : (Algebra.TensorProduct.lift
            ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))
            ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)).comp
              (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)))
            (fun _ _ => Commute.all _ _)).comp
          (TauCeti.ComoduleAlgebra.coactAlgHom R (MonoidAlgebra R Λ) A) =
          (Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)) := h3
      intro a
      exact DFunLike.congr_fun hco a
  have htwistH : (∀ a, Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))
        ((Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)).comp
          (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)))
        (fun _ _ => Commute.all _ _)
        (TauCeti.ComoduleAlgebra.coactAlgHom R (MonoidAlgebra R Λ) A a) =
        ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))) a) ↔
      ∀ a, Algebra.TensorProduct.map (AlgHom.id R (MonoidAlgebra R Λ)) f
        (Algebra.TensorProduct.comm R A (MonoidAlgebra R Λ)
          (Comodule.coact (R := R) (C := MonoidAlgebra R Λ) a)) =
        (1 : MonoidAlgebra R Λ) ⊗ₜ[R] f a := by
    constructor
    · intro h a
      have ha := congrArg (Algebra.TensorProduct.map
        (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)) (AlgHom.id R Γ(T.left, ⊤))) (h a)
      rw [hkey] at ha
      simpa [TauCeti.ComoduleAlgebra.coactAlgHom_apply] using ha
    · intro h a
      have hinj : Function.Injective (Algebra.TensorProduct.map
          (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)) (AlgHom.id R Γ(T.left, ⊤))) :=
        Function.LeftInverse.injective hΦ2
      apply hinj
      rw [hkey]
      simp only [TauCeti.ComoduleAlgebra.coactAlgHom_apply]
      rw [h a]
      simp [Algebra.TensorProduct.includeRight_apply]
  letI : (AlgebraicGeometry.algSpec (CommRingCat.of R)).Braided :=
    AlgebraicGeometry.braidedAlgSpec
  set τ : (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R ((MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))) ⟶ G ⊗ T :=
    CartesianMonoidalCategory.lift
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op ≫ e.inv)
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : Γ(T.left, ⊤) →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op ≫ iT.inv) with hτdef
  set σ : G ⊗ T ⟶ (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R ((MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))) :=
    (e.hom ⊗ₘ iT.hom) ≫ Functor.LaxMonoidal.μ
      (AlgebraicGeometry.algSpec (CommRingCat.of R))
      (op (CommAlgCat.of R (MonoidAlgebra R Λ))) (op (CommAlgCat.of R Γ(T.left, ⊤))) with hσdef
  have hiTf : iT.hom ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom f).op = x ≫ i.hom := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, hiT, hi, TauCeti.algSpec_map_left_ofAlgHom R f]
    exact Scheme.isoSpec_hom_naturality x.left
  have hiTfx : iT.inv ≫ x ≫ i.hom =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op := by
    apply (cancel_epi iT.hom).mp
    rw [← Category.assoc, iT.hom_inv_id, Category.id_comp]
    exact hiTf.symm
  have hτfst : τ ≫ fst G T =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op ≫ e.inv := by
    rw [hτdef]
    exact CartesianMonoidalCategory.lift_fst _ _
  have hτsnd : τ ≫ snd G T =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : Γ(T.left, ⊤) →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op ≫ iT.inv := by
    rw [hτdef]
    exact CartesianMonoidalCategory.lift_snd _ _
  have hτg : τ ≫ fst G T ≫ e.hom =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op := by
    rw [← Category.assoc, hτfst, Category.assoc, e.inv_hom_id]
    exact Category.comp_id _
  have hτy : τ ≫ snd G T ≫ x ≫ i.hom =
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op := by
    have hxR : (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
          (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : Γ(T.left, ⊤) →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op ≫
        (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom f).op =
        (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
          (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op :=
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map_comp
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : Γ(T.left, ⊤) →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op
        (CommAlgCat.ofHom f).op).symm
    simp only [← Category.assoc]
    rw [hτsnd]
    simp only [Category.assoc]
    rw [hiTfx]
    exact hxR
  have hσg : σ ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op = fst G T ≫ e.hom := by
    have hfst : (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op =
        CartesianMonoidalCategory.fst (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
          (op (CommAlgCat.of R Γ(T.left, ⊤))) := rfl
    calc σ ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op
        = (e.hom ⊗ₘ iT.hom) ≫ Functor.LaxMonoidal.μ
            (AlgebraicGeometry.algSpec (CommRingCat.of R))
            (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
            (op (CommAlgCat.of R Γ(T.left, ⊤))) ≫
          (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CartesianMonoidalCategory.fst (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
              (op (CommAlgCat.of R Γ(T.left, ⊤)))) := by
          rw [hσdef, hfst]
          simp only [Category.assoc]
      _ = fst G T ≫ e.hom := by
          rw [Functor.Monoidal.μ_fst, tensorHom_fst]
  have hσy : σ ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op =
      snd G T ≫ x ≫ i.hom := by
    have hsnd : (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op =
        CartesianMonoidalCategory.snd (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
            (op (CommAlgCat.of R Γ(T.left, ⊤))) ≫ (CommAlgCat.ofHom f).op := by
      have hsnd0 : (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight :
            Γ(T.left, ⊤) →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op =
          CartesianMonoidalCategory.snd (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
            (op (CommAlgCat.of R Γ(T.left, ⊤))) := rfl
      rw [CommAlgCat.ofHom_comp, CategoryTheory.op_comp, hsnd0]
    calc σ ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f : A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op
        = (e.hom ⊗ₘ iT.hom) ≫ Functor.LaxMonoidal.μ
            (AlgebraicGeometry.algSpec (CommRingCat.of R))
            (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
            (op (CommAlgCat.of R Γ(T.left, ⊤))) ≫
          (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CartesianMonoidalCategory.snd (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
              (op (CommAlgCat.of R Γ(T.left, ⊤)))) ≫
          (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CommAlgCat.ofHom f).op := by
          rw [hσdef, hsnd, Functor.map_comp]
          simp only [Category.assoc]
      _ = ((e.hom ⊗ₘ iT.hom) ≫ Functor.LaxMonoidal.μ
            (AlgebraicGeometry.algSpec (CommRingCat.of R))
            (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
            (op (CommAlgCat.of R Γ(T.left, ⊤))) ≫
          (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CartesianMonoidalCategory.snd (op (CommAlgCat.of R (MonoidAlgebra R Λ)))
              (op (CommAlgCat.of R Γ(T.left, ⊤))))) ≫
          (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CommAlgCat.ofHom f).op := by
          simp only [Category.assoc]
      _ = (snd G T ≫ iT.hom) ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CommAlgCat.ofHom f).op := by
          rw [Category.assoc (e.hom ⊗ₘ iT.hom) _ _, Functor.Monoidal.μ_snd]
          exact congrArg (· ≫ (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
            (CommAlgCat.ofHom f).op) (tensorHom_snd e.hom iT.hom)
      _ = snd G T ≫ x ≫ i.hom := by rw [Category.assoc, hiTf]
  have hpre : ∀ (D : Over (Spec (CommRingCat.of R)))
      (σd : D ⟶ (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R ((MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))))
      (g : (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R ((MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))) ⟶
        (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
          (op (CommAlgCat.of R (MonoidAlgebra R Λ))))
      (y : (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R ((MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))) ⟶
        (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))),
      σd ≫ (g • y) = (σd ≫ g) • (σd ≫ y) := by
    intro D σd g y
    rw [Hom.smul_def, Hom.smul_def, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have key : ((G ◁ x) ≫ γ[G, W] = snd G T ≫ x) ↔
      ∀ a, Algebra.TensorProduct.map f (AlgHom.id R (MonoidAlgebra R Λ))
        (Comodule.coact (R := R) (C := MonoidAlgebra R Λ) a) =
        f a ⊗ₜ[R] (1 : MonoidAlgebra R Λ) := by
    rw [hCH, ← htwistH, htwist_iff]
    constructor
    · intro hE
      change @SMul.smul _ _ (@CategoryTheory.Hom.instSMulHom _ _ _
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
          (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X inferInstance _
        (TauCeti.ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A) _) _ _ = _
      rw [hspec]
      apply (cancel_mono i.inv).mp
      erw [HodgeAtoms.Stack.ofIso_smul_point_inv e i, ← hτg, ← hτy]
      simp only [Category.assoc, e.hom_inv_id, i.hom_inv_id, Category.comp_id]
      rw [Hom.smul_def]
      have hlift : CartesianMonoidalCategory.lift (τ ≫ fst G T) (τ ≫ snd G T ≫ x) =
          τ ≫ (G ◁ x) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, whiskerLeft_fst]
        · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, whiskerLeft_snd]
      rw [hlift, Category.assoc, hE]
    · intro hgy
      have hpreσ := hpre (G ⊗ T) σ
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map
          (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft :
            MonoidAlgebra R Λ →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤))).op)
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map
          (CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.comp f :
            A →ₐ[R] (MonoidAlgebra R Λ) ⊗[R] Γ(T.left, ⊤)))).op)
      rw [hσg, hσy] at hpreσ
      have hσ3 := hpreσ.symm.trans (congrArg (σ ≫ ·) hgy)
      rw [hσy] at hσ3
      change @SMul.smul _ _ (@CategoryTheory.Hom.instSMulHom _ _ _
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
          (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X inferInstance _
        (TauCeti.ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A) _) _ _ = _ at hσ3
      rw [hspec] at hσ3
      have hσ4 := congrArg (· ≫ i.inv) hσ3
      erw [HodgeAtoms.Stack.ofIso_smul_point_inv e i] at hσ4
      simp only [Category.assoc, e.hom_inv_id, i.hom_inv_id, Category.comp_id] at hσ4
      rw [Hom.smul_def] at hσ4
      have hlift2 : CartesianMonoidalCategory.lift (fst G T) (snd G T ≫ x) = G ◁ x := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [CartesianMonoidalCategory.lift_fst, whiskerLeft_fst]
        · simp only [CartesianMonoidalCategory.lift_snd, whiskerLeft_snd]
      rw [hlift2] at hσ4
      exact hσ4
  rw [key]
  exact (TauCeti.Comodule.fixedPointIdeal_le_ker_iff (M := Λ) f).symm

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.transport_smul

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj CategoryTheory.Obj TensorProduct

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The spectrum of the group algebra of `Λ`, as a group over `Spec R`. -/
local notation "HSpec(" R ", " Λ ")" => ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
  (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X
/-- The global function of `HSpec(R, Λ)` given by a group element. -/
local notation "chr(" R ", " Λ "; " x ")" =>
  (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv (MonoidAlgebra.single (x : Λ) (1 : R))


/-- A diagonalizable group acts on a function of weight `χ` on an affine scheme through the
character `χ⁻¹`. -/
theorem action_appTop_of_mem_weightSpace {R Λ : Type u} [CommRing R] [CommGroup Λ]
    {G W : Over (Spec (CommRingCat.of R))} [GrpObj G] (e : G ≅ HSpec(R, Λ)) [IsMonHom e.hom]
    [IsAffine W.left] [ModObj G W] :
    let A := Γ(W.left, ⊤)
    let alg : Algebra R A :=
      (W.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    ∀ (i : W ≅ (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)))
      [inst : ComoduleAlgebra R (MonoidAlgebra R Λ) A], i.hom.left = W.left.isoSpec.hom →
      ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A = ModObj.ofIso e i →
      ∀ (χ : Λ) (b : A), b ∈ Comodule.weightSpace R Λ A χ →
        (γ[G, W]).left.appTop b =
          (fst G W).left.appTop (e.hom.left.appTop chr(R, Λ; χ⁻¹)) * (snd G W).left.appTop b := by
  intro A alg i inst hi hm χ b hb
  have hΓ : ∀ {C : CommRingCat.{u}} (s : C),
      (Scheme.ΓSpecIso C).hom ((Scheme.ΓSpecIso C).inv.hom s) = s := by
    intro C s
    have h := congrArg (fun φ : C ⟶ C => φ.hom s) (Scheme.ΓSpecIso C).inv_hom_id
    exact h
  have hΓinv : ∀ {C : CommRingCat.{u}} (s : Γ(Spec C, ⊤)),
      (Scheme.ΓSpecIso C).inv.hom ((Scheme.ΓSpecIso C).hom s) = s := by
    intro C s
    have h := congrArg (fun φ : Γ(Spec C, ⊤) ⟶ Γ(Spec C, ⊤) => φ.hom s)
      (Scheme.ΓSpecIso C).hom_inv_id
    exact h
  have hnat : ∀ {S₁ S₂ : Type u} [CommRing S₁] [CommRing S₂] (f : S₁ →+* S₂)
      (t : Γ(Spec (CommRingCat.of S₁), ⊤)),
      (Scheme.ΓSpecIso (CommRingCat.of S₂)).hom
        ((Spec.map (CommRingCat.ofHom f)).appTop.hom t) =
      f ((Scheme.ΓSpecIso (CommRingCat.of S₁)).hom t) := by
    intro S₁ S₂ _ _ f t
    have h := congrArg (fun φ : Γ(Spec (CommRingCat.of S₁), ⊤) ⟶ CommRingCat.of S₂ => φ.hom t)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))
    exact h
  have hcompapp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Γ(Z, ⊤)),
      (f ≫ g).appTop.hom s = f.appTop.hom (g.appTop.hom s) := by
    intro X Y Z f g s
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hleftinv : i.hom.left ≫ i.inv.left = 𝟙 W.left := by
    have h := congrArg Over.Hom.left i.hom_inv_id
    simpa [Over.comp_left] using h
  have hAinv : ∀ w : Γ(W.left, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom (i.inv.left.appTop.hom w) = w := by
    intro w
    have h3 : W.left.isoSpec.hom.appTop.hom (i.inv.left.appTop.hom w) = w := by
      have h4 := congrArg (fun φ : Γ(W.left, ⊤) ⟶ Γ(W.left, ⊤) => φ.hom w)
        (congrArg Scheme.Hom.appTop hleftinv)
      rw [Scheme.Hom.comp_appTop, hi, Scheme.Hom.id_appTop] at h4
      exact h4
    have h5 : W.left.isoSpec.hom.appTop.hom =
        (Scheme.ΓSpecIso Γ(W.left, ⊤)).hom.hom := by
      rw [Scheme.isoSpec_hom]
      congr 1
      exact Scheme.toSpecΓ_appTop W.left
    rw [h5] at h3
    exact h3
  set xA : A →ₐ[R] A ⊗[R] MonoidAlgebra R Λ := Algebra.TensorProduct.includeLeft with hxAdef
  set jH : MonoidAlgebra R Λ →ₐ[R] A ⊗[R] MonoidAlgebra R Λ :=
    Algebra.TensorProduct.includeRight with hjHdef
  set ψ : A →ₐ[R] A ⊗[R] MonoidAlgebra R Λ :=
    (Algebra.TensorProduct.lift xA (jH.comp (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)))
      (fun _ _ => Commute.all _ _)).comp
      (ComoduleAlgebra.coactAlgHom R (MonoidAlgebra R Λ) A) with hψdef
  have hψval : ψ b = xA b * jH (MonoidAlgebra.single χ⁻¹ (1 : R)) := by
    have hco := (Comodule.mem_weightSpace).mp hb
    have hS : HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)
        (MonoidAlgebra.single χ (1 : R)) = MonoidAlgebra.single χ⁻¹ (1 : R) := by
      simp [MonoidAlgebra.antipode_single]
    rw [hψdef]
    simp only [AlgHom.comp_apply, ComoduleAlgebra.coactAlgHom_apply, hco,
      Algebra.TensorProduct.lift_tmul, hS, hxAdef, hjHdef]
  set gHpt : (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R (A ⊗[R] MonoidAlgebra R Λ))) ⟶ HSpec(R, Λ) :=
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom jH).op with hgHdef
  set xX : (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R (A ⊗[R] MonoidAlgebra R Λ))) ⟶
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) :=
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom xA).op with hxXdef
  set xpt : (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R (A ⊗[R] MonoidAlgebra R Λ))) ⟶ W :=
    xX ≫ i.inv with hxptdef
  set gpt : (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R (A ⊗[R] MonoidAlgebra R Λ))) ⟶ G :=
    gHpt ≫ e.inv with hgptdef
  set y : (AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (op (CommAlgCat.of R (A ⊗[R] MonoidAlgebra R Λ))) ⟶ (MonoidalCategory.tensorObj G W) :=
    CartesianMonoidalCategory.lift gpt xpt with hydef
  have ht := HodgeAtoms.Stack.ofIso_smul_point_inv e i gHpt xX
  rw [← hm] at ht
  have hspec := ComoduleAlgebra.specModObj_smul_map R (MonoidAlgebra R Λ) A
    (A ⊗[R] MonoidAlgebra R Λ) jH xA
  rw [← hψdef] at hspec
  rw [← hgptdef, ← hxptdef, hgHdef, hxXdef, hspec] at ht
  have hLHS : (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).hom
      (y.left.appTop.hom ((γ[G, W]).left.appTop.hom b)) = ψ b := by
    have e1 : y.left.appTop.hom ((γ[G, W]).left.appTop.hom b) =
        (gpt • xpt).left.appTop.hom b := by
      rw [hydef, Hom.smul_def, Over.comp_left, hcompapp]
      rfl
    have e2 : (gpt • xpt).left.appTop.hom b =
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map
          (CommAlgCat.ofHom ψ).op).left.appTop.hom (i.inv.left.appTop.hom b) := by
      rw [← ht, Over.comp_left, hcompapp]
    have eψ : ((AlgebraicGeometry.algSpec (CommRingCat.of R)).map
          (CommAlgCat.ofHom ψ).op).left.appTop.hom (i.inv.left.appTop.hom b) =
        (Spec.map (CommRingCat.ofHom (↑ψ : A →+* A ⊗[R] MonoidAlgebra R Λ))).appTop.hom
          (i.inv.left.appTop.hom b) := by
      rw [TauCeti.algSpec_map_left_ofAlgHom]
      rfl
    have hnt := hnat (↑ψ : A →+* A ⊗[R] MonoidAlgebra R Λ) (i.inv.left.appTop.hom b)
    rw [e1, e2, eψ, hnt, hAinv b]
    rfl
  have hyfst : y.left ≫ (fst G W).left = gpt.left := by
    rw [hydef, ← Over.comp_left, CartesianMonoidalCategory.lift_fst]
  have hysnd : y.left ≫ (snd G W).left = xpt.left := by
    rw [hydef, ← Over.comp_left, CartesianMonoidalCategory.lift_snd]
  have hRHS : (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).hom
      (y.left.appTop.hom ((fst G W).left.appTop.hom (e.hom.left.appTop.hom chr(R, Λ; χ⁻¹)) *
        (snd G W).left.appTop.hom b)) =
      jH (MonoidAlgebra.single χ⁻¹ (1 : R)) * xA b := by
    simp only [map_mul]
    congr 1
    · have e1 : y.left.appTop.hom
          ((fst G W).left.appTop.hom (e.hom.left.appTop.hom chr(R, Λ; χ⁻¹))) =
          gpt.left.appTop.hom (e.hom.left.appTop.hom chr(R, Λ; χ⁻¹)) := by
        rw [← hcompapp, hyfst]
      have e2 : gpt.left.appTop.hom (e.hom.left.appTop.hom chr(R, Λ; χ⁻¹)) =
          (Spec.map (CommRingCat.ofHom (↑jH : MonoidAlgebra R Λ →+* A ⊗[R] MonoidAlgebra R Λ))).appTop.hom
            (e.inv.left.appTop.hom (e.hom.left.appTop.hom chr(R, Λ; χ⁻¹))) := by
        rw [hgptdef, hgHdef, Over.comp_left, TauCeti.algSpec_map_left_ofAlgHom, hcompapp]
        rfl
      have e3 : e.inv.left.appTop.hom (e.hom.left.appTop.hom chr(R, Λ; χ⁻¹)) =
          chr(R, Λ; χ⁻¹) := by
        have hid : e.inv.left ≫ e.hom.left = 𝟙 HSpec(R, Λ).left := by
          have h := congrArg Over.Hom.left e.inv_hom_id
          rw [Over.comp_left] at h
          exact h
        rw [← hcompapp, hid, Scheme.Hom.id_appTop]
        rfl
      have hnt := hnat (↑jH : MonoidAlgebra R Λ →+* A ⊗[R] MonoidAlgebra R Λ)
        (e.inv.left.appTop.hom (e.hom.left.appTop.hom chr(R, Λ; χ⁻¹)))
      rw [e1, e2, hnt, e3, hΓ]
      rfl
    · have e1 : y.left.appTop.hom ((snd G W).left.appTop.hom b) =
          xpt.left.appTop.hom b := by
        rw [← hcompapp, hysnd]
      have e2 : xpt.left.appTop.hom b =
          (Spec.map (CommRingCat.ofHom xA.toRingHom)).appTop.hom
            (i.inv.left.appTop.hom b) := by
        rw [hxptdef, hxXdef, Over.comp_left, TauCeti.algSpec_map_left_ofAlgHom, hcompapp]
        rfl
      have hnt := hnat xA.toRingHom (i.inv.left.appTop.hom b)
      rw [e1, e2, hnt, hAinv b, AlgHom.toRingHom_eq_coe, hxAdef]
      rfl
  letI algP : Algebra R Γ((MonoidalCategory.tensorObj G W).left, ⊤) :=
    (((MonoidalCategory.tensorObj G W).hom.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
  have hfstapp : ∀ s : Γ(Spec (CommRingCat.of R), ⊤),
      (fst G W).left.appTop.hom (G.hom.appTop.hom s) = (MonoidalCategory.tensorObj G W).hom.appTop.hom s := by
    intro s
    have h := congrArg
      (fun φ : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ((MonoidalCategory.tensorObj G W).left, ⊤) => φ.hom s)
      (congrArg Scheme.Hom.appTop (Over.w (fst G W)))
    rw [Scheme.Hom.comp_appTop] at h
    exact h
  have hsndapp : ∀ s : Γ(Spec (CommRingCat.of R), ⊤),
      (snd G W).left.appTop.hom (W.hom.appTop.hom s) = (MonoidalCategory.tensorObj G W).hom.appTop.hom s := by
    intro s
    have h := congrArg
      (fun φ : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ((MonoidalCategory.tensorObj G W).left, ⊤) => φ.hom s)
      (congrArg Scheme.Hom.appTop (Over.w (snd G W)))
    rw [Scheme.Hom.comp_appTop] at h
    exact h
  have hew : e.hom.left ≫ Spec.map
      (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R Λ))) = G.hom := by
    simpa [TauCeti.hopfSpec_obj_X_hom] using Over.w e.hom
  have hewapp : ∀ s : Γ(Spec (CommRingCat.of R), ⊤),
      e.hom.left.appTop.hom ((Spec.map
        (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R Λ)))).appTop.hom s) =
        G.hom.appTop.hom s := by
    intro s
    have h := congrArg (fun φ : Γ(Spec (CommRingCat.of R), ⊤) ⟶ Γ(G.left, ⊤) => φ.hom s)
      (congrArg Scheme.Hom.appTop hew)
    rw [Scheme.Hom.comp_appTop] at h
    exact h
  have hnatR : ∀ r : R, (Spec.map
        (CommRingCat.ofHom (algebraMap R (MonoidAlgebra R Λ)))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) =
      (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv.hom
        (algebraMap R (MonoidAlgebra R Λ) r) := by
    intro r
    have h1 := hnat (algebraMap R (MonoidAlgebra R Λ))
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
    rw [hΓ] at h1
    have h2 := congrArg
      (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv.hom h1
    rw [hΓinv] at h2
    exact h2
  let etaAlg : A →ₐ[R] Γ((MonoidalCategory.tensorObj G W).left, ⊤) :=
    { toRingHom := (snd G W).left.appTop.hom
      commutes' := by
        intro r
        show (snd G W).left.appTop.hom (W.hom.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) =
          (MonoidalCategory.tensorObj G W).hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
        exact hsndapp _ }
  let thetaAlg : MonoidAlgebra R Λ →ₐ[R] Γ((MonoidalCategory.tensorObj G W).left, ⊤) :=
    { toRingHom := (fst G W).left.appTop.hom.comp
        (e.hom.left.appTop.hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv.hom)
      commutes' := by
        intro r
        show (fst G W).left.appTop.hom (e.hom.left.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv.hom
              (algebraMap R (MonoidAlgebra R Λ) r))) =
          (MonoidalCategory.tensorObj G W).hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)
        rw [← hnatR r, hewapp, hfstapp] }
  set Φ : (A ⊗[R] MonoidAlgebra R Λ) →ₐ[R] Γ((MonoidalCategory.tensorObj G W).left, ⊤) :=
    Algebra.TensorProduct.lift etaAlg thetaAlg (fun _ _ => Commute.all _ _) with hΦdef
  have hΦL : ∀ a : A, Φ (xA a) = etaAlg a := by
    intro a
    rw [hΦdef, hxAdef, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.lift_tmul, map_one thetaAlg, mul_one]
  have hΦR : ∀ h : MonoidAlgebra R Λ, Φ (Algebra.TensorProduct.includeRight h) = thetaAlg h := by
    intro h
    rw [hΦdef, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.lift_tmul, map_one etaAlg, one_mul]
  set rmap : (MonoidalCategory.tensorObj G W).left ⟶ Spec (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ)) :=
    (MonoidalCategory.tensorObj G W).left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom Φ.toRingHom) with hrmapdef
  have hrmapappT : ∀ s : Γ(Spec (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ)), ⊤),
      rmap.appTop.hom s = Φ.toRingHom
        ((Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).hom s) := by
    intro s
    rw [hrmapdef, hcompapp, Scheme.toSpecΓ_appTop, hnat]
  haveI hisoG : IsIso e.hom.left :=
    ⟨⟨e.inv.left, by
      have h := congrArg Over.Hom.left e.hom_inv_id
      rw [Over.comp_left] at h
      exact h, by
      have h := congrArg Over.Hom.left e.inv_hom_id
      rw [Over.comp_left] at h
      exact h⟩⟩
  haveI : IsAffine G.left := by
    haveI : IsAffine HSpec(R, Λ).left := by
      rw [TauCeti.hopfSpec_obj_X_left]
      infer_instance
    exact IsAffine.of_isIso e.hom.left
  have hcomp1 : rmap ≫ gpt.left = (fst G W).left := by
    apply AlgebraicGeometry.ext_of_isAffine
    apply CommRingCat.hom_ext
    apply DFunLike.ext
    intro u
    rw [hcompapp, hrmapappT]
    have e2 : gpt.left.appTop.hom u =
        (Spec.map (CommRingCat.ofHom (↑jH : MonoidAlgebra R Λ →+* A ⊗[R] MonoidAlgebra R Λ))).appTop.hom
          (e.inv.left.appTop.hom u) := by
      rw [hgptdef, hgHdef, Over.comp_left, TauCeti.algSpec_map_left_ofAlgHom, hcompapp]
      rfl
    have e3 : (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).hom
        (gpt.left.appTop.hom u) =
        jH.toRingHom ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).hom
          (e.inv.left.appTop.hom u)) := by
      have hnt := hnat (↑jH : MonoidAlgebra R Λ →+* A ⊗[R] MonoidAlgebra R Λ) (e.inv.left.appTop.hom u)
      rw [e2, hnt]
      rfl
    trans Φ.toRingHom (jH.toRingHom ((Scheme.ΓSpecIso
      (CommRingCat.of (MonoidAlgebra R Λ))).hom (e.inv.left.appTop.hom u)))
    · exact congrArg Φ.toRingHom e3
    rw [AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, hjHdef]
    show Φ (Algebra.TensorProduct.includeRight
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).hom
          (e.inv.left.appTop.hom u))) =
      (fst G W).left.appTop.hom u
    rw [hΦR]
    show (fst G W).left.appTop.hom (e.hom.left.appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).inv.hom
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra R Λ))).hom
            (e.inv.left.appTop.hom u)))) =
      (fst G W).left.appTop.hom u
    rw [hΓinv, ← hcompapp e.hom.left e.inv.left u]
    have hid : e.hom.left ≫ e.inv.left = 𝟙 G.left := by
      have h := congrArg Over.Hom.left e.hom_inv_id
      rw [Over.comp_left] at h
      exact h
    rw [hid, Scheme.Hom.id_appTop]
    rfl
  have hcomp2 : rmap ≫ xpt.left = (snd G W).left := by
    apply AlgebraicGeometry.ext_of_isAffine
    apply CommRingCat.hom_ext
    apply DFunLike.ext
    intro w
    rw [hcompapp, hrmapappT]
    have e2 : xpt.left.appTop.hom w =
        (Spec.map (CommRingCat.ofHom xA.toRingHom)).appTop.hom
          (i.inv.left.appTop.hom w) := by
      rw [hxptdef, hxXdef, Over.comp_left, TauCeti.algSpec_map_left_ofAlgHom, hcompapp]
      rfl
    have e3 : (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).hom
        (xpt.left.appTop.hom w) =
        xA.toRingHom ((Scheme.ΓSpecIso (CommRingCat.of A)).hom
          (i.inv.left.appTop.hom w)) := by
      have hnt := hnat xA.toRingHom (i.inv.left.appTop.hom w)
      rw [e2, hnt]
    trans Φ.toRingHom (xA.toRingHom ((Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (i.inv.left.appTop.hom w)))
    · exact congrArg Φ.toRingHom e3
    rw [AlgHom.toRingHom_eq_coe, AlgHom.toRingHom_eq_coe, hAinv w]
    show Φ (xA w) = (snd G W).left.appTop.hom w
    rw [hΦL]
    rfl
  have hret : rmap ≫ y.left = 𝟙 (MonoidalCategory.tensorObj G W).left := by
    have hfstleft : (fst G W).left = Limits.pullback.fst G.hom W.hom := rfl
    have hsndleft : (snd G W).left = Limits.pullback.snd G.hom W.hom := rfl
    show rmap ≫ y.left = 𝟙 (Limits.pullback G.hom W.hom)
    apply Limits.pullback.hom_ext
    · rw [← hfstleft, Category.assoc, hyfst, hcomp1]
      exact (Category.id_comp _).symm
    · rw [← hsndleft, Category.assoc, hysnd, hcomp2]
      exact (Category.id_comp _).symm
  have hinjY : Function.Injective y.left.appTop.hom := by
    intro a₁ a₂ h
    have hleft : ∀ a : Γ((MonoidalCategory.tensorObj G W).left, ⊤), rmap.appTop.hom (y.left.appTop.hom a) = a := by
      intro a
      have h2 := congrArg (fun φ : Γ((MonoidalCategory.tensorObj G W).left, ⊤) ⟶ Γ((MonoidalCategory.tensorObj G W).left, ⊤) => φ.hom a)
        (congrArg Scheme.Hom.appTop hret)
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h2
      exact h2
    have h3 := congrArg rmap.appTop.hom h
    rwa [hleft a₁, hleft a₂] at h3
  apply hinjY
  have hinjΓ : Function.Injective
      (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).hom.hom := by
    intro a₁ a₂ h
    have h2 := congrArg
      (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).inv.hom h
    rwa [hΓinv, hΓinv] at h2
  apply hinjΓ
  show (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).hom
      (y.left.appTop.hom ((γ[G, W]).left.appTop.hom b)) =
    (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[R] MonoidAlgebra R Λ))).hom
      (y.left.appTop.hom ((fst G W).left.appTop.hom (e.hom.left.appTop.hom chr(R, Λ; χ⁻¹)) *
        (snd G W).left.appTop.hom b))
  rw [hLHS, hRHS, hψval]
  exact mul_comm _ _

end HodgeAtoms

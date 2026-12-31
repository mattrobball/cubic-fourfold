module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
import TauCeti.CategoryTheory.Monoidal.Mod.Faithful
public import TauCeti.Algebra.HopfAlgebra.Antipode
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import HodgeAtoms.Nodes.Concepts.affine_diagonalizable_torsor_retraction
public import HodgeAtoms.Nodes.Concepts.affine_diagonalizable_torsor_retraction_naturality
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_map.api
import StacksFrontier.AlgebraicGeometry.FormalSpace.SpectrumEssentiallySurjective
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.ClosedSubspaceChartRings
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.AffineFppfFaithfullyFlat

public section

universe u

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory

open scoped CategoryTheory.Obj TensorProduct

namespace HodgeAtoms

/-- Comultiplication in the group algebra of the rank-one character lattice is cocommutative. -/
theorem comul_comm_monoidAlgebra_gen {R : Type u} [CommRing R] {Λ : Type u} [CommGroup Λ]
    (x : MonoidAlgebra R Λ) :
    TensorProduct.comm R _ _ (Coalgebra.comul x) = Coalgebra.comul x := by
  induction x using MonoidAlgebra.induction with
  | zero => simp
  | single_add m r x _ _ ih =>
    have h1 : MonoidAlgebra.single m r = r • MonoidAlgebra.single m 1 := by
      simp [MonoidAlgebra.smul_single]
    have hpure : TensorProduct.comm R _ _
        (Coalgebra.comul (MonoidAlgebra.single m r)) =
        Coalgebra.comul (MonoidAlgebra.single m r) := by
      rw [h1]
      simp only [map_smul, MonoidAlgebra.comul_single, Bialgebra.comul_one,
        Algebra.TensorProduct.one_def, TensorProduct.map_tmul, TensorProduct.comm_tmul]
    simp only [map_add, ih, hpure]

/-- Antipode commutes with comultiplication in the group algebra of the rank-one character lattice. -/
theorem antipode_comul_monoidAlgebra_gen {R : Type u} [CommRing R] {Λ : Type u} [CommGroup Λ]
    (x : MonoidAlgebra R Λ) :
    Coalgebra.comul (HopfAlgebra.antipode R x) =
      TensorProduct.map (HopfAlgebra.antipode R) (HopfAlgebra.antipode R)
        (Coalgebra.comul x) :=
  (TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply x).trans
    (congrArg _ (comul_comm_monoidAlgebra_gen x))

open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory in
/-- The scalar action of a module object on an affine chart, pulled back along `algSpec`, is an algebra map `A → H ⊗ A` satisfying the counit and coassociativity laws of a left coaction. -/
theorem exists_modObj_theta_gen {R : Type u} [CommRing R] {Λ : Type u} [CommGroup Λ]
    {A : Type u} [CommRing A] [Algebra R A]
    [(AlgebraicGeometry.algSpec (CommRingCat.of R)).Braided]
    [(AlgebraicGeometry.algSpec (CommRingCat.of R)).Faithful]
    [(AlgebraicGeometry.algSpec (CommRingCat.of R)).Full]
    [given : ModObj ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ))))
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R A)))] :
    ∃ (mod0 : ModObj (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))
        (Opposite.op (CommAlgCat.of R A))),
      letI := mod0
      ∃ (θ : A →ₐ[R] MonoidAlgebra R Λ ⊗[R] A),
        (AlgebraicGeometry.algSpec (CommRingCat.of R)).modObjObj
            (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))
            (Opposite.op (CommAlgCat.of R A)) = given ∧
        θ = (γ[(Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ))),
          Opposite.op (CommAlgCat.of R A)]).unop.hom ∧
        (∀ a, Algebra.TensorProduct.map (Bialgebra.counitAlgHom R _) (AlgHom.id R A) (θ a) =
          1 ⊗ₜ[R] a) ∧
        (∀ a, Algebra.TensorProduct.map (Bialgebra.comulAlgHom R _) (AlgHom.id R A) (θ a) =
          (TensorProduct.assoc R _ _ A).symm
            (Algebra.TensorProduct.map (AlgHom.id R _) θ (θ a))) ∧
        (AlgebraicGeometry.algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom θ).op =
          CategoryTheory.Functor.OplaxMonoidal.δ (AlgebraicGeometry.algSpec (CommRingCat.of R))
              (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))
              (Opposite.op (CommAlgCat.of R A)) ≫
            γ[((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
              (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))),
              ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R A)))] := by
  set smul0 := (AlgebraicGeometry.algSpec (CommRingCat.of R)).preimage (CategoryTheory.Functor.OplaxMonoidal.δ (AlgebraicGeometry.algSpec (CommRingCat.of R))
    (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))
    (Opposite.op (CommAlgCat.of R A)) ≫
    γ[((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
      (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))),
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R A)))]) with hsmul0
  have h_smul : (AlgebraicGeometry.algSpec (CommRingCat.of R)).map smul0 = CategoryTheory.Functor.OplaxMonoidal.δ (AlgebraicGeometry.algSpec (CommRingCat.of R))
      (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))
      (Opposite.op (CommAlgCat.of R A)) ≫
      γ[((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj
        (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))),
        ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R A)))] :=
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).map_preimage _
  letI mod0 : ModObj (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))
      (Opposite.op (CommAlgCat.of R A)) :=
    (AlgebraicGeometry.algSpec (CommRingCat.of R)).modObjOfFaithful _ _ smul0 h_smul
  refine ⟨mod0, smul0.unop.hom, ?_, ?_, ?_, ?_, ?_⟩
  · exact (AlgebraicGeometry.algSpec (CommRingCat.of R)).modObjObj_modObjOfFaithful _ _ smul0 h_smul
  · simp [Functor.modObjOfFaithful_smul]
  · intro a
    have h := congrArg Opposite.unop
      (ModObj.one_smul_self (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))
        (Opposite.op (CommAlgCat.of R A)))
    have h2 := congrArg (fun f => f.hom a) h
    simp only [Functor.modObjOfFaithful_smul] at h2
    change (Algebra.TensorProduct.map (Bialgebra.counitAlgHom R _) (AlgHom.id R A))
        (smul0.unop.hom a) = 1 ⊗ₜ[R] a at h2
    exact h2
  · intro a
    have h := congrArg Opposite.unop
      (ModObj.mul_smul_self (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))
        (Opposite.op (CommAlgCat.of R A)))
    have h2 := congrArg (fun f => f.hom a) h
    simp only [Functor.modObjOfFaithful_smul] at h2
    change (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R _) (AlgHom.id R A))
          (smul0.unop.hom a) =
        (TensorProduct.assoc R _ _ A).symm
          ((Algebra.TensorProduct.map (AlgHom.id R _) smul0.unop.hom) (smul0.unop.hom a)) at h2
    exact h2
  · have hop : (CommAlgCat.ofHom smul0.unop.hom).op = smul0 := by
      apply Quiver.Hom.unop_inj
      simp [CommAlgCat.ofHom_hom]
    rw [hop]
    exact h_smul

/-- A left coaction `θ` for the rank-one character lattice gives a comodule-algebra structure by `(id ⊗ antipode) ∘ comm ∘ θ`. -/
theorem exists_comoduleAlgebra_of_theta_gen {R : Type u} [CommRing R] {Λ : Type u} [CommGroup Λ]
    {A : Type u} [CommRing A] [Algebra R A]
    (θ : A →ₐ[R] MonoidAlgebra R Λ ⊗[R] A)
    (hcounit : ∀ a, Algebra.TensorProduct.map (Bialgebra.counitAlgHom R _) (AlgHom.id R A) (θ a) =
      1 ⊗ₜ[R] a)
    (hmul : ∀ a, Algebra.TensorProduct.map (Bialgebra.comulAlgHom R _) (AlgHom.id R A) (θ a) =
      (TensorProduct.assoc R _ _ A).symm
        (Algebra.TensorProduct.map (AlgHom.id R _) θ (θ a))) :
    ∃ inst : TauCeti.ComoduleAlgebra R (MonoidAlgebra R Λ) A,
      ∀ a, letI := inst
        TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R Λ) a =
        (Algebra.TensorProduct.map (AlgHom.id R A)
          (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)))
          ((Algebra.TensorProduct.comm R (MonoidAlgebra R Λ) A) (θ a)) := by
  classical
  set H := MonoidAlgebra R Λ with hHdef
  set slit := (HopfAlgebra.antipodeAlgHom R H).toLinearMap with hslit
  have hantipode : ∀ x : H, slit x = HopfAlgebra.antipode R x := fun x => rfl
  set ρ : A →ₐ[R] A ⊗[R] H :=
    (Algebra.TensorProduct.map (AlgHom.id R A) (HopfAlgebra.antipodeAlgHom R H)).comp
      ((Algebra.TensorProduct.comm R H A).toAlgHom.comp θ) with hρdef
  set ρmap : H ⊗[R] A →ₗ[R] A ⊗[R] H :=
    (TensorProduct.map LinearMap.id slit).comp (TensorProduct.comm R H A).toLinearMap with hρmapdef
  have hρlin : ρ.toLinearMap = ρmap.comp θ.toLinearMap := by
    ext a
    simp only [hρdef, hρmapdef, hslit, AlgHom.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.coe_coe]
    rfl
  have keylin_h : ∀ (h : H) (t : H ⊗[R] A),
      TensorProduct.assoc R A H H ((ρmap t) ⊗ₜ[R] (HopfAlgebra.antipodeAlgHom R H h)) =
        TensorProduct.comm R (H ⊗[R] H) A ((TensorProduct.map (TensorProduct.map slit slit) LinearMap.id)
          ((TensorProduct.map (TensorProduct.comm R H H) LinearMap.id)
            ((TensorProduct.assoc R H H A).symm (h ⊗ₜ[R] t)))) := by
    intro h t
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp [hρmapdef, hslit]
    | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hs, ht]
  have keylin : ∀ t : H ⊗[R] A,
      TensorProduct.assoc R A H H ((TensorProduct.map ρ.toLinearMap LinearMap.id) (ρmap t)) =
        TensorProduct.comm R (H ⊗[R] H) A ((TensorProduct.map (TensorProduct.map slit slit) LinearMap.id)
          ((TensorProduct.map (TensorProduct.comm R H H) LinearMap.id)
            ((TensorProduct.assoc R H H A).symm ((TensorProduct.map LinearMap.id θ.toLinearMap) t)))) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul h r =>
      simp only [TensorProduct.map_tmul, hρmapdef, TensorProduct.comm_tmul, hρlin,
        LinearMap.comp_apply, hslit, AlgHom.toLinearMap_apply]
      exact keylin_h h (θ r)
    | add s t hs ht => simp only [map_add, hs, ht]
  have hflipΔ : ∀ t : H ⊗[R] A,
      (TensorProduct.map (TensorProduct.comm R H H) LinearMap.id)
          ((TensorProduct.map Coalgebra.comul LinearMap.id) t) =
        (TensorProduct.map Coalgebra.comul LinearMap.id) t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul h r =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      exact congrArg (· ⊗ₜ[R] r) (comul_comm_monoidAlgebra_gen h)
    | add s t hs ht => simp only [map_add, hs, ht]
  have hΔS : ∀ t : H ⊗[R] A,
      (TensorProduct.map (TensorProduct.map slit slit) LinearMap.id)
          ((TensorProduct.map Coalgebra.comul LinearMap.id) t) =
        (TensorProduct.map Coalgebra.comul LinearMap.id) ((TensorProduct.map slit LinearMap.id) t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul h r =>
      simp only [TensorProduct.map_tmul, hantipode]
      congr 1
      exact (antipode_comul_monoidAlgebra_gen h).symm
    | add s t hs ht => simp only [map_add, hs, ht]
  have hcommΔ : ∀ t : H ⊗[R] A,
      TensorProduct.comm R (H ⊗[R] H) A ((TensorProduct.map Coalgebra.comul LinearMap.id) t) =
        (TensorProduct.map LinearMap.id Coalgebra.comul) (TensorProduct.comm R H A t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul h r => simp [TensorProduct.map_tmul, TensorProduct.comm_tmul]
    | add s t hs ht => simp only [map_add, hs, ht]
  have hcommS : ∀ t : H ⊗[R] A,
      TensorProduct.comm R H A ((TensorProduct.map slit LinearMap.id) t) =
        (TensorProduct.map LinearMap.id slit) (TensorProduct.comm R H A t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul h r => simp [TensorProduct.map_tmul, TensorProduct.comm_tmul]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine ⟨{ ({ coact := ρ.toLinearMap, coassoc := ?_, lTensor_counit_comp_coact := ?_ } :
      TauCeti.Comodule R H A) with
    coact_one := map_one ρ, coact_mul := fun a b => map_mul ρ a b }, ?_⟩
  · apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply]
    change TensorProduct.assoc R A H H ((TensorProduct.map ρ.toLinearMap LinearMap.id) (ρ.toLinearMap a)) =
      (TensorProduct.map LinearMap.id Coalgebra.comul) (ρ.toLinearMap a)
    have hmul_a := hmul a
    change (TensorProduct.map Coalgebra.comul LinearMap.id) (θ a) =
      (TensorProduct.assoc R H H A).symm ((TensorProduct.map LinearMap.id θ.toLinearMap) (θ a)) at hmul_a
    calc TensorProduct.assoc R A H H ((TensorProduct.map ρ.toLinearMap LinearMap.id) (ρ.toLinearMap a))
        = TensorProduct.comm R (H ⊗[R] H) A ((TensorProduct.map (TensorProduct.map slit slit) LinearMap.id)
            ((TensorProduct.map (TensorProduct.comm R H H) LinearMap.id)
              ((TensorProduct.assoc R H H A).symm ((TensorProduct.map LinearMap.id θ.toLinearMap) (θ a))))) := by
          rw [hρlin]
          exact keylin (θ a)
      _ = TensorProduct.comm R (H ⊗[R] H) A ((TensorProduct.map (TensorProduct.map slit slit) LinearMap.id)
            ((TensorProduct.map Coalgebra.comul LinearMap.id) (θ a))) := by
          rw [← hmul_a, hflipΔ]
      _ = TensorProduct.comm R (H ⊗[R] H) A ((TensorProduct.map Coalgebra.comul LinearMap.id)
            ((TensorProduct.map slit LinearMap.id) (θ a))) := by
          rw [hΔS]
      _ = (TensorProduct.map LinearMap.id Coalgebra.comul)
            (TensorProduct.comm R H A ((TensorProduct.map slit LinearMap.id) (θ a))) := by
          rw [hcommΔ]
      _ = (TensorProduct.map LinearMap.id Coalgebra.comul) (ρ.toLinearMap a) := by
          rw [hcommS, hρlin]
          rfl
  · apply LinearMap.ext
    intro a
    simp only [LinearMap.comp_apply]
    change (TensorProduct.map LinearMap.id Coalgebra.counit) (ρ.toLinearMap a) = a ⊗ₜ[R] (1 : R)
    have keyc : ∀ t : H ⊗[R] A, (TensorProduct.map LinearMap.id Coalgebra.counit) (ρmap t) =
        TensorProduct.comm R R A
          ((TensorProduct.map (Bialgebra.counitAlgHom R H).toLinearMap LinearMap.id) t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul h r =>
        simp only [hρmapdef, LinearMap.comp_apply]
        change (TensorProduct.map LinearMap.id Coalgebra.counit)
            ((TensorProduct.map LinearMap.id slit) (TensorProduct.comm R H A (h ⊗ₜ[R] r))) = _
        simp only [TensorProduct.map_tmul, TensorProduct.comm_tmul,
          hantipode, HopfAlgebra.counit_antipode, LinearMap.id_apply, Bialgebra.counitAlgHom_apply]
        rfl
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [hρlin]
    simp only [LinearMap.comp_apply]
    rw [keyc]
    have hc := hcounit a
    change (TensorProduct.map (Bialgebra.counitAlgHom R H).toLinearMap LinearMap.id) (θ.toLinearMap a) =
      1 ⊗ₜ[R] a at hc
    rw [hc]
    simp [TensorProduct.comm_tmul]
  · intro a
    rfl

open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

/-- Every module-object action of the rank-one split torus on an affine chart is the
native `specModObj` action of a comodule-algebra structure: the coaction is recovered
from the action through the extracted left coaction by flipping and applying the
antipode, and the two antipodes cancel. -/
theorem exists_comoduleAlgebra_specModObj_eq_gen {R : Type u} [CommRing R] {Λ : Type u} [CommGroup Λ]
    {A : Type u} [CommRing A] [Algebra R A]
    (m : ModObj ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X
      ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R A)))) :
    ∃ inst : TauCeti.ComoduleAlgebra R (MonoidAlgebra R Λ) A,
      @TauCeti.ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A
        _ _ _ _ _ inst = m := by
  letI : (AlgebraicGeometry.algSpec (CommRingCat.of R)).Braided :=
    AlgebraicGeometry.braidedAlgSpec
  letI : (AlgebraicGeometry.algSpec (CommRingCat.of R)).Faithful :=
    AlgebraicGeometry.algSpec.instFaithful
  letI : (AlgebraicGeometry.algSpec (CommRingCat.of R)).Full :=
    AlgebraicGeometry.algSpec.instFull
  letI : ModObj ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)))) ((AlgebraicGeometry.algSpec (CommRingCat.of R)).obj (Opposite.op (CommAlgCat.of R A))) := m
  obtain ⟨mod0, θ, hF, hθ, hcounit, hmul, hmap⟩ := exists_modObj_theta_gen (R := R) (Λ := Λ) (A := A)
  obtain ⟨inst, hinst⟩ := exists_comoduleAlgebra_of_theta_gen (R := R) (Λ := Λ) θ hcounit hmul
  refine ⟨inst, ?_⟩
  apply CategoryTheory.ModObj.ext
  letI := inst
  have hsmul : (@TauCeti.ComoduleAlgebra.specModObj R (MonoidAlgebra R Λ) A _ _ _ _ _ inst).smul =
      CategoryTheory.Functor.LaxMonoidal.μ (AlgebraicGeometry.algSpec (CommRingCat.of R)) (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ))) (Opposite.op (CommAlgCat.of R A)) ≫
      (AlgebraicGeometry.algSpec (CommRingCat.of R)).map
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _) (CartesianMonoidalCategory.fst _ _)⁻¹ ≫ (CommAlgCat.ofHom (TauCeti.ComoduleAlgebra.coactAlgHom R (MonoidAlgebra R Λ) A)).op) :=
    TauCeti.ComoduleAlgebra.specModObj_smul R (MonoidAlgebra R Λ) A
  rw [hsmul]
  have hSinv : ∀ y : MonoidAlgebra R Λ,
      HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ)
          (HopfAlgebra.antipodeAlgHom R (MonoidAlgebra R Λ) y) = y := by
    intro y
    induction y using MonoidAlgebra.induction with
    | zero => simp
    | single_add mm r x _ _ ih =>
      rw [show MonoidAlgebra.single mm r =
        r • MonoidAlgebra.single mm 1 from by simp [MonoidAlgebra.smul_single]]
      simp [map_add, ih]
  have hψ : ((CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd _ _) (CartesianMonoidalCategory.fst _ _)⁻¹ ≫ (CommAlgCat.ofHom (TauCeti.ComoduleAlgebra.coactAlgHom R (MonoidAlgebra R Λ) A)).op) : (Opposite.op (CommAlgCat.of R (MonoidAlgebra R Λ)) ⊗ Opposite.op (CommAlgCat.of R A)) ⟶ Opposite.op (CommAlgCat.of R A)) =
      (CommAlgCat.ofHom θ).op := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    ext a
    simp only [CategoryTheory.unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp,
      CommAlgCat.lift_unop_hom, CategoryTheory.Hom.inv_def,
      CommAlgCat.inv_op_of_unop_hom, CommAlgCat.ofHom_hom, AlgHom.comp_apply]
    change (Algebra.TensorProduct.lift _ _ _) (TauCeti.ComoduleAlgebra.coactAlgHom R _ A a) = θ a
    rw [TauCeti.ComoduleAlgebra.coactAlgHom_apply, hinst a]
    generalize θ a = t
    induction t using TensorProduct.inductionOn with
    | tmul u v => simp [hSinv]
    | add s1 s2 hs1 hs2 => simp only [map_add, hs1, hs2]
  rw [hψ, hmap, ← Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ, Category.id_comp]
  rfl


open Opposite
open scoped CategoryTheory.MonObj CategoryTheory.MonoidalCategory

end HodgeAtoms

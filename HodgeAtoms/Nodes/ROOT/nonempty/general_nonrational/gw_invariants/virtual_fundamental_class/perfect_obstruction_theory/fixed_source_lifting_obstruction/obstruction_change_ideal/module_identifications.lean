module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Extension.SquareZero.Pushout
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.Computability.Primrec.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Sheaves.Abelian
public import Std.Sat.CNF.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Tilde
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.RingTheory.TensorProduct.IsBaseChange

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped TensorProduct ChangeOfRings

namespace HodgeAtoms.Stack

universe u

private theorem affineIdealTildeInvInclusion {S : CommRingCat.{u}} (K : Ideal S) (k : K) :
    let I := Scheme.IdealSheafData.ofIdealTop (K.map (Scheme.ΓSpecIso S).inv.hom)
    ((Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := S) K).inv ≫ I.sheafι).app ⊤
        (tilde.toOpen (R := S) (ModuleCat.of S K) ⊤ k) = (Scheme.ΓSpecIso S).inv k.val := by
  intro I
  let Kmod := ModuleCat.of S K
  let e := Scheme.IdealSheafData.ofIdealTopSheafIsoTilde (R := S) K
  have hinv : e.inv.app ⊤ (tilde.toOpen Kmod ⊤ k) =
      Scheme.IdealSheafData.ofIdealTopSectionsMk (R := S) K k := by
    have h := congrArg
      (fun g : tilde Kmod ⟶ I.sheaf =>
        tilde.toOpen Kmod ⊤ ≫ (modulesSpecToSheaf.map g).hom.app (.op ⊤))
      (Scheme.IdealSheafData.ofIdealTopSheafIsoTilde_inv (R := S) K)
    erw [CategoryTheory.Functor.map_comp] at h
    have h' : tilde.toOpen Kmod ⊤ ≫ (modulesSpecToSheaf.map e.inv).hom.app (.op ⊤) = _ :=
      h.trans (by
        erw [tilde.toOpen_map_app_assoc, Scheme.Modules.toOpen_fromTildeΓ_app,
          CategoryTheory.Functor.map_id, Category.comp_id]
        rfl)
    have hv := congrArg (fun g : Kmod ⟶ _ => g k) h'
    rw [ModuleCat.comp_apply] at hv
    exact hv.trans (Scheme.IdealSheafData.ofIdealTopSectionsEquiv_apply K k)
  change I.sheafι.app ⊤ (e.inv.app ⊤ (tilde.toOpen Kmod ⊤ k)) =
    (Scheme.ΓSpecIso S).inv k.val
  erw [hinv]
  exact Scheme.IdealSheafData.sheafι_app_ofIdealTopSectionsMk K k

/-- The pulled-back kernel ideal sheaves of the two affine square-zero extensions are
identified with the corresponding associated module sheaves, with global sections matching
the canonical square-zero ideal inclusions. -/
@[blueprint "fixed_source_obstruction_change_ideal_module_identifications"]
theorem fixedSourceObstructionChangeIdealModuleIdentifications
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (E : TauCeti.SquareZeroExtension.{u} A R M) (m : M →ₗ[R] N) :
    let T := Spec (CommRingCat.of R)
    let M₀ := tilde (ModuleCat.of (CommRingCat.of R) M)
    let N₀ := tilde (ModuleCat.of (CommRingCat.of R) N)
    let i := Spec.map (CommRingCat.ofHom E.π.toRingHom)
    let E' := E.pushout m
    let i' := Spec.map (CommRingCat.ofHom E'.π.toRingHom)
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let Jnew := (Scheme.Modules.pullback i').obj i'.ker.sheaf
    ∃ (eM : J ≅ M₀) (eN : Jnew ≅ N₀),
      (∀ m : M, ∃ x : Γ(i.ker.sheaf, ⊤),
        (Scheme.ΓSpecIso (CommRingCat.of E.Ring)).hom (i.ker.sheafι.app ⊤ x) = E.ι m ∧
        eM.hom.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app i.ker.sheaf).app ⊤ x) =
          tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M) ⊤ m) ∧
      (∀ n : N, ∃ x : Γ(i'.ker.sheaf, ⊤),
        (Scheme.ΓSpecIso (CommRingCat.of E'.Ring)).hom (i'.ker.sheafι.app ⊤ x) = E'.ι n ∧
        eN.hom.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction i').unit.app i'.ker.sheaf).app ⊤ x) =
          tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N) ⊤ n) := by
  intro T M₀ N₀ i E' i' J Jnew
  have key : ∀ {P : Type u} [AddCommGroup P] [Module R P]
      (F : TauCeti.SquareZeroExtension.{u} A R P),
      ∃ e : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom F.π.toRingHom))).obj
          (Spec.map (CommRingCat.ofHom F.π.toRingHom)).ker.sheaf ≅
          tilde (ModuleCat.of (CommRingCat.of R) P),
        ∀ p : P, ∃ x : Γ((Spec.map (CommRingCat.ofHom F.π.toRingHom)).ker.sheaf, ⊤),
          (Scheme.ΓSpecIso (CommRingCat.of F.Ring)).hom
              (((Spec.map (CommRingCat.ofHom F.π.toRingHom)).ker.sheafι).app ⊤ x) = F.ι p ∧
          e.hom.app ⊤
            (((Scheme.Modules.pullbackPushforwardAdjunction
                (Spec.map (CommRingCat.ofHom F.π.toRingHom))).unit.app
                (Spec.map (CommRingCat.ofHom F.π.toRingHom)).ker.sheaf).app ⊤ x) =
            tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) P) ⊤ p := by
    intro P _ _ F
    let φcat : CommRingCat.of F.Ring ⟶ CommRingCat.of R :=
      CommRingCat.ofHom F.π.toRingHom
    let iF : T ⟶ Spec (CommRingCat.of F.Ring) := Spec.map φcat
    let K : Ideal F.Ring := RingHom.ker F.π.toRingHom
    let Kmod : ModuleCat.{u} (CommRingCat.of F.Ring) :=
      ModuleCat.of (CommRingCat.of F.Ring) K
    let Pmod : ModuleCat.{u} (CommRingCat.of R) := ModuleCat.of (CommRingCat.of R) P
    have hk : iF.ker = Scheme.IdealSheafData.ofIdealTop
        (K.map (Scheme.ΓSpecIso (CommRingCat.of F.Ring)).inv.hom) := by
      have h := Scheme.Hom.ker_Spec_map φcat
      simpa [iF, φcat, K] using h
    let algebra : Algebra F.Ring R := F.π.toRingHom.toAlgebra
    let moduleP : Module F.Ring P := Module.compHom P F.π.toRingHom
    have tower : IsScalarTower F.Ring R P :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let inclusion : P →ₗ[F.Ring] K :=
      { toFun := fun p ↦ ⟨F.ι p, RingHom.mem_ker.mpr (F.π_ι p)⟩
        map_add' := fun p q ↦ Subtype.ext (F.ι.map_add p q)
        map_smul' := fun s p ↦ Subtype.ext (F.mul_ι s p).symm }
    have hbij : Function.Bijective inclusion := by
      constructor
      · intro p q h
        exact F.ι_injective (congrArg Subtype.val h)
      · intro k
        obtain ⟨p, hp⟩ := (F.exact k.val).mp (RingHom.mem_ker.mp k.property)
        exact ⟨p, Subtype.ext hp⟩
    let toModule := (LinearEquiv.ofBijective inclusion hbij).symm
    have baseChange : IsBaseChange R toModule.toLinearMap :=
      IsBaseChange.of_surjective_algebraMap F.π_surjective toModule.bijective
    let transport := eqToIso (congrArg Scheme.IdealSheafData.sheaf hk)
    let idealTilde := Scheme.IdealSheafData.ofIdealTopSheafIsoTilde
      (R := CommRingCat.of F.Ring) K
    let kernelTilde := transport ≪≫ idealTilde
    let η := (Scheme.Modules.pullbackPushforwardAdjunction iF).unit
    let pullbackTilde := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φcat).app Kmod
    let extendedModule : (ModuleCat.extendScalars φcat.hom).obj Kmod ≅ Pmod :=
      ModuleCat.extendScalarsAlgebraMapIso (S := R) Kmod ≪≫ baseChange.equiv.toModuleIso
    let extendedTilde := (tilde.functor (CommRingCat.of R)).mapIso extendedModule
    refine ⟨(Scheme.Modules.pullback iF).mapIso kernelTilde ≪≫
      pullbackTilde ≪≫ extendedTilde, fun p ↦ ?_⟩
    let k : K := inclusion p
    let y := tilde.toOpen Kmod ⊤ k
    let x : Γ(iF.ker.sheaf, ⊤) := kernelTilde.inv.app ⊤ y
    have hround : kernelTilde.hom.app ⊤ x = y := by
      exact congrArg (fun g : tilde Kmod ⟶ tilde Kmod => g.app ⊤ y) kernelTilde.inv_hom_id
    refine ⟨x, ?_, ?_⟩
    · have htransport : transport.inv ≫ iF.ker.sheafι =
          (Scheme.IdealSheafData.ofIdealTop
            (K.map (Scheme.ΓSpecIso (CommRingCat.of F.Ring)).inv.hom)).sheafι := by
        dsimp only [transport]
        generalize iF.ker = I at hk ⊢
        subst I
        simp
        exact Category.id_comp _
      change (Scheme.ΓSpecIso (CommRingCat.of F.Ring)).hom
        ((kernelTilde.inv ≫ iF.ker.sheafι).app ⊤ y) = F.ι p
      have hcomp : kernelTilde.inv ≫ iF.ker.sheafι =
          idealTilde.inv ≫ (transport.inv ≫ iF.ker.sheafι) :=
        Category.assoc idealTilde.inv transport.inv iF.ker.sheafι
      erw [hcomp, htransport,
        affineIdealTildeInvInclusion (S := CommRingCat.of F.Ring) K k]
      exact (Scheme.ΓSpecIso (CommRingCat.of F.Ring)).inv_hom_id_apply k.val
    · have hnat := congrArg
        (fun g : iF.ker.sheaf ⟶ (Scheme.Modules.pushforward iF).obj
          ((Scheme.Modules.pullback iF).obj (tilde Kmod)) => g.app ⊤ x)
        (η.naturality kernelTilde.hom).symm
      change ((Scheme.Modules.pullback iF).map kernelTilde.hom).app ⊤
          ((η.app iF.ker.sheaf).app ⊤ x) =
        (η.app (tilde Kmod)).app ⊤ (kernelTilde.hom.app ⊤ x) at hnat
      have hunit := hnat.trans (congrArg (fun z => (η.app (tilde Kmod)).app ⊤ z) hround)
      have hmodule : extendedModule.hom ((1 : R) ⊗ₜ[CommRingCat.of F.Ring, φcat.hom] k) = p := by
        change baseChange.equiv
          ((ModuleCat.extendScalarsAlgebraMapIso (S := R) Kmod).hom
            ((1 : R) ⊗ₜ[CommRingCat.of F.Ring, φcat.hom] k)) = p
        calc
          _ = baseChange.equiv ((1 : R) ⊗ₜ[F.Ring] k) :=
            congrArg (fun t : R ⊗[F.Ring] K => baseChange.equiv t)
              (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul
                (R := F.Ring) (S := R) Kmod 1 (show Kmod from k))
          _ = (1 : R) • toModule k := baseChange.equiv_tmul 1 k
          _ = p := (one_smul R (toModule k)).trans (toModule.apply_symm_apply p)
      change extendedTilde.hom.app ⊤ (pullbackTilde.hom.app ⊤
          (((Scheme.Modules.pullback iF).map kernelTilde.hom).app ⊤
            ((η.app iF.ker.sheaf).app ⊤ x))) = tilde.toOpen Pmod ⊤ p
      erw [hunit]
      have hcomp := TauCeti.AlgebraicGeometry.moduleSpecΓFunctor_map_comp_tilde_map
        φcat extendedModule.hom k
      change extendedTilde.hom.app ⊤ (pullbackTilde.hom.app ⊤ ((η.app (tilde Kmod)).app ⊤ y)) =
        tilde.toOpen Pmod ⊤
          (extendedModule.hom ((1 : R) ⊗ₜ[CommRingCat.of F.Ring, φcat.hom] k)) at hcomp
      exact hcomp.trans (congrArg (tilde.toOpen Pmod ⊤) hmodule)
  obtain ⟨eM, hM⟩ := key E
  obtain ⟨eN, hN⟩ := key E'
  exact ⟨eM, eN, hM, hN⟩

end HodgeAtoms.Stack

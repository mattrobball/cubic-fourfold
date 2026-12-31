module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Regular

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.NoetherianSpace
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import StacksFrontier.AlgebraicGeometry.SmoothAtFiber.Locality
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Toric.Algebraic.Boundary
import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
import TauCeti.Geometry.Toric.Algebraic.Cone.Inf
import TauCeti.Geometry.Toric.Algebraic.DenseTorus
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv
import TauCeti.Geometry.Toric.Algebraic.Fan.Over
import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Isomorphism
import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.Geometry.Toric.Algebraic.Normal
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Toric reconstruction and birational chart helpers for `chart_local_subdivision`
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Multiplicative TopologicalSpace
open scoped TensorProduct

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms.ChartLocalSubdivision

/-! ### Helper 1: Existence of a closed point in the fiber of a proper birational morphism -/

/-- A proper birational morphism `f : W₁ ⟶ W₂` between integral proper schemes over `Spec ℂ` is
surjective on underlying points and has a closed point in every closed-point fiber. -/
theorem exists_closedPoint_fiber {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [IsIntegral W₂.left] [IsProper W₂.hom]
    {U₁ : W₁.left.Opens} {U₂ : W₂.left.Opens}
    (f : W₁ ⟶ W₂) (hf : IsToroidalMorphism U₁ U₂ f)
    (p : W₂.left) (hp : IsClosed ({p} : Set W₂.left)) :
    ∃ p₁ : W₁.left, IsClosed ({p₁} : Set W₁.left) ∧ f.left.base p₁ = p := by
  have : IsProper f.left := hf.2.2.1
  obtain ⟨i₁, hi₁over, hi₁rat, -⟩ := hf.2.2.2
  have : i₁.toPartialMap.IsOver W₁.hom W₂.hom := ⟨by
    show (i₁.iso.hom ≫ i₁.target.ι) ≫ W₂.hom = i₁.source.ι ≫ W₁.hom
    exact (Category.assoc _ _ _).trans hi₁over⟩
  have hequiv : i₁.toPartialMap.equiv f.left.toPartialMap :=
    Scheme.PartialMap.equiv.symm (Quotient.eq.mp hi₁rat)
  have hfeq : i₁.iso.hom ≫ i₁.target.ι = i₁.source.ι ≫ f.left :=
    (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
      W₁.hom W₂.hom (Over.w f)).mp hequiv
  have htarget_sub : (i₁.target : Set W₂.left) ⊆ Set.range f.left.base := by
    rintro y hy
    refine ⟨i₁.source.ι (i₁.iso.inv ⟨y, hy⟩), ?_⟩
    have h1 := congrFun (congrArg (fun m => m.base) hfeq) (i₁.iso.inv ⟨y, hy⟩)
    simp only [Scheme.Hom.comp_apply] at h1
    rw [← h1]
    have h2 := congrFun (congrArg (fun m => m.base) i₁.iso.inv_hom_id) ⟨y, hy⟩
    exact congrArg Subtype.val h2
  have hdense : Dense (Set.range f.left.base) := i₁.dense_target.mono htarget_sub
  have hclosed_range : IsClosed (Set.range f.left.base) := by
    rw [← Set.image_univ]
    exact (Scheme.Hom.isClosedMap f.left) Set.univ isClosed_univ
  have hsurj : Function.Surjective f.left.base := by
    intro y
    have huniv : Set.range f.left.base = Set.univ := by
      rw [← hclosed_range.closure_eq, hdense.closure_eq]
    show y ∈ Set.range f.left.base
    rw [huniv]
    exact Set.mem_univ y
  obtain ⟨x₁, hx₁⟩ := hsurj p
  have hfib_closed : IsClosed (f.left.base ⁻¹' {p}) := hp.preimage f.left.continuous
  have : JacobsonSpace W₁.left := LocallyOfFiniteType.jacobsonSpace W₁.hom
  have hcl := JacobsonSpace.closure_inter_closedPoints hfib_closed
  have hne : ((f.left.base ⁻¹' {p}) ∩ closedPoints W₁.left).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, closure_empty] at hcl
    exact Set.notMem_empty x₁ (hcl ▸ hx₁)
  obtain ⟨p₁, hp₁_fib, hp₁_cl⟩ := hne
  exact ⟨p₁, hp₁_cl, hp₁_fib⟩

/-! ### Helper 2: Units and `ℂ`-algebra homomorphisms of Laurent-polynomial monoid algebras -/

/-- A free finite-rank abelian group has `TwoUniqueProds` in multiplicative form. -/
private theorem twoUniqueProds_multiplicative_of_free_finite {M : Type*} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    TwoUniqueProds (Multiplicative M) := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  let idx := Module.Free.ChooseBasisIndex ℤ M
  let e : Multiplicative M ≃* (idx → Multiplicative ℤ) :=
    { toFun := fun x j => Multiplicative.ofAdd (b.repr (Multiplicative.toAdd x) j)
      invFun := fun f => Multiplicative.ofAdd (b.repr.symm (Finsupp.equivFunOnFinite.symm
        (fun j => Multiplicative.toAdd (f j))))
      left_inv := fun x => by
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        have : Finsupp.equivFunOnFinite.symm (fun j => b.repr (toAdd x) j) = b.repr (toAdd x) := by
          ext j; simp
        rw [this, LinearEquiv.symm_apply_apply]
      right_inv := fun f => by
        ext j
        simp
      map_mul' := fun x y => by
        ext j
        simp [toAdd_mul, map_add, ofAdd_add] }
  have : TwoUniqueProds (Multiplicative ℤ) := inferInstance
  have : TwoUniqueProds (idx → Multiplicative ℤ) := inferInstance
  exact TwoUniqueProds.of_mulHom e.toMulHom fun a b c d _ h => ⟨e.injective h.1, e.injective h.2⟩

/-- Any `ℂ`-algebra homomorphism between Laurent monoid algebras of free finite-rank abelian groups
maps each basis monomial `single (ofAdd m) 1` to `single (ofAdd (α m)) (c m)` for a group hom
`α : M₁ →+ M₂` and a character `c : Multiplicative M₁ →* ℂˣ`. -/
theorem monoidAlgebra_algHom_single_decomp {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module.Free ℤ M₁] [Module.Finite ℤ M₁]
    [AddCommGroup M₂] [Module.Free ℤ M₂] [Module.Finite ℤ M₂]
    (φ : MonoidAlgebra ℂ (Multiplicative M₁) →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative M₂)) :
    ∃ (α : M₁ →+ M₂) (c : Multiplicative M₁ →* ℂˣ),
      ∀ m : M₁, φ (MonoidAlgebra.single (ofAdd m) (1 : ℂ)) =
        MonoidAlgebra.single (ofAdd (α m)) (c (ofAdd m) : ℂ) := by
  have : TwoUniqueProds (Multiplicative M₂) := twoUniqueProds_multiplicative_of_free_finite
  let uMon : Multiplicative M₁ →* (MonoidAlgebra ℂ (Multiplicative M₁))ˣ :=
    { toFun := fun m =>
        ⟨MonoidAlgebra.single m 1, MonoidAlgebra.single m⁻¹ 1,
          by rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, MonoidAlgebra.one_def],
          by rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]⟩
      map_one' := Units.ext (by simp [MonoidAlgebra.one_def])
      map_mul' := fun m₁ m₂ => Units.ext (by simp [MonoidAlgebra.single_mul_single]) }
  let compU : Multiplicative M₁ →* ℂˣ × (Multiplicative M₂)ˣ :=
    (MonoidAlgebra.unitsEquiv (R := ℂ) (M := Multiplicative M₂)).toMonoidHom.comp
      ((Units.map φ.toRingHom.toMonoidHom).comp uMon)
  let c : Multiplicative M₁ →* ℂˣ := (MonoidHom.fst ℂˣ (Multiplicative M₂)ˣ).comp compU
  let β : Multiplicative M₁ →* Multiplicative M₂ :=
    (Units.coeHom (Multiplicative M₂)).comp
      ((MonoidHom.snd ℂˣ (Multiplicative M₂)ˣ).comp compU)
  let α : M₁ →+ M₂ :=
    { toFun := fun m => toAdd (β (ofAdd m))
      map_zero' := by simp [β]
      map_add' := fun m₁ m₂ => by simp [β, ofAdd_add, toAdd_mul] }
  refine ⟨α, c, fun m => ?_⟩
  have h1 := (MonoidAlgebra.unitsEquiv (R := ℂ) (M := Multiplicative M₂)).symm_apply_apply
    ((Units.map φ.toRingHom.toMonoidHom) (uMon (ofAdd m)))
  have h2 := congrArg Units.val h1
  rw [MonoidAlgebra.unitsEquiv_symm_apply, MonoidAlgebra.coe_unitsSingle] at h2
  simpa [α, β, c, compU, uMon] using h2.symm

/-! ### Helper 3: Birational toric morphism in a cartesian étale square has an isomorphism on tori -/

/-- A morphism of split tori over `Spec ℂ` arising from a toric morphism in a birational étale
cartesian square is an isomorphism of group schemes. -/
theorem isIso_splitTorus_of_birational_pullback
    {X₁ X₂ : ToricVarietyOver 𝐒} (τ : X₁.X ⟶ X₂.X)
    {g : TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank) ⟶
      TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank)}
    (hg_emb : X₁.toComplex.embedding ≫ τ =
      (Grp.forget (Over 𝐒)).map g ≫ X₂.toComplex.embedding)
    {V₁ V₂ : Scheme} [IsIntegral V₁] [IsIntegral V₂]
    (fr : V₁ ⟶ V₂) (η₁ : V₁ ⟶ X₁.X.left) (η₂ : V₂ ⟶ X₂.X.left)
    [Etale η₁] [Etale η₂]
    (hpb : IsPullback η₁ fr τ.left η₂)
    (hfr_gen : fr (genericPoint V₁) = genericPoint V₂)
    (hfr_iso : IsIso (fr.stalkMap (genericPoint V₁))) :
    IsIso g := by
  let T₁ := (TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank)).X
  let T₂ := (TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank)).X
  let gX : T₁ ⟶ T₂ := (Grp.forget (Over 𝐒)).map g
  let emb₁ : T₁.left ⟶ X₁.X.left := X₁.toComplex.embedding.left
  let emb₂ : T₂.left ⟶ X₂.X.left := X₂.toComplex.embedding.left
  have hemb : emb₁ ≫ τ.left = gX.left ≫ emb₂ := congrArg Over.Hom.left hg_emb
  let M₁ := Fin X₁.rank →₀ ℤ
  let M₂ := Fin X₂.rank →₀ ℤ
  let B₁ := MonoidAlgebra ℂ (Multiplicative M₁)
  let B₂ := MonoidAlgebra ℂ (Multiplicative M₂)
  let eT₁ : T₁.left ≅ Spec (CommRingCat.of B₁) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
      (TauCeti.SplitTorus.characterGroup (Fin X₁.rank)))
  let eT₂ : T₂.left ≅ Spec (CommRingCat.of B₂) :=
    eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
      (TauCeti.SplitTorus.characterGroup (Fin X₂.rank)))
  let gSpec : Spec (CommRingCat.of B₁) ⟶ Spec (CommRingCat.of B₂) :=
    eT₁.inv ≫ gX.left ≫ eT₂.hom
  let gRing : B₂ →+* B₁ := (Spec.preimage gSpec).hom
  have hgSpec_eq : gSpec = Spec.map (CommRingCat.ofHom gRing) :=
    (Spec.map_preimage gSpec).symm
  have heT_hom : ∀ (r : ℕ),
      (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin r)))).hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative (Fin r →₀ ℤ))))) =
      (TauCeti.SplitTorus.groupScheme ℂ (Fin r)).X.hom := fun r => by
    have haux : ∀ (G H : Grp (Over 𝐒)) (_ : G = H)
        (A : CommRingCat) (pf : G.X.left = Spec A) (pf' : H.X.left = Spec A)
        (f : Spec A ⟶ 𝐒),
        eqToHom pf' ≫ f = H.X.hom → eqToHom pf ≫ f = G.X.hom := by
      rintro G _ rfl A pf pf' f hf; exact hf
    exact haux _ _
      (TauCeti.DiagonalizableGroup.groupScheme_def ℂ (TauCeti.SplitTorus.characterGroup (Fin r)))
      _ (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ (TauCeti.SplitTorus.characterGroup (Fin r)))
      _ _
      (TauCeti.hopfSpec_obj_X_hom ℂ
        (TauCeti.DiagonalizableGroup.coordinateRing ℂ
          (TauCeti.SplitTorus.characterGroup (Fin r))).obj).symm
  have hgSpec_over : gSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B₂)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B₁)) := by
    calc gSpec ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B₂))
        = eT₁.inv ≫ gX.left ≫ (eT₂.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B₂))) := by
          simp only [gSpec, Category.assoc]
      _ = eT₁.inv ≫ gX.left ≫ T₂.hom := congrArg (eT₁.inv ≫ gX.left ≫ ·) (heT_hom X₂.rank)
      _ = eT₁.inv ≫ T₁.hom := by rw [Over.w gX]
      _ = eT₁.inv ≫ (eT₁.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B₁))) :=
          congrArg (eT₁.inv ≫ ·) (heT_hom X₁.rank).symm
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ B₁)) := by simp
  let gAlg : B₂ →ₐ[ℂ] B₁ :=
    { gRing with
      commutes' := fun a => by
        have hcomp : Spec.map (CommRingCat.ofHom (gRing.comp (algebraMap ℂ B₂))) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ B₁)) := by
          rw [show CommRingCat.ofHom (gRing.comp (algebraMap ℂ B₂)) =
              CommRingCat.ofHom (algebraMap ℂ B₂) ≫ CommRingCat.ofHom gRing from rfl,
            Spec.map_comp, ← hgSpec_eq]
          exact hgSpec_over
        have hinj : CommRingCat.ofHom (gRing.comp (algebraMap ℂ B₂)) =
            CommRingCat.ofHom (algebraMap ℂ B₁) := Spec.map_injective hcomp
        exact ConcreteCategory.congr_hom hinj a }
  obtain ⟨α, c, hdecomp⟩ := monoidAlgebra_algHom_single_decomp gAlg
  have : IsOpenImmersion emb₁ := X₁.toComplex.embedding_isOpenImmersion
  have : IsOpenImmersion emb₂ := X₂.toComplex.embedding_isOpenImmersion
  have : IsIntegral X₁.toComplex.X.left := X₁.toComplex.integral
  have : IsIntegral X₂.toComplex.X.left := X₂.toComplex.integral
  have : IsIntegral X₁.X.left := X₁.integral
  have : IsIntegral X₂.X.left := X₂.integral
  have hη₂_gen : η₂ (genericPoint V₂) = genericPoint X₂.X.left := by
    have hopen : IsOpen (Set.range η₂.base) :=
      (Stacks.AlgebraicGeometry.isOpenMap_of_etale η₂ inferInstance).isOpen_range
    have hdense : Dense (Set.range η₂.base) := hopen.dense ⟨η₂ (genericPoint V₂), _, rfl⟩
    have h1 := (genericPoint_spec V₂).image η₂.continuous
    rw [Set.image_univ, hdense.closure_eq] at h1
    exact h1.eq (genericPoint_spec X₂.X.left)
  have hη₁_gen : η₁ (genericPoint V₁) = genericPoint X₁.X.left := by
    have hopen : IsOpen (Set.range η₁.base) :=
      (Stacks.AlgebraicGeometry.isOpenMap_of_etale η₁ inferInstance).isOpen_range
    have hdense : Dense (Set.range η₁.base) := hopen.dense ⟨η₁ (genericPoint V₁), _, rfl⟩
    have h1 := (genericPoint_spec V₁).image η₁.continuous
    rw [Set.image_univ, hdense.closure_eq] at h1
    exact h1.eq (genericPoint_spec X₁.X.left)
  have hξ₂_in_T₂ : genericPoint X₂.X.left ∈ Set.range emb₂ := by
    have hopen := (inferInstance : IsOpenImmersion emb₂).base_open.isOpen_range
    have : Nonempty T₂.left := ⟨eT₂.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
    obtain ⟨y, hy⟩ := Set.range_nonempty emb₂
    exact (genericPoint_specializes y).mem_open hopen hy
  have hξ₁_in_T₁ : genericPoint X₁.X.left ∈ Set.range emb₁ := by
    have hopen := (inferInstance : IsOpenImmersion emb₁).base_open.isOpen_range
    have : Nonempty T₁.left := ⟨eT₁.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
    obtain ⟨y, hy⟩ := Set.range_nonempty emb₁
    exact (genericPoint_specializes y).mem_open hopen hy
  let W₂_open : V₂.Opens :=
    ⟨η₂.base ⁻¹' Set.range emb₂,
      (inferInstance : IsOpenImmersion emb₂).base_open.isOpen_range.preimage η₂.continuous⟩
  have hξ₂_W₂ : genericPoint V₂ ∈ W₂_open := by
    show η₂ (genericPoint V₂) ∈ Set.range emb₂
    rw [hη₂_gen]
    exact hξ₂_in_T₂
  obtain ⟨_, ⟨U_aff, hU_aff, rfl⟩, hξ₂_U, hU_sub⟩ :=
    V₂.isBasis_affineOpens.exists_subset_of_mem_open hξ₂_W₂ W₂_open.isOpen
  let U_op : V₂.Opens := U_aff
  have hU_range : Set.range (U_op.ι ≫ η₂) ⊆ Set.range emb₂ := by
    rintro _ ⟨x, rfl⟩; exact hU_sub x.2
  let η_U : U_op.toScheme ⟶ Spec (CommRingCat.of B₂) :=
    IsOpenImmersion.lift emb₂ (U_op.ι ≫ η₂) hU_range ≫ eT₂.hom
  have hηU_comp : η_U ≫ eT₂.inv ≫ emb₂ = U_op.ι ≫ η₂ := by
    simp only [η_U, Category.assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  let P_aff := pullback η_U gSpec
  have hpb_comm : (pullback.fst η_U gSpec ≫ U_op.ι) ≫ η₂ =
      (pullback.snd η_U gSpec ≫ eT₁.inv ≫ emb₁) ≫ τ.left := by
    have h1 : (pullback.snd η_U gSpec ≫ eT₁.inv) ≫ (emb₁ ≫ τ.left) =
        (pullback.snd η_U gSpec ≫ gSpec) ≫ eT₂.inv ≫ emb₂ := by
      rw [hemb]
      simp only [gSpec, Category.assoc, Iso.hom_inv_id_assoc]
    calc (pullback.fst η_U gSpec ≫ U_op.ι) ≫ η₂
        = pullback.fst η_U gSpec ≫ (U_op.ι ≫ η₂) := Category.assoc _ _ _
      _ = pullback.fst η_U gSpec ≫ η_U ≫ eT₂.inv ≫ emb₂ := by rw [← hηU_comp]
      _ = (pullback.fst η_U gSpec ≫ η_U) ≫ eT₂.inv ≫ emb₂ := by rw [← Category.assoc]
      _ = (pullback.snd η_U gSpec ≫ gSpec) ≫ eT₂.inv ≫ emb₂ := by rw [pullback.condition]
      _ = (pullback.snd η_U gSpec ≫ eT₁.inv) ≫ (emb₁ ≫ τ.left) := h1.symm
      _ = (pullback.snd η_U gSpec ≫ eT₁.inv ≫ emb₁) ≫ τ.left := by simp only [Category.assoc]
  let ι_P : P_aff ⟶ V₁ := hpb.lift (pullback.snd η_U gSpec ≫ eT₁.inv ≫ emb₁)
    (pullback.fst η_U gSpec ≫ U_op.ι) hpb_comm.symm
  have hιP_fr : ι_P ≫ fr = pullback.fst η_U gSpec ≫ U_op.ι := hpb.lift_snd _ _ _
  have hιP_open : IsOpenImmersion ι_P := by
    let Q := pullback (U_op.ι ≫ η₂) τ.left
    let hQ : Q ⟶ V₁ := hpb.lift (pullback.snd (U_op.ι ≫ η₂) τ.left)
      (pullback.fst (U_op.ι ≫ η₂) τ.left ≫ U_op.ι) (by simp [pullback.condition])
    have hpbQ : IsPullback hQ (pullback.fst (U_op.ι ≫ η₂) τ.left) fr U_op.ι :=
      IsPullback.of_right
        (by
          have h := (IsPullback.of_hasPullback (U_op.ι ≫ η₂) τ.left).flip
          have h1 : hQ ≫ η₁ = pullback.snd (U_op.ι ≫ η₂) τ.left := hpb.lift_fst _ _ _
          simpa only [h1] using h)
        (hpb.lift_snd _ _ _) hpb
    have : IsOpenImmersion hQ := MorphismProperty.of_isPullback hpbQ.flip inferInstance
    let lift_Q : P_aff ⟶ Q := pullback.lift (pullback.fst η_U gSpec)
      (pullback.snd η_U gSpec ≫ eT₁.inv ≫ emb₁) hpb_comm
    have hlift_fst : lift_Q ≫ pullback.fst (U_op.ι ≫ η₂) τ.left = pullback.fst η_U gSpec :=
      pullback.lift_fst _ _ _
    have hlift_snd : lift_Q ≫ pullback.snd (U_op.ι ≫ η₂) τ.left =
        pullback.snd η_U gSpec ≫ eT₁.inv ≫ emb₁ :=
      pullback.lift_snd _ _ _
    have hpb_emb : IsPullback (pullback.snd η_U gSpec ≫ eT₁.inv) lift_Q
        emb₁ (pullback.snd (U_op.ι ≫ η₂) τ.left) := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
        (by
          show (pullback.snd η_U gSpec ≫ eT₁.inv) ≫ emb₁ = lift_Q ≫ pullback.snd (U_op.ι ≫ η₂) τ.left
          rw [hlift_snd, Category.assoc])
        (fun s => pullback.lift (s.snd ≫ pullback.fst (U_op.ι ≫ η₂) τ.left)
          (s.fst ≫ eT₁.hom) (by
            apply (inferInstance : Mono (eT₂.inv ≫ emb₂)).right_cancellation
            calc ((s.snd ≫ pullback.fst _ _) ≫ η_U) ≫ eT₂.inv ≫ emb₂
                = (s.snd ≫ pullback.fst _ _) ≫ (η_U ≫ eT₂.inv ≫ emb₂) := Category.assoc _ _ _
              _ = (s.snd ≫ pullback.fst _ _) ≫ (U_op.ι ≫ η₂) := by rw [hηU_comp]
              _ = s.snd ≫ (pullback.fst _ _ ≫ U_op.ι ≫ η₂) := Category.assoc _ _ _
              _ = s.snd ≫ (pullback.snd _ _ ≫ τ.left) := by rw [pullback.condition]
              _ = (s.snd ≫ pullback.snd _ _) ≫ τ.left := (Category.assoc _ _ _).symm
              _ = (s.fst ≫ emb₁) ≫ τ.left := by rw [s.condition]
              _ = s.fst ≫ (emb₁ ≫ τ.left) := Category.assoc _ _ _
              _ = s.fst ≫ (gX.left ≫ emb₂) := by rw [hemb]
              _ = ((s.fst ≫ eT₁.hom) ≫ gSpec) ≫ eT₂.inv ≫ emb₂ := by
                  simp only [gSpec, Category.assoc, Iso.hom_inv_id_assoc]))
        (fun s => by
          rw [← Category.assoc, pullback.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id])
        (fun s => by
          apply pullback.hom_ext
          · change (pullback.lift _ _ _ ≫ lift_Q) ≫ pullback.fst _ _ = _
            rw [Category.assoc, hlift_fst, pullback.lift_fst]
          · change (pullback.lift _ _ _ ≫ lift_Q) ≫ pullback.snd _ _ = _
            rw [Category.assoc, hlift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc,
              Iso.hom_inv_id_assoc, s.condition])
        (fun s m hm1 hm2 => by
          apply pullback.hom_ext
          · rw [pullback.lift_fst, ← hlift_fst, ← Category.assoc]
            exact congrArg (· ≫ pullback.fst (U_op.ι ≫ η₂) τ.left) hm2
          · rw [pullback.lift_snd, ← hm1, Category.assoc, Category.assoc, Iso.inv_hom_id,
              Category.comp_id]))
    have : IsOpenImmersion lift_Q := MorphismProperty.of_isPullback hpb_emb inferInstance
    have hcomp : lift_Q ≫ hQ = ι_P := by
      apply hpb.hom_ext
      · rw [Category.assoc, hpb.lift_fst, hlift_snd, hpb.lift_fst]
      · rw [Category.assoc, hpb.lift_snd, ← Category.assoc, hlift_fst, hpb.lift_snd]
    rw [← hcomp]
    infer_instance
  -- `genericPoint V₁ ∈ Set.range ι_P` because `P_aff` is nonempty and `ι_P` is an open immersion.
  have hξ₁_in_P : genericPoint V₁ ∈ Set.range ι_P := by
    have h1 : fr (genericPoint V₁) ∈ U_op := hfr_gen ▸ hξ₂_U
    obtain ⟨t₁, ht₁⟩ : η₁ (genericPoint V₁) ∈ Set.range emb₁ :=
      hη₁_gen ▸ hξ₁_in_T₁
    let xU : U_op.toScheme := ⟨fr (genericPoint V₁), h1⟩
    have hcomm_pt : η_U xU = gSpec (eT₁.hom t₁) := by
      apply (ConcreteCategory.bijective_of_isIso eT₂.inv.base).1
      apply emb₂.isOpenEmbedding.injective
      have hA := congrFun (congrArg (fun m => m.base) hηU_comp) xU
      have hB_hom : eT₁.hom ≫ gSpec ≫ eT₂.inv ≫ emb₂ = emb₁ ≫ τ.left := by
        rw [hemb]; simp only [gSpec, Category.assoc, Iso.hom_inv_id_assoc]
      have hB := congrFun (congrArg (fun m => m.base) hB_hom) t₁
      have hC := congrFun (congrArg (fun m => m.base) hpb.w) (genericPoint V₁)
      simp only [Scheme.Hom.comp_apply] at hA hB hC
      exact hA.trans (hC.symm.trans ((congrArg τ.left ht₁.symm).trans hB.symm))
    obtain ⟨pP, -, -⟩ := Scheme.Pullback.exists_preimage_pullback xU (eT₁.hom t₁) hcomm_pt
    exact (genericPoint_specializes (ι_P pP)).mem_open hιP_open.base_open.isOpen_range ⟨pP, rfl⟩
  -- Identify `U_op ≅ Spec A` and `P_aff ≅ Spec (A ⊗[B₂] B₁)`.
  let A := Γ(U_op.toScheme, ⊤)
  have : IsAffine U_op.toScheme := hU_aff
  have : Nonempty U_op.toScheme := ⟨⟨genericPoint V₂, hξ₂_U⟩⟩
  have : IsIntegral U_op.toScheme := isIntegral_of_isOpenImmersion U_op.ι
  let eU : U_op.toScheme ≅ Spec (CommRingCat.of A) := U_op.toScheme.isoSpec
  have : IsDomain A := (affine_isIntegral_iff A).mp (IsIntegral.of_isIso eU.hom)
  let : Algebra B₂ A := (Spec.preimage (eU.inv ≫ η_U)).hom.toAlgebra
  let : Algebra B₂ B₁ := gAlg.toRingHom.toAlgebra
  obtain ⟨ξ_P, hξ_P⟩ := hξ₁_in_P
  have : Nonempty P_aff := ⟨ξ_P⟩
  have : IsIntegral P_aff := isIntegral_of_isOpenImmersion ι_P
  have hηU_eq : eU.inv ≫ η_U = Spec.map (CommRingCat.ofHom (algebraMap B₂ A)) :=
    (Spec.map_preimage (eU.inv ≫ η_U)).symm
  let eP_mid : P_aff ≅ pullback (Spec.map (CommRingCat.ofHom (algebraMap B₂ A)))
      (Spec.map (CommRingCat.ofHom (algebraMap B₂ B₁))) :=
    { hom := pullback.lift (pullback.fst η_U gSpec ≫ eU.hom) (pullback.snd η_U gSpec) (by
        rw [Category.assoc, ← hηU_eq, Iso.hom_inv_id_assoc, ← hgSpec_eq, pullback.condition])
      inv := pullback.lift (pullback.fst _ _ ≫ eU.inv) (pullback.snd _ _) (by
        rw [Category.assoc, hηU_eq, hgSpec_eq, pullback.condition])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  let eP : P_aff ≅ Spec (CommRingCat.of (A ⊗[B₂] B₁)) :=
    eP_mid ≪≫ pullbackSpecIso (CommRingCat.of B₂) (CommRingCat.of A) (CommRingCat.of B₁)
  have heP_fst : eP.hom ≫ Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := B₂) (A := A) (B := B₁))) = pullback.fst η_U gSpec ≫ eU.hom := by
    simp only [eP, Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst]
    simp [eP_mid]
  have heP_fst_inv : eP.inv ≫ pullback.fst η_U gSpec =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
        (R := B₂) (A := A) (B := B₁))) ≫ eU.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, heP_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hsq : eP.inv ≫ ι_P ≫ fr = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁))) ≫ eU.inv ≫ U_op.ι := by
    rw [hιP_fr, ← Category.assoc, heP_fst_inv, Category.assoc]
  have : Nonempty (Spec (CommRingCat.of (A ⊗[B₂] B₁))) := ⟨eP.hom ξ_P⟩
  have : IsIntegral (Spec (CommRingCat.of (A ⊗[B₂] B₁))) :=
    isIntegral_of_isOpenImmersion (eP.inv ≫ ι_P)
  have : IsDomain (A ⊗[B₂] B₁) := (affine_isIntegral_iff (CommRingCat.of (A ⊗[B₂] B₁))).mp inferInstance
  -- `stalkMap` of `Spec.map includeLeftRingHom` at the generic point `⊥` is an isomorphism!
  let bot_T : Spec (CommRingCat.of (A ⊗[B₂] B₁)) := ⟨⊥, Ideal.isPrime_bot⟩
  let bot_A : Spec (CommRingCat.of A) := ⟨⊥, Ideal.isPrime_bot⟩
  have hgen_A : IsGenericPoint bot_A Set.univ := by
    rw [isGenericPoint_iff_specializes]; intro x
    exact iff_of_true ((PrimeSpectrum.le_iff_specializes bot_A x).mp bot_le) trivial
  have heU_bot_gen : (eU.inv ≫ U_op.ι) bot_A = genericPoint V₂ := by
    have hgen_img := hgen_A.image (eU.inv ≫ U_op.ι).continuous
    have hopen : IsOpen (Set.range (eU.inv ≫ U_op.ι)) :=
      (inferInstance : IsOpenImmersion (eU.inv ≫ U_op.ι)).base_open.isOpen_range
    have hdense : Dense (Set.range (eU.inv ≫ U_op.ι)) := hopen.dense ⟨(eU.inv ≫ U_op.ι) bot_A, _, rfl⟩
    rw [Set.image_univ, hdense.closure_eq] at hgen_img
    exact hgen_img.eq (genericPoint_spec V₂)
  have heP_gen : eP.inv bot_T = ξ_P := by
    apply ι_P.isOpenEmbedding.injective
    rw [hξ_P]
    have hgen_T : IsGenericPoint bot_T Set.univ := by
      rw [isGenericPoint_iff_specializes]; intro x
      exact iff_of_true ((PrimeSpectrum.le_iff_specializes bot_T x).mp bot_le) trivial
    have hgen_img := hgen_T.image (eP.inv ≫ ι_P).continuous
    have hopen : IsOpen (Set.range (eP.inv ≫ ι_P)) :=
      (inferInstance : IsOpenImmersion (eP.inv ≫ ι_P)).base_open.isOpen_range
    have hdense : Dense (Set.range (eP.inv ≫ ι_P)) := hopen.dense ⟨(eP.inv ≫ ι_P) bot_T, _, rfl⟩
    rw [Set.image_univ, hdense.closure_eq] at hgen_img
    exact hgen_img.eq (genericPoint_spec V₁)
  have hincl_gen_iso : IsIso ((Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁)))).stalkMap bot_T) := by
    have hfr_pt : IsIso (fr.stalkMap (ι_P (eP.inv bot_T))) := by
      have hpt : ι_P (eP.inv bot_T) = genericPoint V₁ := by rw [heP_gen, hξ_P]
      have hcongr := Scheme.Hom.stalkMap_congr_point fr (ι_P (eP.inv bot_T)) (genericPoint V₁) hpt
      have : IsIso (fr.stalkMap (ι_P (eP.inv bot_T)) ≫ (V₁.presheaf.stalkCongr (Inseparable.of_eq hpt)).hom) := by
        rw [hcongr]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance hfr_iso
      exact IsIso.of_isIso_comp_right (fr.stalkMap (ι_P (eP.inv bot_T)))
        (V₁.presheaf.stalkCongr (Inseparable.of_eq hpt)).hom
    have h1 : IsIso ((eP.inv ≫ ι_P ≫ fr).stalkMap bot_T) := by
      rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp]
      have : IsIso (fr.stalkMap (ι_P (eP.inv bot_T)) ≫ ι_P.stalkMap (eP.inv bot_T)) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ hfr_pt inferInstance
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ this inferInstance
    have h2 : IsIso ((Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁))) ≫
        eU.inv ≫ U_op.ι).stalkMap bot_T) := hsq ▸ h1
    rw [Scheme.Hom.stalkMap_comp] at h2
    have h3 : IsIso ((eU.inv ≫ U_op.ι).stalkMap
        ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom
          (R := B₂) (A := A) (B := B₁)))) bot_T)) :=
      IsOpenImmersion.instIsIsoCommRingCatStalkMap (eU.inv ≫ U_op.ι) _
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h3 h2
  -- Translate `hincl_gen_iso` to surjectivity of `Localization.AtPrime ⊥ A → Localization.AtPrime ⊥ (A ⊗ B₁)`.
  have hbot_spec : (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁)))) bot_T = bot_A := by
    apply (eU.inv ≫ U_op.ι).isOpenEmbedding.injective
    have h1 := congrFun (congrArg (fun m => m.base) hsq) bot_T
    simp only [Scheme.Hom.comp_apply] at h1
    change U_op.ι (eU.inv _) = _
    rw [← h1, heP_gen, hξ_P, hfr_gen]
    exact heU_bot_gen.symm
  have hbot_comap : (bot_T.comap
      (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁))).asIdeal = ⊥ :=
    congrArg PrimeSpectrum.asIdeal hbot_spec
  have hloc_surj : Function.Surjective (Localization.localRingHom (⊥ : Ideal A) (⊥ : Ideal (A ⊗[B₂] B₁))
      (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁)) hbot_comap.symm) := by
    let fRing : A ⟶ CommRingCat.of (A ⊗[B₂] B₁) :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁))
    have hnat := Scheme.localRingHom_comp_stalkIso fRing bot_T
    set L := (CommRingCat.ofHom (Localization.localRingHom
      (PrimeSpectrum.comap fRing.hom bot_T).asIdeal bot_T.asIdeal fRing.hom rfl) :
      CommRingCat.of (Localization.AtPrime (PrimeSpectrum.comap fRing.hom bot_T).asIdeal) ⟶
      CommRingCat.of (Localization.AtPrime bot_T.asIdeal))
    have hiso_L : IsIso L := by
      have h1 : IsIso ((Spec.stalkIso A (bot_T.comap fRing.hom)).inv ≫
          (Spec.map fRing).stalkMap bot_T ≫
          (Spec.stalkIso (CommRingCat.of (A ⊗[B₂] B₁)) bot_T).hom) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
          (@IsIso.comp_isIso _ _ _ _ _ _ _ hincl_gen_iso inferInstance)
      have heq : (Spec.stalkIso A (bot_T.comap fRing.hom)).inv ≫
          (Spec.map fRing).stalkMap bot_T ≫
          (Spec.stalkIso (CommRingCat.of (A ⊗[B₂] B₁)) bot_T).hom = L := by
        rw [← hnat]; simp [Category.assoc, L]
      rwa [← heq]
    have hsurj0 : Function.Surjective (Localization.localRingHom
        (bot_T.comap fRing.hom).asIdeal bot_T.asIdeal fRing.hom rfl) :=
      (ConcreteCategory.bijective_of_isIso L).2
    have htransport : ∀ (p : Ideal A) [p.IsPrime]
        (h : p = Ideal.comap (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁)) ⊥)
        (hp : p = ⊥),
        Function.Surjective (Localization.localRingHom p (⊥ : Ideal (A ⊗[B₂] B₁))
          (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁)) h) →
        Function.Surjective (Localization.localRingHom (⊥ : Ideal A) (⊥ : Ideal (A ⊗[B₂] B₁))
          (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁)) hbot_comap.symm) := by
      rintro p _ h rfl hs; exact hs
    exact htransport (bot_T.comap fRing.hom).asIdeal rfl hbot_comap hsurj0
  -- Step A: `α : M₂ →+ M₁` is injective (since `gAlg : B₂ → B₁` is injective).
  have hα_inj : Function.Injective α := by
    have hgAlg_inj : Function.Injective gAlg := by
      -- `B₂ → A` is injective because `η_U` sends `genericPoint U_op` to `⊥ : PrimeSpectrum B₂`.
      have hB₂_A_inj : Function.Injective (algebraMap B₂ A) := by
        rw [injective_iff_map_eq_zero]
        intro b hb
        have hbot_B₂ : η_U ⟨genericPoint V₂, hξ₂_U⟩ = ⟨⊥, Ideal.isPrime_bot⟩ := by
          apply PrimeSpectrum.ext
          have h1 : (η_U ≫ eT₂.inv ≫ emb₂) ⟨genericPoint V₂, hξ₂_U⟩ =
              genericPoint X₂.X.left := by
            have h := congrFun (congrArg (fun m => m.base) hηU_comp) ⟨genericPoint V₂, hξ₂_U⟩
            exact h.trans hη₂_gen
          have hgen_bot : IsGenericPoint (⟨⊥, Ideal.isPrime_bot⟩ : Spec (CommRingCat.of B₂)) Set.univ := by
            rw [isGenericPoint_iff_specializes]; intro x
            exact iff_of_true ((PrimeSpectrum.le_iff_specializes _ x).mp bot_le) trivial
          have hopen : IsOpen (Set.range (eT₂.inv ≫ emb₂)) :=
            (inferInstance : IsOpenImmersion (eT₂.inv ≫ emb₂)).base_open.isOpen_range
          have hdense : Dense (Set.range (eT₂.inv ≫ emb₂)) :=
            hopen.dense ⟨(eT₂.inv ≫ emb₂) ⟨⊥, Ideal.isPrime_bot⟩, ⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
          have h2 := hgen_bot.image (eT₂.inv ≫ emb₂).continuous
          have hcl : closure (⇑(eT₂.inv ≫ emb₂) '' Set.univ) = Set.univ := by
            rw [Set.image_univ]
            exact hdense.closure_eq
          have h2' : IsGenericPoint ((eT₂.inv ≫ emb₂) ⟨⊥, Ideal.isPrime_bot⟩) Set.univ :=
            hcl ▸ h2
          have h3 : (eT₂.inv ≫ emb₂) ⟨⊥, Ideal.isPrime_bot⟩ =
              genericPoint X₂.X.left := h2'.eq (genericPoint_spec X₂.X.left)
          exact congrArg PrimeSpectrum.asIdeal
            ((eT₂.inv ≫ emb₂).isOpenEmbedding.injective (h1.trans h3.symm))
        have hbot_eq : Spec.map (CommRingCat.ofHom (algebraMap B₂ A)) bot_A = ⟨⊥, Ideal.isPrime_bot⟩ := by
          rw [← hηU_eq]
          have heU_gen : eU.inv bot_A = ⟨genericPoint V₂, hξ₂_U⟩ := by
            apply U_op.ι.isOpenEmbedding.injective
            exact heU_bot_gen
          change η_U (eU.inv bot_A) = _
          rw [heU_gen, hbot_B₂]
        have hcomap : Ideal.comap (algebraMap B₂ A) ⊥ = ⊥ := congrArg PrimeSpectrum.asIdeal hbot_eq
        exact Ideal.mem_bot.mp (hcomap ▸ show algebraMap B₂ A b ∈ (⊥ : Ideal A) from Ideal.mem_bot.mpr hb)
      have hA_T_inj : Function.Injective
          (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁)) := by
        rw [injective_iff_map_eq_zero]
        intro a ha
        have hmem : a ∈ Ideal.comap (Algebra.TensorProduct.includeLeftRingHom (R := B₂) (A := A) (B := B₁)) ⊥ :=
          Ideal.mem_bot.mpr ha
        exact Ideal.mem_bot.mp (hbot_comap ▸ hmem)
      intro b₁ b₂ hb
      apply hB₂_A_inj
      apply hA_T_inj
      change algebraMap B₂ A b₁ ⊗ₜ[B₂] (1 : B₁) = algebraMap B₂ A b₂ ⊗ₜ[B₂] (1 : B₁)
      rw [← mul_one (algebraMap B₂ A b₁), ← mul_one (algebraMap B₂ A b₂),
        ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul, TensorProduct.smul_tmul,
        Algebra.smul_def, Algebra.smul_def, mul_one, mul_one]
      change (1 : A) ⊗ₜ[B₂] gAlg b₁ = (1 : A) ⊗ₜ[B₂] gAlg b₂
      rw [hb]
    intro m₁ m₂ hm
    have hsub : α (m₁ - m₂) = 0 := by rw [map_sub, hm, sub_self]
    have h1 := hdecomp (m₁ - m₂)
    rw [hsub] at h1
    have h2 : gAlg (MonoidAlgebra.single (ofAdd (m₁ - m₂)) (1 : ℂ)) =
        gAlg (algebraMap ℂ B₂ (c (ofAdd (m₁ - m₂)) : ℂ)) := by
      rw [h1, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rfl
    have h3 := hgAlg_inj h2
    have h4 := congrArg (fun f : B₂ => f.coeff (ofAdd (m₁ - m₂))) h3
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at h4
    by_contra hne
    have hne0 : ofAdd (m₁ - m₂) ≠ (1 : Multiplicative M₂) := fun h => hne (sub_eq_zero.mp (ofAdd.injective h))
    rw [Finsupp.single_eq_of_ne hne0] at h4
    exact one_ne_zero h4
  -- Step B: `α : M₂ →+ M₁` is surjective via the shifted `B₂`-linear functional `ψ_n : B₁ →ₗ[B₂] B₂`!
  have hα_surj : Function.Surjective α := by
    classical
    intro n
    by_contra hnot
    -- From `hloc_surj`, `1 ⊗ₜ single (ofAdd n) 1` equals `a / s` in `Frac(A ⊗ B₁)`, so
    -- `s ⊗ₜ single (ofAdd n) 1 = a ⊗ₜ 1` for some `s ≠ 0` in `A`.
    obtain ⟨q, hq⟩ := hloc_surj (algebraMap (A ⊗[B₂] B₁) (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
      ((1 : A) ⊗ₜ[B₂] MonoidAlgebra.single (ofAdd n) (1 : ℂ)))
    obtain ⟨⟨a, ⟨s, hs⟩⟩, has⟩ := IsLocalization.surj (⊥ : Ideal A).primeCompl q
    have hs_ne : s ≠ 0 := Ideal.mem_primeCompl_iff.mp hs
    have heq_loc : algebraMap (A ⊗[B₂] B₁) (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
        (s ⊗ₜ[B₂] MonoidAlgebra.single (ofAdd n) (1 : ℂ)) =
        algebraMap (A ⊗[B₂] B₁) (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
          (a ⊗ₜ[B₂] (1 : B₁)) := by
      have hmul : algebraMap (A ⊗[B₂] B₁) (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
            (s ⊗ₜ[B₂] (1 : B₁)) *
          algebraMap (A ⊗[B₂] B₁) (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
            ((1 : A) ⊗ₜ[B₂] MonoidAlgebra.single (ofAdd n) (1 : ℂ)) =
          algebraMap (A ⊗[B₂] B₁) (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
            (a ⊗ₜ[B₂] (1 : B₁)) := by
        rw [← hq]
        have hcomp_s : algebraMap (A ⊗[B₂] B₁) (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
              (s ⊗ₜ[B₂] (1 : B₁)) =
            Localization.localRingHom (⊥ : Ideal A) (⊥ : Ideal (A ⊗[B₂] B₁))
              Algebra.TensorProduct.includeLeftRingHom hbot_comap.symm
              (algebraMap A (Localization.AtPrime (⊥ : Ideal A)) s) :=
          (Localization.localRingHom_to_map (⊥ : Ideal A) (⊥ : Ideal (A ⊗[B₂] B₁))
            Algebra.TensorProduct.includeLeftRingHom hbot_comap.symm s).symm
        have hcomp_a : algebraMap (A ⊗[B₂] B₁) (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
              (a ⊗ₜ[B₂] (1 : B₁)) =
            Localization.localRingHom (⊥ : Ideal A) (⊥ : Ideal (A ⊗[B₂] B₁))
              Algebra.TensorProduct.includeLeftRingHom hbot_comap.symm
              (algebraMap A (Localization.AtPrime (⊥ : Ideal A)) a) :=
          (Localization.localRingHom_to_map (⊥ : Ideal A) (⊥ : Ideal (A ⊗[B₂] B₁))
            Algebra.TensorProduct.includeLeftRingHom hbot_comap.symm a).symm
        rw [hcomp_s, hcomp_a, ← map_mul, mul_comm, has]
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at hmul
      exact hmul
    have heq_tens : s ⊗ₜ[B₂] MonoidAlgebra.single (ofAdd n) (1 : ℂ) = a ⊗ₜ[B₂] (1 : B₁) :=
      IsLocalization.injective (Localization.AtPrime (⊥ : Ideal (A ⊗[B₂] B₁)))
        (by intro x hx; exact mem_nonZeroDivisors_of_ne_zero (Ideal.mem_bot.not.mp (Ideal.mem_primeCompl_iff.mp hx)))
        heq_loc
    -- Define the shifted `B₂`-linear functional `ψ_n : B₁ →ₗ[B₂] B₂` supported on `n + im(α)`.
    let ψ_fun : B₁ → B₂ := fun x =>
      x.coeff.sum fun k r =>
        if h : ∃ m : M₂, toAdd k = n + α m then
          MonoidAlgebra.single (ofAdd h.choose) (r * ((c (ofAdd h.choose))⁻¹ : ℂ))
        else 0
    have hψ_single : ∀ (x : M₁) (r : ℂ),
        ψ_fun (MonoidAlgebra.single (ofAdd x) r) =
        if h : ∃ m : M₂, x = n + α m then
          MonoidAlgebra.single (ofAdd h.choose) (r * ((c (ofAdd h.choose))⁻¹ : ℂ))
        else 0 := by
      intro x r
      change (MonoidAlgebra.single (ofAdd x) r).coeff.sum _ = _
      rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by split_ifs <;> simp)]
      simp only [toAdd_ofAdd]
    have hψ_add : ∀ x y : B₁, ψ_fun (x + y) = ψ_fun x + ψ_fun y := by
      intro x y
      change (x + y).coeff.sum _ = x.coeff.sum _ + y.coeff.sum _
      rw [MonoidAlgebra.coeff_add x y, Finsupp.sum_add_index']
      · intro k; split_ifs <;> simp
      · intro k r₁ r₂; split_ifs <;> simp [add_mul, MonoidAlgebra.single_add]
    have hψ_smul : ∀ (b : B₂) (x : B₁), ψ_fun (b • x) = b * ψ_fun x := by
      intro b x
      change ψ_fun (gAlg b * x) = b * ψ_fun x
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp [ψ_fun]
      | add b₁ b₂ ih₁ ih₂ => rw [map_add, add_mul, hψ_add, ih₁, ih₂, add_mul]
      | single k r =>
        obtain ⟨m₀, rfl⟩ := ofAdd.surjective k
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp [ψ_fun]
        | add x₁ x₂ ih₁ ih₂ => rw [mul_add, hψ_add, ih₁, ih₂, hψ_add, mul_add]
        | single k' r' =>
          obtain ⟨x', rfl⟩ := ofAdd.surjective k'
          have hgb : gAlg (MonoidAlgebra.single (ofAdd m₀) r) =
              MonoidAlgebra.single (ofAdd (α m₀)) (r * (c (ofAdd m₀) : ℂ)) := by
            have hsr : MonoidAlgebra.single (ofAdd m₀) r = r • MonoidAlgebra.single (ofAdd m₀) (1 : ℂ) := by
              rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [hsr, map_smul, hdecomp m₀, MonoidAlgebra.smul_single, smul_eq_mul]
          rw [hgb, MonoidAlgebra.single_mul_single, ← ofAdd_add, hψ_single, hψ_single]
          by_cases hex : ∃ m : M₂, x' = n + α m
          · have hex' : ∃ m : M₂, α m₀ + x' = n + α m := by
              obtain ⟨m, hm⟩ := hex
              exact ⟨m₀ + m, by rw [map_add, hm]; abel⟩
            rw [dite_eq_left_of_eq_true (eq_true hex'), dite_eq_left_of_eq_true (eq_true hex),
              MonoidAlgebra.single_mul_single, ← ofAdd_add]
            have hch : hex'.choose = m₀ + hex.choose := by
              apply hα_inj
              have h1 := hex'.choose_spec
              have h2 := hex.choose_spec
              have hx' : α m₀ + x' = α m₀ + (n + α hex.choose) := congrArg (α m₀ + ·) h2
              have h3 : n + α hex'.choose = n + (α m₀ + α hex.choose) := by
                rw [← h1, hx']; abel
              rw [map_add]
              exact add_left_cancel h3
            rw [hch]
            congr 1
            rw [ofAdd_add, map_mul, Units.val_mul, mul_inv_rev]
            field_simp [Units.ne_zero]
          · have hnot' : ¬ ∃ m : M₂, α m₀ + x' = n + α m := by
              rintro ⟨m, hm⟩
              apply hex
              refine ⟨m - m₀, ?_⟩
              rw [map_sub]
              have : x' = n + α m - α m₀ := eq_sub_of_add_eq' hm
              rw [this]; abel
            rw [dite_eq_right_of_eq_false (eq_false hnot'), dite_eq_right_of_eq_false (eq_false hex), mul_zero]
    let ψ_n : B₁ →ₗ[B₂] B₂ :=
      { toFun := ψ_fun, map_add' := hψ_add, map_smul' := hψ_smul }
    let evalA : A ⊗[B₂] B₁ →ₗ[B₂] A :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun b => a * algebraMap B₂ A (ψ_n b)
              map_add' := fun b₁ b₂ => by rw [map_add, map_add, mul_add]
              map_smul' := fun r b => by
                change a * algebraMap B₂ A (ψ_fun (r • b)) = r • (a * algebraMap B₂ A (ψ_fun b))
                rw [hψ_smul, map_mul, Algebra.smul_def]
                ring }
          map_add' := fun a₁ a₂ => by ext b; simp [add_mul]
          map_smul' := fun r a => by
            ext b
            change (r • a) * algebraMap B₂ A (ψ_n b) = r • (a * algebraMap B₂ A (ψ_n b))
            rw [Algebra.smul_def, Algebra.smul_def]
            ring }
    have heval := congrArg evalA heq_tens
    simp only [evalA, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk] at heval
    have hψ_n_n : ψ_n (MonoidAlgebra.single (ofAdd n) (1 : ℂ)) = 1 := by
      change ψ_fun (MonoidAlgebra.single (ofAdd n) (1 : ℂ)) = 1
      rw [hψ_single]
      have hex : ∃ m : M₂, n = n + α m := ⟨0, by simp⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have h0 : hex.choose = 0 := hα_inj (by
        have h1 := hex.choose_spec
        have : α hex.choose = 0 := by
          have := add_left_cancel (a := n) (h1.symm.trans (add_zero n).symm)
          exact this
        simpa using this)
      rw [h0]
      simp only [ofAdd_zero, map_one, inv_one, Units.val_one, mul_one]
      exact MonoidAlgebra.one_def.symm
    have hψ_n_1 : ψ_n 1 = 0 := by
      change ψ_fun (MonoidAlgebra.single (ofAdd (0 : M₁)) (1 : ℂ)) = 0
      rw [hψ_single]
      have hnot0 : ¬ ∃ m : M₂, (0 : M₁) = n + α m := by
        rintro ⟨m, hm⟩
        apply hnot
        refine ⟨-m, ?_⟩
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_left hm.symm).symm
      rw [dite_eq_right_of_eq_false (eq_false hnot0)]
    rw [hψ_n_n, hψ_n_1, map_one, map_zero, mul_one, mul_zero] at heval
    exact hs_ne heval
  -- Step C: Since `α : M₂ →+ M₁` is bijective, `gAlg` is a `ℂ`-algebra isomorphism, so `IsIso g`!
  let αEquiv : M₂ ≃+ M₁ := AddEquiv.ofBijective α ⟨hα_inj, hα_surj⟩
  let gAlgInv : B₁ →ₐ[ℂ] B₂ := MonoidAlgebra.lift ℂ B₂ _
    { toFun := fun k => MonoidAlgebra.single (ofAdd (αEquiv.symm (toAdd k)))
        ((c (ofAdd (αEquiv.symm (toAdd k))))⁻¹ : ℂ)
      map_one' := by
        simp only [toAdd_one, map_zero, ofAdd_zero, map_one, inv_one, Units.val_one]
        exact MonoidAlgebra.one_def.symm
      map_mul' := fun k₁ k₂ => by
        rw [toAdd_mul, map_add, ofAdd_add, map_mul, MonoidAlgebra.single_mul_single]
        congr 1
        rw [Units.val_mul, mul_inv_rev, mul_comm] }
  have hcomp1 : gAlgInv.comp gAlg = AlgHom.id ℂ B₂ := by
    apply MonoidAlgebra.algHom_ext
    · intro k
      obtain ⟨m, rfl⟩ := ofAdd.surjective k
      change gAlgInv (gAlg (MonoidAlgebra.single (ofAdd m) 1)) = MonoidAlgebra.single (ofAdd m) 1
      rw [hdecomp m]
      dsimp only [gAlgInv]
      rw [MonoidAlgebra.lift_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [show αEquiv.symm (α m) = m from αEquiv.symm_apply_apply m,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_inv_cancel₀ (c (ofAdd m)).ne_zero]
    · exact Subsingleton.elim _ _
  have hcomp2 : gAlg.comp gAlgInv = AlgHom.id ℂ B₁ := by
    apply MonoidAlgebra.algHom_ext
    · intro k
      obtain ⟨m, rfl⟩ := ofAdd.surjective k
      change gAlg (gAlgInv (MonoidAlgebra.single (ofAdd m) 1)) = MonoidAlgebra.single (ofAdd m) 1
      dsimp only [gAlgInv]
      rw [MonoidAlgebra.lift_single]
      simp only [one_smul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      have hsr : MonoidAlgebra.single (ofAdd (αEquiv.symm m)) ((c (ofAdd (αEquiv.symm m)))⁻¹ : ℂ) =
          ((c (ofAdd (αEquiv.symm m)))⁻¹ : ℂ) • MonoidAlgebra.single (ofAdd (αEquiv.symm m)) (1 : ℂ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsr, map_smul, hdecomp (αEquiv.symm m), MonoidAlgebra.smul_single, smul_eq_mul,
        show α (αEquiv.symm m) = m from αEquiv.apply_symm_apply m,
        inv_mul_cancel₀ (c (ofAdd (αEquiv.symm m))).ne_zero]
    · exact Subsingleton.elim _ _
  have : IsIso gSpec := by
    rw [hgSpec_eq]
    refine ⟨⟨Spec.map (CommRingCat.ofHom gAlgInv.toRingHom), ?_, ?_⟩⟩
    · rw [← Spec.map_comp]
      have : gRing.comp gAlgInv.toRingHom = RingHom.id B₁ :=
        congrArg AlgHom.toRingHom hcomp2
      rw [show CommRingCat.ofHom gAlgInv.toRingHom ≫ CommRingCat.ofHom gRing =
          CommRingCat.ofHom (gRing.comp gAlgInv.toRingHom) from rfl, this]
      exact Spec.map_id _
    · rw [← Spec.map_comp]
      have : gAlgInv.toRingHom.comp gRing = RingHom.id B₂ :=
        congrArg AlgHom.toRingHom hcomp1
      rw [show CommRingCat.ofHom gRing ≫ CommRingCat.ofHom gAlgInv.toRingHom =
          CommRingCat.ofHom (gAlgInv.toRingHom.comp gRing) from rfl, this]
      exact Spec.map_id _
  have hIsoLeft : IsIso gX.left := by
    have heq : gX.left = eT₁.hom ≫ gSpec ≫ eT₂.inv := by simp [gSpec, Category.assoc]
    rw [heq]; infer_instance
  have hIsoG : IsIso ((Over.forget 𝐒).map gX) := hIsoLeft
  have hIsoX : IsIso gX := isIso_of_reflects_iso gX (Over.forget 𝐒)
  have : IsIso g.hom.hom := hIsoX
  have : CategoryTheory.IsMonHom (inv g.hom.hom) :=
    { one_hom := by
        rw [← cancel_mono g.hom.hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          CategoryTheory.IsMonHom.one_hom]
      mul_hom := by
        rw [← cancel_mono g.hom.hom, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          Category.assoc, CategoryTheory.IsMonHom.mul_hom, ← Category.assoc,
          tensorHom_comp_tensorHom, IsIso.inv_hom_id, tensorHom_id, id_whiskerRight,
          Category.id_comp] }
  let gInv : TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank) ⟶
      TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank) :=
    { hom := { hom := inv g.hom.hom } }
  refine ⟨⟨gInv, ?_, ?_⟩⟩
  · ext; exact congrArg Over.Hom.left (IsIso.hom_inv_id g.hom.hom)
  · ext; exact congrArg Over.Hom.left (IsIso.inv_hom_id g.hom.hom)


/-! ### Helper 8: Aligning a regular toric chart to a fixed lattice and torus embedding -/

/-- The trivial cone `⊥` is a face of any toric cone. -/
theorem bot_isFaceOf_toric {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {σ : PointedCone ℝ V} (hσ : TauCeti.Toric.IsToricCone i σ) :
    (⊥ : PointedCone ℝ V).IsFaceOf σ := by
  refine ⟨fun x hx => by
      have hx0 : x = 0 := by simpa using hx
      rw [hx0]; exact zero_mem σ, ?_⟩
  intro x y a hx hy ha hxy
  have hxy0 : a • x + y = 0 := by simpa using hxy
  have hax : a • x ∈ σ := σ.smul_mem ha.le hx
  have hneg : -(a • x) ∈ σ := by
    have h2 : y = -(a • x) := eq_neg_of_add_eq_zero_left (add_comm (a • x) y ▸ hxy0)
    rw [← h2]; exact hy
  by_contra hx0
  exact hσ.salient _ hax (smul_ne_zero (ne_of_gt ha) (fun h => hx0 (h.symm ▸ zero_mem ⊥))) hneg

/-- Given a toric variety `Z₁` over `𝐒 = Spec ℂ` (a `ToricVarietyOver 𝐒`, with every local
ring a regular local ring), a fixed integral lattice `i₀ : N₀ →+ V₀`, and an open immersion
`ι₀ : affineToricScheme hi₀ ⊥ ⟶ Z₁` over `Spec ℂ` whose image is the dense torus of `Z₁`,
every point `z : Z₁` has a regular cone `σ_z` in `V₀` and an open immersion
`j_z : affineToricScheme hi₀ σ_z ⟶ Z₁` over `Spec ℂ` covering `z` and extending `ι₀` along
the face map. The base `Spec ℂ` is fixed as in the parent `chart_local_subdivision`
statement; no general-base claim is made. -/
private theorem align_toric_chart_to_fixed_lattice
    (Z₁ : ToricVarietyOver 𝐒)
    (hregZ : ∀ z : Z₁.X.left, IsRegularLocalRing (Z₁.X.left.presheaf.stalk z))
    {N₀ V₀ : Type} [AddCommGroup N₀] [AddCommGroup V₀] [Module ℝ V₀]
    {i₀ : N₀ →+ V₀} (hi₀ : TauCeti.Toric.IsIntegralLattice i₀)
    (ι₀ : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ Z₁.X.left) [IsOpenImmersion ι₀]
    (hι₀_over : ι₀ ≫ Z₁.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ ⊥))))
    (hι₀_range : Set.range ι₀ = Set.range Z₁.embedding.left)
    (z : Z₁.X.left) :
    ∃ (σ_z : PointedCone ℝ V₀) (hσ_z : TauCeti.Toric.IsRegularCone i₀ σ_z)
      (j_z : TauCeti.Toric.affineToricScheme hi₀ σ_z ⟶ Z₁.X.left)
      (_ : IsOpenImmersion j_z),
      z ∈ Set.range j_z ∧
      j_z ≫ Z₁.X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ_z))) ∧
      TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ_z.toIsToricCone) ≫ j_z = ι₀ := by
  classical
  obtain ⟨N, V, aN, aV, aM, i, hi, σ, hσ, Y, j, hj, yz, hjz, φ, hcompat, -, hreg, hφover,
      actionY, hmod⟩ :=
    toricVarietyOver_exists_toricChartAt Z₁ z
  let : AddCommGroup N := aN
  let : AddCommGroup V := aV
  let : Module ℝ V := aM
  have : IsOpenImmersion j := hj
  have hσreg : TauCeti.Toric.IsRegularCone i σ := hreg (hregZ z)
  have hbot_σ : (⊥ : PointedCone ℝ V).IsFaceOf σ := bot_isFaceOf_toric hσ
  have : IsOpenImmersion (TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ) :=
    hσ.rational.isOpenImmersion_faceAffineToricSchemeMap hi hbot_σ
  -- Lift `ι₀` through `j` and `φ` to an isomorphism `ψ_T : affineToricScheme hi₀ ⊥ ≅ affineToricScheme hi ⊥`.
  have hι₀_in_j : Set.range ι₀ ⊆ Set.range j := by
    rw [hι₀_range]
    -- `Y` is nonempty and `T`-invariant, and `Z₁.embedding` is dense and `T`-equivariant,
    -- so `U_T := Z₁.embedding⁻¹(Set.range j)` is nonempty and `(x, y) ↦ (x · y⁻¹) · u(y)` maps
    -- `T ×_𝐒 U_T` into `Y` over `fst ≫ Z₁.embedding : T ×_𝐒 U_T ⟶ Z₁`, where `fst` is surjective.
    let T_grp := splitTorusOver 𝐒 (ULift (Fin Z₁.rank))
    let T : Over 𝐒 := T_grp.X
    let : ModObj T (Over.mk (j ≫ Z₁.X.hom)) := actionY
    let : ModObj T Z₁.X := Z₁.action
    have : IsModHom T (Over.homMk j rfl : Over.mk (j ≫ Z₁.X.hom) ⟶ Z₁.X) := hmod
    have hU_nonempty : (Z₁.embedding.left ⁻¹' Set.range j).Nonempty := by
      have hne : (Set.range j).Nonempty := ⟨j yz, yz, rfl⟩
      obtain ⟨_, ht₀, ⟨t₀, rfl⟩⟩ :=
        Z₁.embedding_dense.inter_open_nonempty (Set.range j) j.isOpenEmbedding.isOpen_range hne
      exact ⟨t₀, ht₀⟩
    obtain ⟨t₀, ht₀⟩ := hU_nonempty
    let U_T : T.left.Opens := Z₁.embedding.left ⁻¹ᵁ j.opensRange
    have ht₀' : t₀ ∈ U_T := ht₀
    have hS_sub : ∀ s₁ s₂ : 𝐒, s₁ = s₂ := fun s₁ s₂ =>
      PrimeSpectrum.ext (Ideal.ext fun a => by
        have hbot : ∀ s : 𝐒, s.asIdeal = ⊥ := fun s =>
          (Ideal.eq_bot_or_top s.asIdeal).resolve_right s.isPrime.ne_top
        rw [hbot s₁, hbot s₂])
    have hU_surj : Surjective (U_T.ι ≫ T.hom) := ⟨fun s => ⟨⟨t₀, ht₀'⟩, hS_sub _ _⟩⟩
    let u : U_T.toScheme ⟶ Y :=
      IsOpenImmersion.lift j (U_T.ι ≫ Z₁.embedding.left) (by rintro _ ⟨⟨t, ht⟩, rfl⟩; exact ht)
    have hu : u ≫ j = U_T.ι ≫ Z₁.embedding.left := IsOpenImmersion.lift_fac _ _ _
    let Y_ov : Over 𝐒 := Over.mk (j ≫ Z₁.X.hom)
    let U_ov : Over 𝐒 := Over.mk (U_T.ι ≫ T.hom)
    let u_ov : U_ov ⟶ Y_ov := Over.homMk u (by
      change (u ≫ j) ≫ Z₁.X.hom = U_T.ι ≫ T.hom
      rw [hu, Category.assoc, Over.w Z₁.embedding])
    let ι_ov : U_ov ⟶ T := Over.homMk U_T.ι rfl
    let j_ov : Y_ov ⟶ Z₁.X := Over.homMk j rfl
    let fst_ov : T ⊗ U_ov ⟶ T := CartesianMonoidalCategory.fst T U_ov
    let snd_ov : T ⊗ U_ov ⟶ U_ov := CartesianMonoidalCategory.snd T U_ov
    let h_ov : T ⊗ U_ov ⟶ Y_ov :=
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
        (snd_ov ≫ u_ov) ≫ actionY.smul
    have h_ov_j : h_ov ≫ j_ov = fst_ov ≫ Z₁.embedding := by
      have hu_j : u_ov ≫ j_ov = ι_ov ≫ Z₁.embedding := by
        ext; exact hu
      have hmul_cancel :
          CartesianMonoidalCategory.lift
            (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
            (snd_ov ≫ ι_ov) ≫ MonObj.mul = fst_ov := by
        have h1 :
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
              (snd_ov ≫ ι_ov) =
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv))
              (snd_ov ≫ ι_ov) ≫ (MonObj.mul ▷ T) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [h1, Category.assoc, MonObj.mul_assoc]
        have h2 :
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv))
              (snd_ov ≫ ι_ov) ≫ (α_ T T T).hom =
            CartesianMonoidalCategory.lift fst_ov
              (snd_ov ≫ ι_ov ≫ CartesianMonoidalCategory.lift GrpObj.inv (𝟙 T)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · apply CartesianMonoidalCategory.hom_ext <;> simp
        have h3 :
            CartesianMonoidalCategory.lift fst_ov
              (snd_ov ≫ ι_ov ≫ CartesianMonoidalCategory.lift GrpObj.inv (𝟙 T)) ≫
              (T ◁ MonObj.mul) =
            CartesianMonoidalCategory.lift fst_ov
              (snd_ov ≫ ι_ov ≫ (CartesianMonoidalCategory.lift GrpObj.inv (𝟙 T) ≫ MonObj.mul)) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd,
              CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd,
              Category.assoc, Category.assoc]
        rw [← Category.assoc, h2, ← Category.assoc, h3, GrpObj.left_inv]
        have h4 :
            CartesianMonoidalCategory.lift fst_ov
              (snd_ov ≫ ι_ov ≫ SemiCartesianMonoidalCategory.toUnit T ≫ (MonObj.one (X := T))) =
            fst_ov ≫ (ρ_ T).inv ≫ (T ◁ (MonObj.one (X := T))) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp only [CartesianMonoidalCategory.lift_snd, Category.assoc,
              CartesianMonoidalCategory.whiskerLeft_snd]
            rw [← Category.assoc snd_ov, ← Category.assoc (snd_ov ≫ ι_ov),
              ← Category.assoc fst_ov, ← Category.assoc (fst_ov ≫ (ρ_ T).inv)]
            exact congrArg (· ≫ MonObj.one) (Subsingleton.elim _ _)
        rw [h4, Category.assoc, Category.assoc, MonObj.mul_one]
        simp
      calc h_ov ≫ j_ov
          = CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
              (snd_ov ≫ u_ov) ≫ (actionY.smul ≫ j_ov) := by simp only [h_ov, Category.assoc]
        _ = CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
              (snd_ov ≫ u_ov) ≫ ((T ◁ j_ov) ≫ Z₁.action.smul) := by
              have hsmul : actionY.smul ≫ j_ov = (T ◁ j_ov) ≫ Z₁.action.smul :=
                IsModHom.smul_hom (A := T) (f := j_ov)
              rw [hsmul]
        _ = (CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
              (snd_ov ≫ ι_ov) ≫ (T ◁ Z₁.embedding)) ≫ Z₁.action.smul := by
              rw [← Category.assoc]
              congr 1
              apply CartesianMonoidalCategory.hom_ext
              · simp
              · simp [Category.assoc, hu_j]
        _ = CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.lift fst_ov (snd_ov ≫ ι_ov ≫ GrpObj.inv) ≫ MonObj.mul)
              (snd_ov ≫ ι_ov) ≫ (MonObj.mul ≫ Z₁.embedding) := by
              rw [Category.assoc, Z₁.action_extends_multiplication]
        _ = fst_ov ≫ Z₁.embedding := by rw [← Category.assoc, hmul_cancel]
    let P_ov : Over 𝐒 := Over.mk (pullback.fst T.hom U_ov.hom ≫ T.hom)
    let liftP : P_ov ⟶ T ⊗ U_ov :=
      CartesianMonoidalCategory.lift
        (Over.homMk (pullback.fst T.hom U_ov.hom) rfl)
        (Over.homMk (pullback.snd T.hom U_ov.hom) pullback.condition.symm)
    have hliftP_fst : (liftP ≫ fst_ov).left = pullback.fst T.hom U_ov.hom := by
      have : liftP ≫ fst_ov = Over.homMk (pullback.fst T.hom U_ov.hom) rfl := by
        simp [liftP, fst_ov]
      exact congrArg Over.Hom.left this
    have hpb_surj : Surjective (pullback.fst T.hom U_ov.hom) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback T.hom U_ov.hom).flip hU_surj
    rintro _ ⟨t, rfl⟩
    obtain ⟨w, hw⟩ := hpb_surj.surj t
    refine ⟨(liftP ≫ h_ov).left w, ?_⟩
    have hcomm : (liftP ≫ h_ov).left ≫ j = pullback.fst T.hom U_ov.hom ≫ Z₁.embedding.left := by
      have := congrArg Over.Hom.left (show liftP ≫ h_ov ≫ j_ov = liftP ≫ fst_ov ≫ Z₁.embedding by
        rw [h_ov_j])
      simpa only [Over.comp_left, j_ov, Over.homMk_left, ← Category.assoc, hliftP_fst] using this
    have hpt := congrFun (congrArg (fun m => m.base) hcomm) w
    simpa [hw] using hpt
  let ι₀_Y : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ Y := IsOpenImmersion.lift j ι₀ hι₀_in_j
  have hι₀_Y_fac : ι₀_Y ≫ j = ι₀ := IsOpenImmersion.lift_fac j ι₀ hι₀_in_j
  have hι₀_in_T : Set.range (ι₀_Y ≫ φ.hom) ⊆
      Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ) := by
    rintro _ ⟨x, rfl⟩
    refine (hcompat (ι₀_Y x)).mp ?_
    change (ι₀_Y ≫ j) x ∈ Set.range Z₁.embedding.left
    rw [hι₀_Y_fac, ← hι₀_range]
    exact ⟨x, rfl⟩
  let ψ_T_hom : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ TauCeti.Toric.affineToricScheme hi ⊥ :=
    IsOpenImmersion.lift (TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ) (ι₀_Y ≫ φ.hom) hι₀_in_T
  have hψ_T_fac : ψ_T_hom ≫ TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ = ι₀_Y ≫ φ.hom :=
    IsOpenImmersion.lift_fac _ _ hι₀_in_T
  have : IsOpenImmersion ψ_T_hom := by
    have : IsOpenImmersion (ψ_T_hom ≫ TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ) := by
      rw [hψ_T_fac]
      have : IsOpenImmersion ι₀_Y := IsOpenImmersion.of_comp ι₀_Y j
      infer_instance
    exact IsOpenImmersion.of_comp ψ_T_hom (TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ)
  have hψ_T_surj : Surjective ψ_T_hom := ⟨fun u => by
    have hu_emb : j (φ.inv (TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ u)) ∈
        Set.range Z₁.embedding.left :=
      (hcompat _).mpr ⟨u, by
        have h1 := congrFun (congrArg (fun m => m.base) φ.inv_hom_id)
          (TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ u)
        exact h1.symm⟩
    rw [← hι₀_range] at hu_emb
    obtain ⟨x, hx⟩ := hu_emb
    refine ⟨x, ?_⟩
    apply (TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ).isOpenEmbedding.injective
    apply (ConcreteCategory.bijective_of_isIso φ.inv.base).1
    apply j.isOpenEmbedding.injective
    have h1 := congrFun (congrArg (fun m => m.base)
      (show ψ_T_hom ≫ TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ ≫ φ.inv ≫ j = ι₀ by
        rw [← Category.assoc, hψ_T_fac, Category.assoc, Iso.hom_inv_id_assoc, hι₀_Y_fac])) x
    exact h1.trans hx⟩
  have : IsIso ψ_T_hom := (isIso_iff_isOpenImmersion_and_surjective ψ_T_hom).mpr ⟨inferInstance, hψ_T_surj⟩
  let ψ_T : TauCeti.Toric.affineToricScheme hi₀ ⊥ ≅ TauCeti.Toric.affineToricScheme hi ⊥ := asIso ψ_T_hom
  have hψ_T_over : ψ_T.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi ⊥))) =
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ ⊥))) := by
    have hface_over : TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi ⊥))) := by
      rw [TauCeti.Toric.faceAffineToricSchemeMap_def, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      exact AlgHom.commutes (TauCeti.Toric.faceAffineCoordinateRingMap hi hbot_σ) a
    calc ψ_T.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi ⊥)))
        = (ψ_T.hom ≫ TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ))) := by
          rw [← hface_over, Category.assoc]
      _ = ι₀_Y ≫ φ.hom ≫ Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ))) := by
          rw [show ψ_T.hom = ψ_T_hom from rfl, hψ_T_fac, Category.assoc]
      _ = ι₀_Y ≫ j ≫ Z₁.X.hom := by rw [hφover]
      _ = ι₀ ≫ Z₁.X.hom := by rw [← Category.assoc, hι₀_Y_fac]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ ⊥))) := hι₀_over
  -- Pass to `ℂ`-algebra isomorphism on the full character group monoid algebras.
  let hdual_bot : ∀ {N' V' : Type} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V']
      {i' : N' →+ V'} (hi' : TauCeti.Toric.IsIntegralLattice i'),
      TauCeti.Toric.dualSemigroup hi' (⊥ : PointedCone ℝ V') ≃+ (N' →+ ℤ) := fun hi' =>
    { toFun := Subtype.val
      invFun := fun m => ⟨m, (TauCeti.Toric.mem_dualSemigroup hi' m).mpr fun x hx => by
        have hx0 : x = 0 := by simpa using hx
        rw [hx0, map_zero]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eBot : TauCeti.Toric.affineCoordinateRing hi ⊥ ≃ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)) :=
    MonoidAlgebra.domCongr ℂ ℂ (hdual_bot hi).toMultiplicative
  let eBot₀ : TauCeti.Toric.affineCoordinateRing hi₀ ⊥ ≃ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative (N₀ →+ ℤ)) :=
    MonoidAlgebra.domCongr ℂ ℂ (hdual_bot hi₀).toMultiplicative
  let ψRing : TauCeti.Toric.affineCoordinateRing hi ⊥ →+* TauCeti.Toric.affineCoordinateRing hi₀ ⊥ :=
    (Spec.preimage ψ_T.hom).hom
  let ψRingInv : TauCeti.Toric.affineCoordinateRing hi₀ ⊥ →+* TauCeti.Toric.affineCoordinateRing hi ⊥ :=
    (Spec.preimage ψ_T.inv).hom
  have hψRing_spec : Spec.map (CommRingCat.ofHom ψRing) = ψ_T.hom := Spec.map_preimage ψ_T.hom
  have hψRingInv_spec : Spec.map (CommRingCat.ofHom ψRingInv) = ψ_T.inv := Spec.map_preimage ψ_T.inv
  let ψRingAlg : TauCeti.Toric.affineCoordinateRing hi ⊥ →ₐ[ℂ]
      TauCeti.Toric.affineCoordinateRing hi₀ ⊥ :=
    { toRingHom := ψRing
      commutes' := fun a => by
        have hcomp : Spec.map (CommRingCat.ofHom (ψRing.comp (algebraMap ℂ _))) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ _)) := by
          rw [show CommRingCat.ofHom (ψRing.comp (algebraMap ℂ _)) =
              CommRingCat.ofHom (algebraMap ℂ _) ≫ CommRingCat.ofHom ψRing from rfl,
            Spec.map_comp, hψRing_spec]
          exact hψ_T_over
        exact ConcreteCategory.congr_hom (Spec.map_injective hcomp) a }
  let ψRingInvAlg : TauCeti.Toric.affineCoordinateRing hi₀ ⊥ →ₐ[ℂ]
      TauCeti.Toric.affineCoordinateRing hi ⊥ :=
    { toRingHom := ψRingInv
      commutes' := fun a => by
        have hcomp : Spec.map (CommRingCat.ofHom (ψRingInv.comp (algebraMap ℂ _))) =
            Spec.map (CommRingCat.ofHom (algebraMap ℂ _)) := by
          rw [show CommRingCat.ofHom (ψRingInv.comp (algebraMap ℂ _)) =
              CommRingCat.ofHom (algebraMap ℂ _) ≫ CommRingCat.ofHom ψRingInv from rfl,
            Spec.map_comp, hψRingInv_spec]
          rw [Iso.inv_comp_eq, hψ_T_over]
        exact ConcreteCategory.congr_hom (Spec.map_injective hcomp) a }
  let ψAlg : MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)) →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative (N₀ →+ ℤ)) :=
    eBot₀.toAlgHom.comp (ψRingAlg.comp eBot.symm.toAlgHom)
  let ψAlgInv : MonoidAlgebra ℂ (Multiplicative (N₀ →+ ℤ)) →ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)) :=
    eBot.toAlgHom.comp (ψRingInvAlg.comp eBot₀.symm.toAlgHom)
  have hψ_left_inv : ∀ x, ψAlgInv (ψAlg x) = x := fun x => by
    have hcomp : ψRingInv.comp ψRing = RingHom.id _ := by
      have hs : Spec.map (CommRingCat.ofHom (ψRingInv.comp ψRing)) =
          Spec.map (CommRingCat.ofHom (RingHom.id _)) := by
        rw [show CommRingCat.ofHom (ψRingInv.comp ψRing) =
            CommRingCat.ofHom ψRing ≫ CommRingCat.ofHom ψRingInv from rfl,
          Spec.map_comp, hψRing_spec, hψRingInv_spec, Iso.inv_hom_id,
          show CommRingCat.ofHom (RingHom.id _) = 𝟙 _ from rfl, Spec.map_id]
      apply RingHom.ext; intro y; exact ConcreteCategory.congr_hom (Spec.map_injective hs) y
    have h1 := RingHom.congr_fun hcomp (eBot.symm x)
    simpa [ψAlg, ψAlgInv, ψRingAlg, ψRingInvAlg] using congrArg eBot h1
  have hψ_right_inv : ∀ y, ψAlg (ψAlgInv y) = y := fun y => by
    have hcomp : ψRing.comp ψRingInv = RingHom.id _ := by
      have hs : Spec.map (CommRingCat.ofHom (ψRing.comp ψRingInv)) =
          Spec.map (CommRingCat.ofHom (RingHom.id _)) := by
        rw [show CommRingCat.ofHom (ψRing.comp ψRingInv) =
            CommRingCat.ofHom ψRingInv ≫ CommRingCat.ofHom ψRing from rfl,
          Spec.map_comp, hψRing_spec, hψRingInv_spec, Iso.hom_inv_id,
          show CommRingCat.ofHom (RingHom.id _) = 𝟙 _ from rfl, Spec.map_id]
      apply RingHom.ext; intro x; exact ConcreteCategory.congr_hom (Spec.map_injective hs) x
    have h1 := RingHom.congr_fun hcomp (eBot₀.symm y)
    simpa [ψAlg, ψAlgInv, ψRingAlg, ψRingInvAlg] using congrArg eBot₀ h1
  -- Decompose `ψAlg` and `ψAlgInv` using Helper 2!
  have := hi.free
  have := hi.finite
  have := hi₀.free
  have := hi₀.finite
  have hfree_dual : ∀ {M : Type} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M],
      Module.Free ℤ (M →+ ℤ) ∧ Module.Finite ℤ (M →+ ℤ) := fun {M} _ _ _ => by
    let eDual : (M →+ ℤ) ≃ₗ[ℤ] Module.Dual ℤ M :=
      { toFun := AddMonoidHom.toIntLinearMap
        invFun := LinearMap.toAddMonoidHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨Module.Free.of_equiv eDual.symm, Module.Finite.equiv eDual.symm⟩
  have : Module.Free ℤ (N →+ ℤ) := (hfree_dual (M := N)).1
  have : Module.Finite ℤ (N →+ ℤ) := (hfree_dual (M := N)).2
  have : Module.Free ℤ (N₀ →+ ℤ) := (hfree_dual (M := N₀)).1
  have : Module.Finite ℤ (N₀ →+ ℤ) := (hfree_dual (M := N₀)).2
  obtain ⟨α_fwd, c_fwd, hfwd⟩ := monoidAlgebra_algHom_single_decomp ψAlg
  obtain ⟨α_inv, c_inv, hinv⟩ := monoidAlgebra_algHom_single_decomp ψAlgInv
  have hα_left : ∀ m : N →+ ℤ, α_inv (α_fwd m) = m := fun m => by
    have h1 := hψ_left_inv (MonoidAlgebra.single (ofAdd m) (1 : ℂ))
    rw [hfwd m, show MonoidAlgebra.single (ofAdd (α_fwd m)) (c_fwd (ofAdd m) : ℂ) =
        (c_fwd (ofAdd m) : ℂ) • MonoidAlgebra.single (ofAdd (α_fwd m)) (1 : ℂ) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, hinv (α_fwd m),
      MonoidAlgebra.smul_single, smul_eq_mul] at h1
    have h2 := congrArg (fun f : MonoidAlgebra ℂ (Multiplicative (N →+ ℤ)) => f.coeff (ofAdd m)) h1
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
    by_contra hne
    have hne' : ofAdd (α_inv (α_fwd m)) ≠ ofAdd m := fun h => hne (ofAdd.injective h)
    rw [Finsupp.single_eq_of_ne hne'.symm] at h2
    exact zero_ne_one h2
  have hα_right : ∀ m₀ : N₀ →+ ℤ, α_fwd (α_inv m₀) = m₀ := fun m₀ => by
    have h1 := hψ_right_inv (MonoidAlgebra.single (ofAdd m₀) (1 : ℂ))
    rw [hinv m₀, show MonoidAlgebra.single (ofAdd (α_inv m₀)) (c_inv (ofAdd m₀) : ℂ) =
        (c_inv (ofAdd m₀) : ℂ) • MonoidAlgebra.single (ofAdd (α_inv m₀)) (1 : ℂ) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, hfwd (α_inv m₀),
      MonoidAlgebra.smul_single, smul_eq_mul] at h1
    have h2 := congrArg (fun f : MonoidAlgebra ℂ (Multiplicative (N₀ →+ ℤ)) => f.coeff (ofAdd m₀)) h1
    rw [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h2
    by_contra hne
    have hne' : ofAdd (α_fwd (α_inv m₀)) ≠ ofAdd m₀ := fun h => hne (ofAdd.injective h)
    rw [Finsupp.single_eq_of_ne hne'.symm] at h2
    exact zero_ne_one h2
  let α : (N →+ ℤ) ≃+ (N₀ →+ ℤ) :=
    { toFun := α_fwd, invFun := α_inv, left_inv := hα_left, right_inv := hα_right,
      map_add' := α_fwd.map_add' }
  -- Dualize `α` to `f : N ≃+ N₀` and extend to `e : V ≃ₗ[ℝ] V₀`.
  let b := Module.Free.chooseBasis ℤ N
  let b₀ := Module.Free.chooseBasis ℤ N₀
  let : Fintype (Module.Free.ChooseBasisIndex ℤ N) := Fintype.ofFinite _
  let : Fintype (Module.Free.ChooseBasisIndex ℤ N₀) := Fintype.ofFinite _
  let f_fwd : N →+ N₀ :=
    { toFun := fun n => ∑ j, (α.symm (b₀.coord j).toAddMonoidHom n) • b₀ j
      map_zero' := by simp
      map_add' := fun n₁ n₂ => by simp only [map_add, add_smul, Finset.sum_add_distrib] }
  let f_inv : N₀ →+ N :=
    { toFun := fun n₀ => ∑ k, (α (b.coord k).toAddMonoidHom n₀) • b k
      map_zero' := by simp
      map_add' := fun n₁ n₂ => by simp only [map_add, add_smul, Finset.sum_add_distrib] }
  have hdual_pair : ∀ (m : N →+ ℤ) (n : N), (α m) (f_fwd n) = m n := by
    intro m n
    have hdecomp_m₀ : α m = ∑ j, ((α m) (b₀ j)) • (b₀.coord j).toAddMonoidHom := by
      ext n₀
      rw [AddMonoidHom.finsetSum_apply]
      conv_lhs => rw [← b₀.sum_repr n₀]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    have hdecomp_m : m = ∑ j, ((α m) (b₀ j)) • α.symm (b₀.coord j).toAddMonoidHom := by
      have h1 := congrArg α.symm hdecomp_m₀
      rw [α.symm_apply_apply, map_sum] at h1
      convert h1 using 2 with j
      rw [map_zsmul]
    conv_rhs => rw [hdecomp_m]
    rw [AddMonoidHom.finsetSum_apply]
    simp only [f_fwd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul,
      AddMonoidHom.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _; ring
  have hdual_pair_inv : ∀ (m₀ : N₀ →+ ℤ) (n₀ : N₀), (α.symm m₀) (f_inv n₀) = m₀ n₀ := by
    intro m₀ n₀
    have hdecomp_m : α.symm m₀ = ∑ k, ((α.symm m₀) (b k)) • (b.coord k).toAddMonoidHom := by
      ext n
      rw [AddMonoidHom.finsetSum_apply]
      conv_lhs => rw [← b.sum_repr n]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    have hdecomp_m₀ : m₀ = ∑ k, ((α.symm m₀) (b k)) • α (b.coord k).toAddMonoidHom := by
      have h1 := congrArg α hdecomp_m
      rw [α.apply_symm_apply, map_sum] at h1
      convert h1 using 2 with k
      rw [map_zsmul]
    conv_rhs => rw [hdecomp_m₀]
    rw [AddMonoidHom.finsetSum_apply]
    simp only [f_inv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul,
      AddMonoidHom.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k _; ring
  have hf_left : ∀ n : N, f_inv (f_fwd n) = n := fun n => by
    apply b.repr.injective
    ext k
    have h1 := hdual_pair_inv (α (b.coord k).toAddMonoidHom) (f_fwd n)
    rw [α.symm_apply_apply, hdual_pair] at h1
    simpa [Module.Basis.coord_apply] using h1
  have hf_right : ∀ n₀ : N₀, f_fwd (f_inv n₀) = n₀ := fun n₀ => by
    apply b₀.repr.injective
    ext j
    have h1 := hdual_pair (α.symm (b₀.coord j).toAddMonoidHom) (f_inv n₀)
    rw [α.apply_symm_apply, hdual_pair_inv] at h1
    simpa [Module.Basis.coord_apply] using h1
  let f : N ≃+ N₀ :=
    { toFun := f_fwd, invFun := f_inv, left_inv := hf_left, right_inv := hf_right,
      map_add' := f_fwd.map_add' }
  let B : Module.Basis _ ℝ V := hi.isBaseChange.basis b
  let B₀ : Module.Basis _ ℝ V₀ := hi₀.isBaseChange.basis b₀
  let e_fwd : V →ₗ[ℝ] V₀ := B.constr ℝ (fun k => i₀ (f (b k)))
  let e_inv : V₀ →ₗ[ℝ] V := B₀.constr ℝ (fun j => i (f.symm (b₀ j)))
  have hfe : ∀ n : N, e_fwd (i n) = i₀ (f n) := fun n => by
    conv_lhs => rw [← b.sum_repr n]
    conv_rhs => rw [← b.sum_repr n]
    simp only [map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro k _
    have hBk : i (b k) = B k := (hi.isBaseChange.basis_apply b k).symm
    rw [hBk, Module.Basis.constr_basis]
  have hfe_inv : ∀ n₀ : N₀, e_inv (i₀ n₀) = i (f.symm n₀) := fun n₀ => by
    conv_lhs => rw [← b₀.sum_repr n₀]
    conv_rhs => rw [← b₀.sum_repr n₀]
    simp only [map_sum, map_zsmul]
    apply Finset.sum_congr rfl
    intro j _
    have hBj : i₀ (b₀ j) = B₀ j := (hi₀.isBaseChange.basis_apply b₀ j).symm
    rw [hBj, Module.Basis.constr_basis]
  let e : V ≃ₗ[ℝ] V₀ :=
    LinearEquiv.ofLinearMap e_fwd e_inv
      (B₀.ext fun j => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, e_inv, Module.Basis.constr_basis,
          hfe, f.apply_symm_apply]
        exact (hi₀.isBaseChange.basis_apply b₀ j).symm)
      (B.ext fun k => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, e_fwd, Module.Basis.constr_basis,
          hfe_inv, f.symm_apply_apply]
        exact (hi.isBaseChange.basis_apply b k).symm)
  -- Transport `σ` along `e`!
  let σ_z : PointedCone ℝ V₀ := PointedCone.map (e : V →ₗ[ℝ] V₀) σ
  have hσ_z : TauCeti.Toric.IsRegularCone i₀ σ_z := hσreg.map_equiv hfe
  -- Check `m ∈ dualSemigroup hi σ ↔ α m ∈ dualSemigroup hi₀ σ_z`.
  have hreal_pair : ∀ (m : N →+ ℤ) (v : V),
      hi₀.realCharacter (α m) (e v) = hi.realCharacter m v := fun m v => by
    have hlin : (hi₀.realCharacter (α m)).comp (e : V →ₗ[ℝ] V₀) = hi.realCharacter m := by
      apply B.ext; intro k
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hBk : B k = i (b k) := hi.isBaseChange.basis_apply b k
      rw [hBk, show e (i (b k)) = i₀ (f_fwd (b k)) from hfe (b k),
        hi₀.realCharacter_apply, hi.realCharacter_apply, hdual_pair]
    exact LinearMap.congr_fun hlin v
  have hdual_mem : ∀ m : N →+ ℤ,
      m ∈ TauCeti.Toric.dualSemigroup hi σ ↔ α m ∈ TauCeti.Toric.dualSemigroup hi₀ σ_z := by
    intro m
    rw [TauCeti.Toric.mem_dualSemigroup, TauCeti.Toric.mem_dualSemigroup]
    constructor
    · intro hm v₀ hv₀
      obtain ⟨v, hv, rfl⟩ := PointedCone.mem_map.mp hv₀
      rw [show (e : V →ₗ[ℝ] V₀) v = e v from rfl, hreal_pair]
      exact hm hv
    · intro hm v hv
      rw [← hreal_pair]
      exact hm (PointedCone.mem_map.mpr ⟨v, hv, rfl⟩)
  -- Build the `ℂ`-algebra isomorphism `Θ : affineCoordinateRing hi σ ≃ₐ[ℂ] affineCoordinateRing hi₀ σ_z`
  -- incorporating the torus character `c_fwd`, so it agrees with `ψRing` on the dense torus!
  let α_cone : TauCeti.Toric.dualSemigroup hi σ ≃+ TauCeti.Toric.dualSemigroup hi₀ σ_z :=
    { toFun := fun m => ⟨α m.1, (hdual_mem m.1).mp m.2⟩
      invFun := fun m₀ => ⟨α.symm m₀.1, (hdual_mem (α.symm m₀.1)).mpr (by simp [m₀.2])⟩
      left_inv := fun m => Subtype.ext (α.symm_apply_apply m.1)
      right_inv := fun m₀ => Subtype.ext (α.apply_symm_apply m₀.1)
      map_add' := fun m₁ m₂ => Subtype.ext (map_add α m₁.1 m₂.1) }
  let Θ_fwd : TauCeti.Toric.affineCoordinateRing hi σ →ₐ[ℂ]
      TauCeti.Toric.affineCoordinateRing hi₀ σ_z :=
    MonoidAlgebra.lift ℂ _ _
      { toFun := fun k => MonoidAlgebra.single (ofAdd (α_cone (toAdd k)))
          (c_fwd (ofAdd (toAdd k).1) : ℂ)
        map_one' := by
          simp only [toAdd_one, map_zero, ofAdd_zero, AddSubmonoid.coe_zero, map_one, Units.val_one]
          exact MonoidAlgebra.one_def.symm
        map_mul' := fun k₁ k₂ => by
          simp only [toAdd_mul, map_add, ofAdd_add, AddSubmonoid.coe_add, map_mul,
            MonoidAlgebra.single_mul_single, Units.val_mul] }
  let Θ_inv : TauCeti.Toric.affineCoordinateRing hi₀ σ_z →ₐ[ℂ]
      TauCeti.Toric.affineCoordinateRing hi σ :=
    MonoidAlgebra.lift ℂ _ _
      { toFun := fun k => MonoidAlgebra.single (ofAdd (α_cone.symm (toAdd k)))
          ((c_fwd (ofAdd (α_cone.symm (toAdd k)).1))⁻¹ : ℂ)
        map_one' := by
          simp only [toAdd_one, map_zero, ofAdd_zero, AddSubmonoid.coe_zero, map_one, inv_one,
            Units.val_one]
          exact MonoidAlgebra.one_def.symm
        map_mul' := fun k₁ k₂ => by
          simp only [toAdd_mul, map_add, ofAdd_add, AddSubmonoid.coe_add, map_mul,
            MonoidAlgebra.single_mul_single]
          congr 1
          rw [Units.val_mul, mul_inv_rev, mul_comm] }
  have hΘ_left : Θ_inv.comp Θ_fwd = AlgHom.id ℂ _ := by
    apply MonoidAlgebra.algHom_ext
    · intro k
      obtain ⟨m, rfl⟩ := ofAdd.surjective k
      change Θ_inv (Θ_fwd (MonoidAlgebra.single (ofAdd m) 1)) = MonoidAlgebra.single (ofAdd m) 1
      dsimp only [Θ_fwd, Θ_inv]
      rw [MonoidAlgebra.lift_single, one_smul]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [MonoidAlgebra.lift_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, α_cone.symm_apply_apply,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_inv_cancel₀ (c_fwd (ofAdd m.1)).ne_zero]
    · exact Subsingleton.elim _ _
  have hΘ_right : Θ_fwd.comp Θ_inv = AlgHom.id ℂ _ := by
    apply MonoidAlgebra.algHom_ext
    · intro k
      obtain ⟨m₀, rfl⟩ := ofAdd.surjective k
      change Θ_fwd (Θ_inv (MonoidAlgebra.single (ofAdd m₀) 1)) = MonoidAlgebra.single (ofAdd m₀) 1
      dsimp only [Θ_fwd, Θ_inv]
      rw [MonoidAlgebra.lift_single, one_smul]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [MonoidAlgebra.lift_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, α_cone.apply_symm_apply,
        MonoidAlgebra.smul_single, smul_eq_mul, inv_mul_cancel₀ (c_fwd (ofAdd (α_cone.symm m₀).1)).ne_zero]
    · exact Subsingleton.elim _ _
  let Spec_Θ : TauCeti.Toric.affineToricScheme hi₀ σ_z ≅ TauCeti.Toric.affineToricScheme hi σ :=
    { hom := Spec.map (CommRingCat.ofHom Θ_fwd.toRingHom)
      inv := Spec.map (CommRingCat.ofHom Θ_inv.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp]
        have : Θ_fwd.toRingHom.comp Θ_inv.toRingHom = RingHom.id _ :=
          congrArg AlgHom.toRingHom hΘ_right
        rw [show CommRingCat.ofHom Θ_inv.toRingHom ≫ CommRingCat.ofHom Θ_fwd.toRingHom =
            CommRingCat.ofHom (Θ_fwd.toRingHom.comp Θ_inv.toRingHom) from rfl, this]
        exact Spec.map_id _
      inv_hom_id := by
        rw [← Spec.map_comp]
        have : Θ_inv.toRingHom.comp Θ_fwd.toRingHom = RingHom.id _ :=
          congrArg AlgHom.toRingHom hΘ_left
        rw [show CommRingCat.ofHom Θ_fwd.toRingHom ≫ CommRingCat.ofHom Θ_inv.toRingHom =
            CommRingCat.ofHom (Θ_inv.toRingHom.comp Θ_fwd.toRingHom) from rfl, this]
        exact Spec.map_id _ }
  let j_z : TauCeti.Toric.affineToricScheme hi₀ σ_z ⟶ Z₁.X.left := Spec_Θ.hom ≫ φ.inv ≫ j
  have hface_compat :
      TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ_z.toIsToricCone) ≫
        Spec_Θ.hom =
      ψ_T.hom ≫ TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ := by
    rw [← hψRing_spec, TauCeti.Toric.faceAffineToricSchemeMap_def,
      TauCeti.Toric.faceAffineToricSchemeMap_def]
    simp only [Spec_Θ, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    have halg : (TauCeti.Toric.faceAffineCoordinateRingMap hi₀
          (bot_isFaceOf_toric hσ_z.toIsToricCone)).comp Θ_fwd =
        ψRingAlg.comp (TauCeti.Toric.faceAffineCoordinateRingMap hi hbot_σ) := by
      apply MonoidAlgebra.algHom_ext
      · intro k
        obtain ⟨m, rfl⟩ := ofAdd.surjective k
        apply eBot₀.injective
        have hlhs : eBot₀ ((TauCeti.Toric.faceAffineCoordinateRingMap hi₀
              (bot_isFaceOf_toric hσ_z.toIsToricCone))
              (Θ_fwd (MonoidAlgebra.single (ofAdd m) 1))) =
            MonoidAlgebra.single (ofAdd (α m.1)) (c_fwd (ofAdd m.1) : ℂ) := by
          dsimp only [Θ_fwd]
          rw [MonoidAlgebra.lift_single, one_smul]
          simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
            TauCeti.Toric.faceAffineCoordinateRingMap_single, eBot₀,
            MonoidAlgebra.domCongr_single]
          rfl
        have hrhs : eBot₀ (ψRing ((TauCeti.Toric.faceAffineCoordinateRingMap hi hbot_σ)
              (MonoidAlgebra.single (ofAdd m) 1))) =
            MonoidAlgebra.single (ofAdd (α m.1)) (c_fwd (ofAdd m.1) : ℂ) := by
          rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
          have h := hfwd m.1
          change eBot₀ (ψRing (MonoidAlgebra.single (ofAdd ((hdual_bot hi).symm m.1)) 1)) =
            MonoidAlgebra.single (ofAdd (α_fwd m.1)) (c_fwd (ofAdd m.1) : ℂ)
          simpa [ψAlg, ψRingAlg, eBot, eBot₀, MonoidAlgebra.domCongr_symm,
            MonoidAlgebra.domCongr_single] using h
        exact hlhs.trans hrhs.symm
      · exact Subsingleton.elim _ _
    exact AlgHom.congr_fun halg x
  have : IsIso Spec_Θ.hom := Spec_Θ.isIso_hom
  have hj_z_oi : IsOpenImmersion j_z := inferInstance
  refine ⟨σ_z, hσ_z, j_z, hj_z_oi, ?_, ?_, ?_⟩
  · refine ⟨Spec_Θ.inv (φ.hom yz), ?_⟩
    simp [j_z, hjz]
  · calc j_z ≫ Z₁.X.hom
        = Spec_Θ.hom ≫ φ.inv ≫ (j ≫ Z₁.X.hom) := by simp only [j_z, Category.assoc]
      _ = Spec_Θ.hom ≫ φ.inv ≫ φ.hom ≫ Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ))) := by rw [← hφover]
      _ = Spec_Θ.hom ≫ Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ))) := by simp
      _ = Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ_z))) := by
          simp only [Spec_Θ, ← Spec.map_comp]
          congr 1; ext a; simp
  · calc TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ_z.toIsToricCone) ≫ j_z
        = (TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ_z.toIsToricCone) ≫
            Spec_Θ.hom) ≫ φ.inv ≫ j := by simp only [j_z, Category.assoc]
      _ = (ψ_T.hom ≫ TauCeti.Toric.faceAffineToricSchemeMap hi hbot_σ) ≫ φ.inv ≫ j := by
          rw [hface_compat]
      _ = ι₀_Y ≫ φ.hom ≫ φ.inv ≫ j := by rw [show ψ_T.hom = ψ_T_hom from rfl, hψ_T_fac, Category.assoc]
      _ = ι₀ := by simp [hι₀_Y_fac]

/-! ### Helper 9: Reconstructing a regular fan from a proper toric morphism to an affine regular toric chart -/

/-- For any scheme `Z₁`, any morphism `j_z : affineToricScheme hi₀ σ_z ⟶ Z₁` extending `ι₀`
over a morphism `π : Z₁ ⟶ affineToricScheme hi₀ σ₀` (with `σ₀` regular, `σ_z` toric, and
`ι₀ ≫ π = faceMap (⊥ ≤ σ₀)`) satisfies `σ_z ≤ σ₀` and
`j_z ≫ π = affineToricSchemeMap ... (σ_z ≤ σ₀)`. -/
private theorem aligned_chart_le_base_cone
    (Z₁ : Scheme.{0})
    {N₀ V₀ : Type} [AddCommGroup N₀] [AddCommGroup V₀] [Module ℝ V₀]
    {i₀ : N₀ →+ V₀} (hi₀ : TauCeti.Toric.IsIntegralLattice i₀)
    {σ₀ σ_z : PointedCone ℝ V₀}
    (hσ₀ : TauCeti.Toric.IsRegularCone i₀ σ₀)
    (hσ_z : TauCeti.Toric.IsToricCone i₀ σ_z)
    (π : Z₁ ⟶ TauCeti.Toric.affineToricScheme hi₀ σ₀)
    (ι₀ : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ Z₁)
    (hι₀_π : ι₀ ≫ π = TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀.toIsToricCone))
    (j_z : TauCeti.Toric.affineToricScheme hi₀ σ_z ⟶ Z₁)
    (hj_bot : TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ_z) ≫ j_z = ι₀) :
    ∃ hle : σ_z ≤ σ₀,
      j_z ≫ π = TauCeti.Toric.affineToricSchemeMap hi₀ hi₀ (AddMonoidHom.id N₀) LinearMap.id
        (fun _ => rfl) (fun _ hx => hle hx) := by
  let r : TauCeti.Toric.affineCoordinateRing hi₀ σ₀ →+* TauCeti.Toric.affineCoordinateRing hi₀ σ_z :=
    (Spec.preimage (j_z ≫ π)).hom
  have hr_spec : Spec.map (CommRingCat.ofHom r) = j_z ≫ π := Spec.map_preimage (j_z ≫ π)
  let incl_z : TauCeti.Toric.affineCoordinateRing hi₀ σ_z →+*
      TauCeti.Toric.affineCoordinateRing hi₀ ⊥ :=
    (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ_z)).toRingHom
  let incl_0 : TauCeti.Toric.affineCoordinateRing hi₀ σ₀ →+*
      TauCeti.Toric.affineCoordinateRing hi₀ ⊥ :=
    (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₀.toIsToricCone)).toRingHom
  have hcomp : incl_z.comp r = incl_0 := by
    have hspec : Spec.map (CommRingCat.ofHom (incl_z.comp r)) = Spec.map (CommRingCat.ofHom incl_0) := by
      rw [show CommRingCat.ofHom (incl_z.comp r) = CommRingCat.ofHom r ≫ CommRingCat.ofHom incl_z from rfl,
        Spec.map_comp, hr_spec]
      rw [← TauCeti.Toric.faceAffineToricSchemeMap_def hi₀ (bot_isFaceOf_toric hσ_z),
        ← TauCeti.Toric.faceAffineToricSchemeMap_def hi₀ (bot_isFaceOf_toric hσ₀.toIsToricCone)]
      rw [← Category.assoc, hj_bot, hι₀_π]
    apply RingHom.ext
    intro x
    exact ConcreteCategory.congr_hom (Spec.map_injective hspec) x
  have hdual_le : TauCeti.Toric.dualSemigroup hi₀ σ₀ ≤ TauCeti.Toric.dualSemigroup hi₀ σ_z := by
    intro m hm₀
    let m₀ : TauCeti.Toric.dualSemigroup hi₀ σ₀ := ⟨m, hm₀⟩
    let m_bot : TauCeti.Toric.dualSemigroup hi₀ ⊥ :=
      ⟨m, (TauCeti.Toric.mem_dualSemigroup hi₀ m).mpr fun x hx => by
        have hx0 : x = 0 := by simpa using hx
        rw [hx0, map_zero]⟩
    have h1 : incl_z (r (MonoidAlgebra.single (ofAdd m₀) (1 : ℂ))) =
        MonoidAlgebra.single (ofAdd m_bot) (1 : ℂ) := by
      have h0 := RingHom.congr_fun hcomp (MonoidAlgebra.single (ofAdd m₀) (1 : ℂ))
      rw [RingHom.comp_apply] at h0
      refine h0.trans ?_
      change (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₀.toIsToricCone))
        (MonoidAlgebra.single (ofAdd m₀) (1 : ℂ)) = _
      rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
    by_contra hnot
    have hcoeff0 : (incl_z (r (MonoidAlgebra.single (ofAdd m₀) 1))).coeff (ofAdd m_bot) = 0 := by
      have hincl_zero : ∀ f : TauCeti.Toric.affineCoordinateRing hi₀ σ_z,
          (incl_z f).coeff (ofAdd m_bot) = 0 := by
        intro f
        induction f using MonoidAlgebra.induction_linear with
        | zero => simp
        | add f₁ f₂ hf₁ hf₂ => simp [map_add, hf₁, hf₂]
        | single g a =>
          obtain ⟨k, rfl⟩ := ofAdd.surjective g
          have hmap : incl_z (MonoidAlgebra.single (ofAdd k) a) =
              MonoidAlgebra.single (ofAdd (⟨k.1, TauCeti.Toric.dualSemigroup_anti hi₀
                (bot_isFaceOf_toric hσ_z).le k.2⟩ :
                TauCeti.Toric.dualSemigroup hi₀ ⊥)) a := by
            change (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ_z))
              (MonoidAlgebra.single (ofAdd k) a) = _
            rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
          rw [hmap, MonoidAlgebra.coeff_single]
          refine Finsupp.single_eq_of_ne ?_
          intro heq
          have hkval : k.1 = m := congrArg (fun x : TauCeti.Toric.dualSemigroup hi₀ ⊥ => x.1)
            (ofAdd.injective heq.symm)
          exact hnot (hkval ▸ k.2)
      exact hincl_zero _
    rw [h1, MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff0
    exact one_ne_zero hcoeff0
  have hle : σ_z ≤ σ₀ := fun v hv =>
    (hσ₀.mem_iff_forall_realCharacter_nonneg hi₀).mpr fun m hm₀ =>
      (TauCeti.Toric.mem_dualSemigroup hi₀ m).mp (hdual_le hm₀) hv
  refine ⟨hle, ?_⟩
  rw [← hr_spec, TauCeti.Toric.affineToricSchemeMap_def hi₀ hi₀ (AddMonoidHom.id N₀) LinearMap.id
    (fun _ => rfl) (fun _ hx => hle hx)]
  congr 1
  apply CommRingCat.hom_ext
  -- Both `r` and `affineCoordinateRingMap ... hle` agree after composing with the injective `incl_z`.
  have hincl_z_inj : Function.Injective incl_z := by
    intro f₁ f₂ h
    apply MonoidAlgebra.ext
    ext g
    obtain ⟨k, rfl⟩ := ofAdd.surjective g
    let k_bot : TauCeti.Toric.dualSemigroup hi₀ ⊥ :=
      ⟨k.1, TauCeti.Toric.dualSemigroup_anti hi₀ (bot_isFaceOf_toric hσ_z).le k.2⟩
    have hcoeff_eq : ∀ f : TauCeti.Toric.affineCoordinateRing hi₀ σ_z,
        (incl_z f).coeff (ofAdd k_bot) = f.coeff (ofAdd k) := by
      intro f
      induction f using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single g' c =>
        obtain ⟨k', rfl⟩ := ofAdd.surjective g'
        have hmap : incl_z (MonoidAlgebra.single (ofAdd k') c) =
            MonoidAlgebra.single (ofAdd (⟨k'.1, TauCeti.Toric.dualSemigroup_anti hi₀
              (bot_isFaceOf_toric hσ_z).le k'.2⟩ :
              TauCeti.Toric.dualSemigroup hi₀ ⊥)) c := by
          change (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ_z))
            (MonoidAlgebra.single (ofAdd k') c) = _
          rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
        rw [hmap, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
        by_cases hkk : k' = k
        · subst hkk; simp [k_bot]
        · have hne1 : ofAdd k ≠ ofAdd k' := fun heq => hkk (ofAdd.injective heq).symm
          have hne2 : ofAdd k_bot ≠ ofAdd (⟨k'.1, TauCeti.Toric.dualSemigroup_anti hi₀
              (bot_isFaceOf_toric hσ_z).le k'.2⟩ :
              TauCeti.Toric.dualSemigroup hi₀ ⊥) := fun heq =>
            hkk (Subtype.ext (congrArg Subtype.val (ofAdd.injective heq)).symm)
          rw [Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne1]
    have hc := congrArg (fun p : TauCeti.Toric.affineCoordinateRing hi₀ ⊥ => p.coeff (ofAdd k_bot)) h
    rwa [hcoeff_eq, hcoeff_eq] at hc
  apply RingHom.ext
  intro x
  apply hincl_z_inj
  have h1 := RingHom.congr_fun hcomp x
  rw [RingHom.comp_apply] at h1
  change incl_z (r x) = _
  rw [h1]
  have h2 : incl_z.comp (TauCeti.Toric.affineCoordinateRingMap hi₀ hi₀ (AddMonoidHom.id N₀)
      LinearMap.id (fun _ => rfl) (fun _ hx => hle hx)).toRingHom = incl_0 := by
    apply RingHom.ext
    intro y
    have hs := congrArg (fun f => f y)
      (congrArg AlgHom.toRingHom
        (show (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ_z)).comp
          (TauCeti.Toric.affineCoordinateRingMap hi₀ hi₀ (AddMonoidHom.id N₀) LinearMap.id
            (fun _ => rfl) (fun _ hx => hle hx)) =
          TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₀.toIsToricCone) by
          apply MonoidAlgebra.algHom_ext
          · intro k; obtain ⟨m, rfl⟩ := ofAdd.surjective k
            have h1 := TauCeti.Toric.affineCoordinateRingMap_single hi₀ hi₀
              (AddMonoidHom.id N₀) LinearMap.id (fun _ => rfl) (fun _ hx => hle hx) m (1 : ℂ)
            rw [AlgHom.comp_apply, h1, TauCeti.Toric.faceAffineCoordinateRingMap_single,
              TauCeti.Toric.faceAffineCoordinateRingMap_single]
            exact congrArg (fun k => MonoidAlgebra.single (ofAdd k) (1 : ℂ))
              (Subtype.ext (TauCeti.Toric.coe_dualSemigroupMap_id hi₀ _ m))
          · exact Subsingleton.elim _ _))
    exact hs
  exact (RingHom.congr_fun h2 x).symm

/-- For two aligned regular charts `j₁, j₂` of a toric variety `Z₁` extending the same dense torus
embedding `ι₀`, their cones meet along a common face `σ₁ ⊓ σ₂`, the face maps into `Z₁` agree, and
`Set.range j₁ ∩ Set.range j₂` is the image of the chart of `σ₁ ⊓ σ₂`. -/
private theorem aligned_chart_inf_isFaceOf_and_range
    (Z₁ : ToricVarietyOver 𝐒)
    {N₀ V₀ : Type} [AddCommGroup N₀] [AddCommGroup V₀] [Module ℝ V₀]
    {i₀ : N₀ →+ V₀} (hi₀ : TauCeti.Toric.IsIntegralLattice i₀)
    (ι₀ : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ Z₁.X.left) [IsOpenImmersion ι₀]
    {σ₁ σ₂ : PointedCone ℝ V₀}
    (hσ₁ : TauCeti.Toric.IsRegularCone i₀ σ₁) (hσ₂ : TauCeti.Toric.IsRegularCone i₀ σ₂)
    (j₁ : TauCeti.Toric.affineToricScheme hi₀ σ₁ ⟶ Z₁.X.left) [IsOpenImmersion j₁]
    (j₂ : TauCeti.Toric.affineToricScheme hi₀ σ₂ ⟶ Z₁.X.left) [IsOpenImmersion j₂]
    (hj₁_over : j₁ ≫ Z₁.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ₁))))
    (hj₂_over : j₂ ≫ Z₁.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ₂))))
    (hj₁_bot : TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₁.toIsToricCone) ≫ j₁ = ι₀)
    (hj₂_bot : TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₂.toIsToricCone) ≫ j₂ = ι₀) :
    ∃ (hface₁ : (σ₁ ⊓ σ₂).IsFaceOf σ₁) (hface₂ : (σ₁ ⊓ σ₂).IsFaceOf σ₂),
      TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₁ ≫ j₁ =
        TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₂ ≫ j₂ ∧
      Set.range j₁ ∩ Set.range j₂ =
        Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₁ ≫ j₁) := by
  classical
  -- Step 1: Prove `(σ₁ ⊓ σ₂).IsFaceOf σ₁` (and by symmetry `IsFaceOf σ₂`) using formal arcs
  -- over `K := FractionRing (affineCoordinateRing hi₀ ⊥)`!
  have hface_left :
      ∀ {τ₁ τ₂ : PointedCone ℝ V₀}
        (hτ₁ : TauCeti.Toric.IsRegularCone i₀ τ₁) (hτ₂ : TauCeti.Toric.IsRegularCone i₀ τ₂)
        (k₁ : TauCeti.Toric.affineToricScheme hi₀ τ₁ ⟶ Z₁.X.left) [IsOpenImmersion k₁]
        (k₂ : TauCeti.Toric.affineToricScheme hi₀ τ₂ ⟶ Z₁.X.left) [IsOpenImmersion k₂]
        (_hk₁_over : k₁ ≫ Z₁.X.hom =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ τ₁))))
        (_hk₂_over : k₂ ≫ Z₁.X.hom =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ τ₂))))
        (_hk₁_bot : TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hτ₁.toIsToricCone) ≫ k₁ = ι₀)
        (_hk₂_bot : TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hτ₂.toIsToricCone) ≫ k₂ = ι₀),
        (τ₁ ⊓ τ₂).IsFaceOf τ₁ := by
    intro τ₁ τ₂ hτ₁ hτ₂ k₁ _ k₂ _ hk₁_over hk₂_over hk₁_bot hk₂_bot
    let A₀ := TauCeti.Toric.affineCoordinateRing hi₀ ⊥
    let K := FractionRing A₀
    let mBot : (N₀ →+ ℤ) → TauCeti.Toric.dualSemigroup hi₀ ⊥ := fun m =>
      ⟨m, (TauCeti.Toric.mem_dualSemigroup hi₀ m).mpr fun x hx => by
        have hx0 : x = 0 := by simpa using hx
        rw [hx0, map_zero]⟩
    -- Helper: for any cone `τ` and lattice vector `v : N₀` with `i₀ v ∈ τ`, define the formal arc
    -- `ψ τ v : affineCoordinateRing hi₀ τ →+* PowerSeries K` and its generic fiber `χ v : A₀ →+* LaurentSeries K`.
    let χAlg : N₀ → (A₀ →ₐ[ℂ] LaurentSeries K) := fun v =>
      MonoidAlgebra.lift ℂ (LaurentSeries K) (Multiplicative (TauCeti.Toric.dualSemigroup hi₀ ⊥))
        { toFun := fun g =>
            HahnSeries.single ((toAdd g).1 v)
              (algebraMap A₀ K (MonoidAlgebra.single g (1 : ℂ)))
          map_one' := by
            simp only [toAdd_one, AddSubmonoid.coe_zero, AddMonoidHom.zero_apply,
              ← MonoidAlgebra.one_def, map_one, HahnSeries.single_zero_one]
          map_mul' := fun g₁ g₂ => by
            simp only [toAdd_mul, AddSubmonoid.coe_add, AddMonoidHom.add_apply,
              HahnSeries.single_mul_single]
            congr 1
            rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul] }
    let χ : N₀ → (A₀ →+* LaurentSeries K) := fun v => (χAlg v).toRingHom
    let ψAlg : ∀ (τ : PointedCone ℝ V₀) (v : N₀), i₀ v ∈ τ →
        (TauCeti.Toric.affineCoordinateRing hi₀ τ →ₐ[ℂ] PowerSeries K) := fun τ v hv =>
      MonoidAlgebra.lift ℂ (PowerSeries K) (Multiplicative (TauCeti.Toric.dualSemigroup hi₀ τ))
        { toFun := fun g =>
            PowerSeries.C (algebraMap A₀ K (MonoidAlgebra.single (ofAdd (mBot (toAdd g).1)) (1 : ℂ))) *
              PowerSeries.X ^ ((toAdd g).1 v).toNat
          map_one' := by
            simp only [toAdd_one, AddSubmonoid.coe_zero, AddMonoidHom.zero_apply, Int.toNat_zero,
              pow_zero, mul_one]
            have h0 : ofAdd (mBot 0) = (1 : Multiplicative (TauCeti.Toric.dualSemigroup hi₀ ⊥)) := rfl
            rw [h0, ← MonoidAlgebra.one_def, map_one, map_one]
          map_mul' := fun g₁ g₂ => by
            have h1 : 0 ≤ (toAdd g₁).1 v := by
              have := (TauCeti.Toric.mem_dualSemigroup hi₀ (toAdd g₁).1).mp (toAdd g₁).2 hv
              rw [hi₀.realCharacter_apply] at this
              exact_mod_cast this
            have h2 : 0 ≤ (toAdd g₂).1 v := by
              have := (TauCeti.Toric.mem_dualSemigroup hi₀ (toAdd g₂).1).mp (toAdd g₂).2 hv
              rw [hi₀.realCharacter_apply] at this
              exact_mod_cast this
            have hof : ofAdd (mBot ((toAdd g₁).1 + (toAdd g₂).1)) =
                ofAdd (mBot (toAdd g₁).1) * ofAdd (mBot (toAdd g₂).1) := rfl
            have hmul_s : MonoidAlgebra.single (ofAdd (mBot ((toAdd g₁).1 + (toAdd g₂).1))) (1 : ℂ) =
                MonoidAlgebra.single (ofAdd (mBot (toAdd g₁).1)) (1 : ℂ) *
                MonoidAlgebra.single (ofAdd (mBot (toAdd g₂).1)) (1 : ℂ) := by
              rw [hof, MonoidAlgebra.single_mul_single, one_mul]
            simp only [toAdd_mul, AddSubmonoid.coe_add, AddMonoidHom.add_apply, hmul_s, map_mul,
              Int.toNat_add h1 h2, pow_add]
            ring }
    let ψ : ∀ (τ : PointedCone ℝ V₀) (v : N₀), i₀ v ∈ τ →
        (TauCeti.Toric.affineCoordinateRing hi₀ τ →+* PowerSeries K) := fun τ v hv => (ψAlg τ v hv).toRingHom
    have hψ_comp : ∀ (τ : PointedCone ℝ V₀) (hτ : TauCeti.Toric.IsToricCone i₀ τ)
        (v : N₀) (hv : i₀ v ∈ τ),
        (algebraMap (PowerSeries K) (LaurentSeries K)).comp (ψ τ v hv) =
          (χ v).comp (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hτ)).toRingHom := by
      intro τ hτ v hv
      have hC_eq : ∀ a : ℂ, algebraMap (PowerSeries K) (LaurentSeries K) (algebraMap ℂ (PowerSeries K) a) =
          algebraMap ℂ (LaurentSeries K) a := fun a =>
        (HahnSeries.algebraMap_apply' (S := ℂ) (R := K) (Γ := ℤ) a).symm
      apply RingHom.ext
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
      | single g a =>
        have hpos : 0 ≤ (toAdd g).1 v := by
          have := (TauCeti.Toric.mem_dualSemigroup hi₀ (toAdd g).1).mp (toAdd g).2 hv
          rw [hi₀.realCharacter_apply] at this
          exact_mod_cast this
        have hsingle_eq : MonoidAlgebra.single g a =
            a • MonoidAlgebra.single g (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsingle_eq, Algebra.smul_def, RingHom.comp_apply, RingHom.comp_apply,
          map_mul, map_mul, map_mul, map_mul]
        congr 1
        · change algebraMap (PowerSeries K) (LaurentSeries K) (ψAlg τ v hv (algebraMap ℂ _ a)) =
            χAlg v ((TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hτ))
              (algebraMap ℂ _ a))
          rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
          exact hC_eq a
        · change algebraMap (PowerSeries K) (LaurentSeries K)
              (ψAlg τ v hv (MonoidAlgebra.single g 1)) =
            χAlg v ((TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hτ))
              (MonoidAlgebra.single g 1))
          dsimp only [ψAlg]
          rw [MonoidAlgebra.lift_single, one_smul]
          simp only [MonoidHom.coe_mk, OneHom.coe_mk]
          rw [map_mul, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C,
            HahnSeries.ofPowerSeries_X_pow]
          have hcast : (((toAdd g).1 v).toNat : ℤ) = (toAdd g).1 v := Int.toNat_of_nonneg hpos
          rw [hcast, show HahnSeries.C (algebraMap A₀ K (MonoidAlgebra.single (ofAdd (mBot (toAdd g).1)) 1)) *
              HahnSeries.single ((toAdd g).1 v) 1 =
              HahnSeries.single ((toAdd g).1 v)
                (algebraMap A₀ K (MonoidAlgebra.single (ofAdd (mBot (toAdd g).1)) 1)) by
            rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]]
          obtain ⟨m, rfl⟩ := ofAdd.surjective g
          rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
          dsimp only [χAlg]
          rw [MonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
          rfl
    have hψ_over : ∀ (τ : PointedCone ℝ V₀) (v : N₀) (hv : i₀ v ∈ τ),
        (ψ τ v hv).comp (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ τ)) =
          algebraMap ℂ (PowerSeries K) := fun τ v hv => by
      apply RingHom.ext; intro a
      exact (ψAlg τ v hv).commutes a
    -- Open preimage `O₁ := k₁⁻¹(Set.range k₂)` in `Spec ℂ[S₁]`.
    let O₁ : (TauCeti.Toric.affineToricScheme hi₀ τ₁).Opens := k₁ ⁻¹ᵁ k₂.opensRange
    let cPt : Spec (CommRingCat.of (PowerSeries K)) :=
      ⟨IsLocalRing.maximalIdeal (PowerSeries K), inferInstance⟩
    -- Compute the prime ideal `(Spec.map (ψ τ₁ v hv)) cPt`.
    have hmem_cPt : ∀ (v : N₀) (hv : i₀ v ∈ τ₁) (f : TauCeti.Toric.affineCoordinateRing hi₀ τ₁),
        f ∈ ((Spec.map (CommRingCat.ofHom (ψ τ₁ v hv))) cPt).asIdeal ↔
          ∀ m : TauCeti.Toric.dualSemigroup hi₀ τ₁, m.1 v = 0 → f.coeff (ofAdd m) = 0 := by
      intro v hv f
      change ψ τ₁ v hv f ∈ IsLocalRing.maximalIdeal (PowerSeries K) ↔ _
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff,
        isUnit_iff_ne_zero, not_not]
      -- Compute `PowerSeries.constantCoeff (ψ τ₁ v hv f)`.
      have hconst : PowerSeries.constantCoeff (ψ τ₁ v hv f) =
          algebraMap A₀ K (f.coeff.sum fun g a =>
            if (toAdd g).1 v = 0 then MonoidAlgebra.single (ofAdd (mBot (toAdd g).1)) a else 0) := by
        induction f using MonoidAlgebra.induction_linear with
        | zero => simp
        | add f₁ f₂ hf₁ hf₂ =>
          rw [map_add, map_add, hf₁, hf₂, ← map_add]
          congr 1
          rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
          · intro _; simp
          · intro g a₁ a₂; split_ifs <;> simp [MonoidAlgebra.single_add]
        | single g a =>
          rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
          have hsingle_eq : MonoidAlgebra.single g a = a • MonoidAlgebra.single g (1 : ℂ) := by
            rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [hsingle_eq, Algebra.smul_def, map_mul, map_mul]
          have h1 : PowerSeries.constantCoeff (ψ τ₁ v hv (algebraMap ℂ _ a)) = algebraMap ℂ K a := by
            change PowerSeries.constantCoeff (ψAlg τ₁ v hv (algebraMap ℂ _ a)) = algebraMap ℂ K a
            rw [(ψAlg τ₁ v hv).commutes a, IsScalarTower.algebraMap_apply ℂ K (PowerSeries K),
              PowerSeries.algebraMap_eq, PowerSeries.constantCoeff_C]
          have h2 : PowerSeries.constantCoeff (ψ τ₁ v hv (MonoidAlgebra.single g 1)) =
              if (toAdd g).1 v = 0 then
                algebraMap A₀ K (MonoidAlgebra.single (ofAdd (mBot (toAdd g).1)) 1)
              else 0 := by
            change PowerSeries.constantCoeff (ψAlg τ₁ v hv (MonoidAlgebra.single g 1)) = _
            dsimp only [ψAlg]
            rw [MonoidAlgebra.lift_single, one_smul]
            simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_mul, PowerSeries.constantCoeff_C]
            by_cases h0 : (toAdd g).1 v = 0
            · simp [h0]
            · have hpos : 0 ≤ (toAdd g).1 v := by
                have := (TauCeti.Toric.mem_dualSemigroup hi₀ (toAdd g).1).mp (toAdd g).2 hv
                rw [hi₀.realCharacter_apply] at this
                exact_mod_cast this
              have hne : ((toAdd g).1 v).toNat ≠ 0 := by omega
              rw [map_pow, PowerSeries.constantCoeff_X, zero_pow hne, mul_zero, ite_eq_right_iff.mpr (fun h => absurd h h0)]
          rw [h1, h2]
          split_ifs with h0
          · rw [IsScalarTower.algebraMap_apply ℂ A₀ K, ← map_mul,
              ← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          · simp
      rw [hconst, map_eq_zero_iff (algebraMap A₀ K) (IsFractionRing.injective A₀ K)]
      constructor
      · intro hsum m hm
        have hcoeff := congrArg (fun p : A₀ => p.coeff (ofAdd (mBot m.1))) hsum
        simp only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.sum] at hcoeff
        rw [MonoidAlgebra.coeff_sum, Finset.sum_apply'] at hcoeff
        have hterm : ∀ g ∈ f.coeff.support,
            (if (toAdd g).1 v = 0 then MonoidAlgebra.single (ofAdd (mBot (toAdd g).1)) (f.coeff g) else 0).coeff
              (ofAdd (mBot m.1)) = if g = ofAdd m then f.coeff g else 0 := by
          intro g _
          by_cases hgm : g = ofAdd m
          · rw [hgm]
            simp only [↓reduceIte, toAdd_ofAdd, hm, MonoidAlgebra.coeff_single,
              Finsupp.single_eq_same]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hgm)]
            split_ifs with h0
            · rw [MonoidAlgebra.coeff_single]
              have hne : ofAdd (mBot m.1) ≠ ofAdd (mBot (toAdd g).1) := fun heq => by
                apply hgm
                have h1 := congrArg (fun a : TauCeti.Toric.dualSemigroup hi₀ ⊥ => a.1) (ofAdd.injective heq.symm)
                exact (ofAdd_toAdd g).symm.trans (congrArg ofAdd (Subtype.ext h1))
              exact Finsupp.single_eq_of_ne hne
            · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoeff
        by_cases hmem : ofAdd m ∈ f.coeff.support
        · simpa [hmem] using hcoeff
        · exact Finsupp.notMem_support_iff.mp hmem
      · intro hall
        rw [Finsupp.sum]
        apply Finset.sum_eq_zero
        intro g _
        split_ifs with h0
        · obtain ⟨m, rfl⟩ := ofAdd.surjective g
          rw [hall m h0, MonoidAlgebra.single_zero]
        · rfl
    -- Key step: for every `v : N₀` with `i₀ v ∈ τ₁ ⊓ τ₂`, every ray `ρ` of `τ₁` with positive
    -- coordinate in `v` lies in `τ₂`!
    obtain ⟨n, b, r, hb⟩ := hτ₁.exists_basis
    let v_ray : TauCeti.Toric.ToricRay τ₁ → N₀ := fun ρ => b (r ρ)
    have hv_ray_prim : ∀ ρ, TauCeti.Toric.IsPrimitiveGenerator i₀ ρ (v_ray ρ) :=
      hb.isPrimitiveGenerator_apply
    have hv_ray_eq : ∀ ρ, v_ray ρ = TauCeti.Toric.primitiveGenerator hi₀ hτ₁.toIsToricCone ρ :=
      fun ρ => (hv_ray_prim ρ).eq_primitiveGenerator hi₀ hτ₁.toIsToricCone
    have hray_in_τ₂ : ∀ (v : N₀), i₀ v ∈ τ₁ ⊓ τ₂ →
        ∀ (ρ : TauCeti.Toric.ToricRay τ₁), 0 < b.repr v (r ρ) → i₀ (v_ray ρ) ∈ τ₂ := by
      intro v hv ρ₀ hρ₀
      have hv₁ : i₀ v ∈ τ₁ := hv.1
      have hv₂ : i₀ v ∈ τ₂ := hv.2
      -- Step A: `Spec.map (ψ τ₁ v hv₁) ≫ k₁ = Spec.map (ψ τ₂ v hv₂) ≫ k₂` by separatedness of `Z₁.X.hom`.
      have heq_arc : Spec.map (CommRingCat.ofHom (ψ τ₁ v hv₁)) ≫ k₁ =
          Spec.map (CommRingCat.ofHom (ψ τ₂ v hv₂)) ≫ k₂ := by
        have hsep := Z₁.separated
        rw [IsSeparated.eq_valuativeCriterion] at hsep
        have : ValuationRing (PowerSeries K) := inferInstance
        let S : ValuativeCommSq Z₁.X.hom :=
          { R := PowerSeries K
            K := LaurentSeries K
            i₁ := Spec.map (CommRingCat.ofHom (χ v)) ≫ ι₀
            i₂ := Spec.map (CommRingCat.ofHom (algebraMap ℂ (PowerSeries K)))
            commSq := ⟨by
              rw [Category.assoc, ← hk₁_bot, Category.assoc, hk₁_over,
                TauCeti.Toric.faceAffineToricSchemeMap_def, ← Spec.map_comp,
                ← Spec.map_comp, ← Spec.map_comp]
              congr 1; apply CommRingCat.hom_ext
              have h1 := hψ_comp τ₁ hτ₁.toIsToricCone v hv₁
              apply RingHom.ext; intro a
              have h2 := RingHom.congr_fun h1 (algebraMap ℂ _ a)
              simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                AlgHom.commutes] at h2
              have h3 := RingHom.congr_fun (hψ_over τ₁ v hv₁) a
              rw [RingHom.comp_apply] at h3
              rw [h3] at h2
              simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
                AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
              exact h2.symm⟩ }
        have huniq : Subsingleton S.commSq.LiftStruct := hsep.1 S
        let l₁ : S.commSq.LiftStruct :=
          { l := Spec.map (CommRingCat.ofHom (ψ τ₁ v hv₁)) ≫ k₁
            fac_left := by
              rw [← Category.assoc, ← Spec.map_comp]
              have h1 := hψ_comp τ₁ hτ₁.toIsToricCone v hv₁
              rw [show CommRingCat.ofHom (ψ τ₁ v hv₁) ≫
                  CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K)) =
                  CommRingCat.ofHom ((algebraMap (PowerSeries K) (LaurentSeries K)).comp (ψ τ₁ v hv₁))
                  from rfl, h1]
              rw [show CommRingCat.ofHom ((χ v).comp _) =
                  CommRingCat.ofHom _ ≫ CommRingCat.ofHom (χ v) from rfl, Spec.map_comp,
                ← TauCeti.Toric.faceAffineToricSchemeMap_def, Category.assoc, hk₁_bot]
            fac_right := by
              rw [Category.assoc, hk₁_over, ← Spec.map_comp]
              congr 1; apply CommRingCat.hom_ext; exact hψ_over τ₁ v hv₁ }
        let l₂ : S.commSq.LiftStruct :=
          { l := Spec.map (CommRingCat.ofHom (ψ τ₂ v hv₂)) ≫ k₂
            fac_left := by
              rw [← Category.assoc, ← Spec.map_comp]
              have h1 := hψ_comp τ₂ hτ₂.toIsToricCone v hv₂
              rw [show CommRingCat.ofHom (ψ τ₂ v hv₂) ≫
                  CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K)) =
                  CommRingCat.ofHom ((algebraMap (PowerSeries K) (LaurentSeries K)).comp (ψ τ₂ v hv₂))
                  from rfl, h1]
              rw [show CommRingCat.ofHom ((χ v).comp _) =
                  CommRingCat.ofHom _ ≫ CommRingCat.ofHom (χ v) from rfl, Spec.map_comp,
                ← TauCeti.Toric.faceAffineToricSchemeMap_def, Category.assoc, hk₂_bot]
            fac_right := by
              rw [Category.assoc, hk₂_over, ← Spec.map_comp]
              congr 1; apply CommRingCat.hom_ext; exact hψ_over τ₂ v hv₂ }
        exact congrArg CommSq.LiftStruct.l (Subsingleton.elim l₁ l₂)
      -- Step B: `P_v ∈ O₁`, and `P_{v_ray ρ₀} ⤳ P_v`, so `P_{v_ray ρ₀} ∈ O₁`.
      have hPv_O₁ : (Spec.map (CommRingCat.ofHom (ψ τ₁ v hv₁))) cPt ∈ O₁ := by
        change (Spec.map (CommRingCat.ofHom (ψ τ₁ v hv₁)) ≫ k₁) cPt ∈ Set.range k₂
        rw [heq_arc]
        exact ⟨(Spec.map (CommRingCat.ofHom (ψ τ₂ v hv₂))) cPt, rfl⟩
      have hv_ray_mem : i₀ (v_ray ρ₀) ∈ τ₁ :=
        ρ₀.val.isFaceOf.le (hv_ray_eq ρ₀ ▸ TauCeti.Toric.primitiveGenerator_mem hi₀ hτ₁.toIsToricCone ρ₀)
      -- Show every `b.repr v k` is `≥ 0` for `k ∈ range r` and `= 0` otherwise.
      have hrepr_nonneg : ∀ k : Fin n, (∃ ρ, r ρ = k) → 0 ≤ b.repr v k := by
        rintro k ⟨ρ, rfl⟩
        have hm_dual : (b.coord (r ρ)).toAddMonoidHom ∈ TauCeti.Toric.dualSemigroup hi₀ τ₁ := by
          rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hτ₁.toIsToricCone hv_ray_prim]
          intro ρ'
          change b.coord (r ρ) (b (r ρ')) ≥ 0
          rw [Module.Basis.coord_apply, Module.Basis.repr_self]
          by_cases h : r ρ' = r ρ
          · rw [h, Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
        have hge := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_dual hv₁
        rw [hi₀.realCharacter_apply] at hge
        have hval : (b.coord (r ρ)).toAddMonoidHom v = b.repr v (r ρ) := rfl
        rw [hval] at hge
        exact_mod_cast hge
      have hrepr_zero : ∀ k : Fin n, (∀ ρ, r ρ ≠ k) → b.repr v k = 0 := by
        intro k hk
        have hm_pos : (b.coord k).toAddMonoidHom ∈ TauCeti.Toric.dualSemigroup hi₀ τ₁ := by
          rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hτ₁.toIsToricCone hv_ray_prim]
          intro ρ'
          change b.coord k (b (r ρ')) ≥ 0
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm (hk ρ'))]
        have hm_neg : (-(b.coord k).toAddMonoidHom) ∈ TauCeti.Toric.dualSemigroup hi₀ τ₁ := by
          rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hτ₁.toIsToricCone hv_ray_prim]
          intro ρ'
          change -(b.coord k (b (r ρ'))) ≥ 0
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm (hk ρ')), neg_zero]
        have hge := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_pos hv₁
        have hle := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_neg hv₁
        rw [hi₀.realCharacter_apply] at hge hle
        have h1 : (0 : ℤ) ≤ b.repr v k := by exact_mod_cast hge
        have h2 : (0 : ℤ) ≤ -(b.repr v k) := by exact_mod_cast hle
        omega
      have hP_le :
          ((Spec.map (CommRingCat.ofHom (ψ τ₁ (v_ray ρ₀) hv_ray_mem))) cPt).asIdeal ≤
          ((Spec.map (CommRingCat.ofHom (ψ τ₁ v hv₁))) cPt).asIdeal := by
        intro f hf
        rw [hmem_cPt (v_ray ρ₀) hv_ray_mem] at hf
        rw [hmem_cPt v hv₁]
        intro m hm
        apply hf m
        -- `m.1 v = ∑ k, b.repr v k * m.1 (b k) = 0`, all terms `≥ 0`, and `b.repr v (r ρ₀) > 0`.
        have hsum0 : ∑ k : Fin n, b.repr v k * m.1 (b k) = 0 := by
          have hv_eq := (b.sum_repr v).symm
          calc ∑ k : Fin n, b.repr v k * m.1 (b k)
              = m.1 (∑ k : Fin n, b.repr v k • b k) := by
                rw [map_sum]; apply Finset.sum_congr rfl; intro k _; rw [map_zsmul, smul_eq_mul]
            _ = m.1 v := by rw [← hv_eq]
            _ = 0 := hm
        have hterms : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ b.repr v k * m.1 (b k) := by
          intro k _
          by_cases hk : ∃ ρ, r ρ = k
          · obtain ⟨ρ, rfl⟩ := hk
            have h1 := hrepr_nonneg (r ρ) ⟨ρ, rfl⟩
            have h2 : 0 ≤ m.1 (b (r ρ)) :=
              (TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hτ₁.toIsToricCone hv_ray_prim m.1).mp m.2 ρ
            exact mul_nonneg h1 h2
          · push Not at hk
            rw [hrepr_zero k hk, zero_mul]
        have hprod0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hsum0 (r ρ₀) (Finset.mem_univ _)
        rcases mul_eq_zero.mp hprod0 with h | h
        · omega
        · exact h
      have hP_spec : (Spec.map (CommRingCat.ofHom (ψ τ₁ (v_ray ρ₀) hv_ray_mem))) cPt ⤳
          (Spec.map (CommRingCat.ofHom (ψ τ₁ v hv₁))) cPt :=
        (PrimeSpectrum.le_iff_specializes _ _).mp hP_le
      have hPρ_O₁ : (Spec.map (CommRingCat.ofHom (ψ τ₁ (v_ray ρ₀) hv_ray_mem))) cPt ∈ O₁ :=
        hP_spec.mem_open O₁.isOpen hPv_O₁
      -- Step C: Since `PowerSeries K` is local with closed point `cPt`, the whole arc lands in `O₁`,
      -- hence lifts through `k₂` to `Spec ℂ[S₂]`.
      have harc_in_k₂ :
          Set.range (Spec.map (CommRingCat.ofHom (ψ τ₁ (v_ray ρ₀) hv_ray_mem)) ≫ k₁) ⊆
          Set.range k₂ := by
        rintro _ ⟨x, rfl⟩
        have hx_le : x.asIdeal ≤ cPt.asIdeal := IsLocalRing.le_maximalIdeal x.isPrime.ne_top
        have hx_spec : x ⤳ cPt := (PrimeSpectrum.le_iff_specializes _ _).mp hx_le
        have hmap_spec := hx_spec.map (Spec.map (CommRingCat.ofHom (ψ τ₁ (v_ray ρ₀) hv_ray_mem))).continuous
        exact hmap_spec.mem_open O₁.isOpen hPρ_O₁
      let g : Spec (CommRingCat.of (PowerSeries K)) ⟶ TauCeti.Toric.affineToricScheme hi₀ τ₂ :=
        IsOpenImmersion.lift k₂ (Spec.map (CommRingCat.ofHom (ψ τ₁ (v_ray ρ₀) hv_ray_mem)) ≫ k₁) harc_in_k₂
      have hg_fac : g ≫ k₂ = Spec.map (CommRingCat.ofHom (ψ τ₁ (v_ray ρ₀) hv_ray_mem)) ≫ k₁ :=
        IsOpenImmersion.lift_fac _ _ _
      let r₂ : TauCeti.Toric.affineCoordinateRing hi₀ τ₂ →+* PowerSeries K := (Spec.preimage g).hom
      have hr₂_spec : Spec.map (CommRingCat.ofHom r₂) = g := Spec.map_preimage g
      have hr₂_comp : (algebraMap (PowerSeries K) (LaurentSeries K)).comp r₂ =
          (χ (v_ray ρ₀)).comp
            (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hτ₂.toIsToricCone)).toRingHom := by
        have hspec : Spec.map (CommRingCat.ofHom ((algebraMap (PowerSeries K) (LaurentSeries K)).comp r₂)) =
            Spec.map (CommRingCat.ofHom ((χ (v_ray ρ₀)).comp
              (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hτ₂.toIsToricCone)).toRingHom)) := by
          refine (cancel_mono k₂).mp ?_
          rw [show CommRingCat.ofHom ((algebraMap (PowerSeries K) (LaurentSeries K)).comp r₂) =
              CommRingCat.ofHom r₂ ≫ CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K)) from rfl,
            Spec.map_comp, hr₂_spec, Category.assoc, hg_fac, ← Category.assoc, ← Spec.map_comp]
          have h1 := hψ_comp τ₁ hτ₁.toIsToricCone (v_ray ρ₀) hv_ray_mem
          rw [show CommRingCat.ofHom (ψ τ₁ (v_ray ρ₀) hv_ray_mem) ≫
              CommRingCat.ofHom (algebraMap (PowerSeries K) (LaurentSeries K)) =
              CommRingCat.ofHom ((algebraMap (PowerSeries K) (LaurentSeries K)).comp
                (ψ τ₁ (v_ray ρ₀) hv_ray_mem)) from rfl, h1]
          rw [show CommRingCat.ofHom ((χ (v_ray ρ₀)).comp _) =
              CommRingCat.ofHom _ ≫ CommRingCat.ofHom (χ (v_ray ρ₀)) from rfl, Spec.map_comp,
            ← TauCeti.Toric.faceAffineToricSchemeMap_def, Category.assoc, hk₁_bot]
          rw [show CommRingCat.ofHom ((χ (v_ray ρ₀)).comp _) =
              CommRingCat.ofHom _ ≫ CommRingCat.ofHom (χ (v_ray ρ₀)) from rfl, Spec.map_comp,
            ← TauCeti.Toric.faceAffineToricSchemeMap_def, Category.assoc, hk₂_bot]
        apply RingHom.ext; intro x
        exact ConcreteCategory.congr_hom (Spec.map_injective hspec) x
      -- Step D: Evaluating `hr₂_comp` at every `m ∈ dualSemigroup hi₀ τ₂` forces `0 ≤ m.1 (v_ray ρ₀)`.
      refine (hτ₂.mem_iff_forall_realCharacter_nonneg hi₀).mpr fun m hm₂ => ?_
      rw [hi₀.realCharacter_apply]
      suffices hge : (0 : ℤ) ≤ m (v_ray ρ₀) by exact_mod_cast hge
      by_contra hlt
      push Not at hlt
      let m₂ : TauCeti.Toric.dualSemigroup hi₀ τ₂ := ⟨m, hm₂⟩
      have h1 := RingHom.congr_fun hr₂_comp (MonoidAlgebra.single (ofAdd m₂) (1 : ℂ))
      have h1' : HahnSeries.ofPowerSeries ℤ K (r₂ (MonoidAlgebra.single (ofAdd m₂) 1)) =
          HahnSeries.single (m (v_ray ρ₀))
            (algebraMap A₀ K (MonoidAlgebra.single (ofAdd (mBot m)) 1)) := by
        rw [RingHom.comp_apply, RingHom.comp_apply, LaurentSeries.coe_algebraMap] at h1
        refine h1.trans ?_
        change χAlg (v_ray ρ₀) ((TauCeti.Toric.faceAffineCoordinateRingMap hi₀
          (bot_isFaceOf_toric hτ₂.toIsToricCone)) (MonoidAlgebra.single (ofAdd m₂) 1)) = _
        rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
        dsimp only [χAlg]
        rw [MonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
        rfl
      have hcoeff := congrArg (fun s : LaurentSeries K => s.coeff (m (v_ray ρ₀))) h1'
      rw [HahnSeries.coeff_single_same] at hcoeff
      have hzero : (HahnSeries.ofPowerSeries ℤ K (r₂ (MonoidAlgebra.single (ofAdd m₂) 1))).coeff
          (m (v_ray ρ₀)) = 0 := by
        rw [HahnSeries.ofPowerSeries_apply]
        apply HahnSeries.embDomain_of_notMem_range
        rintro ⟨k, hk⟩
        have : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
        change (k : ℤ) = m (v_ray ρ₀) at hk
        omega
      rw [hzero] at hcoeff
      have hne : algebraMap A₀ K (MonoidAlgebra.single (ofAdd (mBot m)) (1 : ℂ)) ≠ 0 := by
        intro hz
        have hz' := IsFractionRing.injective A₀ K (hz.trans (map_zero _).symm)
        have hc := congrArg (fun p : A₀ => p.coeff (ofAdd (mBot m))) hz'
        simp at hc
      exact hne hcoeff.symm
    -- Step E: Conclude `τ₁ ⊓ τ₂ = PointedCone.hull ℝ ((fun ρ => i₀ (v_ray ρ)) '' A)`, which is a face of `τ₁`!
    let A : Set (TauCeti.Toric.ToricRay τ₁) := {ρ | i₀ (v_ray ρ) ∈ τ₂}
    have hinf_eq : τ₁ ⊓ τ₂ = PointedCone.hull ℝ ((fun ρ => i₀ (v_ray ρ)) '' A) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · -- `τ₁ ⊓ τ₂` is lattice-rational, so it suffices to check lattice points `i₀ v ∈ τ₁ ⊓ τ₂`!
        have hrat : TauCeti.Toric.IsLatticeRational i₀ (τ₁ ⊓ τ₂) :=
          TauCeti.Toric.IsLatticeRational.inf
            (hi₀.isBaseChange.equiv.injective) hτ₁.rational hτ₂.rational
        obtain ⟨S, hS⟩ := (TauCeti.Toric.isLatticeRational_iff.mp hrat)
        rw [hS]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨v, hvS, rfl⟩
        have hv : i₀ v ∈ τ₁ ⊓ τ₂ := hS.symm ▸ PointedCone.subset_hull ⟨v, hvS, rfl⟩
        have hrepr_nonneg : ∀ k : Fin n, (∃ ρ, r ρ = k) → 0 ≤ b.repr v k := by
          rintro k ⟨ρ, rfl⟩
          have hm_dual : (b.coord (r ρ)).toAddMonoidHom ∈ TauCeti.Toric.dualSemigroup hi₀ τ₁ := by
            rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hτ₁.toIsToricCone hv_ray_prim]
            intro ρ'
            change b.coord (r ρ) (b (r ρ')) ≥ 0
            rw [Module.Basis.coord_apply, Module.Basis.repr_self]
            by_cases h : r ρ' = r ρ
            · rw [h, Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
          have hge := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_dual hv.1
          rw [hi₀.realCharacter_apply] at hge
          exact_mod_cast hge
        have hrepr_zero : ∀ k : Fin n, (∀ ρ, r ρ ≠ k) → b.repr v k = 0 := by
          intro k hk
          have hm_pos : (b.coord k).toAddMonoidHom ∈ TauCeti.Toric.dualSemigroup hi₀ τ₁ := by
            rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hτ₁.toIsToricCone hv_ray_prim]
            intro ρ'
            change b.coord k (b (r ρ')) ≥ 0
            rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm (hk ρ'))]
          have hm_neg : (-(b.coord k).toAddMonoidHom) ∈ TauCeti.Toric.dualSemigroup hi₀ τ₁ := by
            rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hτ₁.toIsToricCone hv_ray_prim]
            intro ρ'
            change -(b.coord k (b (r ρ'))) ≥ 0
            rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm (hk ρ')), neg_zero]
          have hge := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_pos hv.1
          have hle := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_neg hv.1
          rw [hi₀.realCharacter_apply] at hge hle
          have h1 : (0 : ℤ) ≤ b.repr v k := by exact_mod_cast hge
          have h2 : (0 : ℤ) ≤ -(b.repr v k) := by exact_mod_cast hle
          omega
        have hv_sum : i₀ v = ∑ k : Fin n, (b.repr v k : ℝ) • i₀ (b k) := by
          conv_lhs => rw [← b.sum_repr v]
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        rw [SetLike.mem_coe, hv_sum]
        refine sum_mem fun k _ => ?_
        by_cases hk : ∃ ρ, r ρ = k
        · obtain ⟨ρ, rfl⟩ := hk
          by_cases hpos : 0 < b.repr v (r ρ)
          · have hmemA : ρ ∈ A := hray_in_τ₂ v hv ρ hpos
            have hcoef : (0 : ℝ) ≤ (b.repr v (r ρ) : ℝ) := by exact_mod_cast hpos.le
            exact PointedCone.smul_mem _ hcoef (PointedCone.subset_hull ⟨ρ, hmemA, rfl⟩)
          · have hzero : b.repr v (r ρ) = 0 := le_antisymm (not_lt.mp hpos) (hrepr_nonneg (r ρ) ⟨ρ, rfl⟩)
            rw [hzero, Int.cast_zero, zero_smul]
            exact zero_mem _
        · push Not at hk
          rw [hrepr_zero k hk, Int.cast_zero, zero_smul]
          exact zero_mem _
      · rintro _ ⟨ρ, hρA, rfl⟩
        refine ⟨ρ.val.isFaceOf.le ?_, hρA⟩
        dsimp only
        rw [hv_ray_eq ρ]
        exact TauCeti.Toric.primitiveGenerator_mem hi₀ hτ₁.toIsToricCone ρ
    rw [hinf_eq]
    have hli : LinearIndependent ℝ (fun ρ : TauCeti.Toric.ToricRay τ₁ => i₀ (v_ray ρ)) := by
      have heq : (fun ρ : TauCeti.Toric.ToricRay τ₁ => i₀ (v_ray ρ)) =
          (fun ρ : TauCeti.Toric.ToricRay τ₁ => i₀ (TauCeti.Toric.primitiveGenerator hi₀ hτ₁.toIsToricCone ρ)) :=
        funext fun ρ => congrArg i₀ (hv_ray_eq ρ)
      rw [heq]
      exact hτ₁.linearIndependent_primitiveGenerator hi₀
    have hhull : τ₁ = PointedCone.hull ℝ (Set.range fun ρ : TauCeti.Toric.ToricRay τ₁ => i₀ (v_ray ρ)) := by
      have h1 := (hτ₁.toIsToricCone.hull_primitiveGenerator hi₀).symm
      convert h1 using 2
      ext x
      simp [hv_ray_eq]
    exact PointedCone.isFaceOf_hull_image hli hhull A
  have hface₁ : (σ₁ ⊓ σ₂).IsFaceOf σ₁ :=
    hface_left hσ₁ hσ₂ j₁ j₂ hj₁_over hj₂_over hj₁_bot hj₂_bot
  have hface₂ : (σ₁ ⊓ σ₂).IsFaceOf σ₂ := by
    rw [inf_comm]
    exact hface_left hσ₂ hσ₁ j₂ j₁ hj₂_over hj₁_over hj₂_bot hj₁_bot
  -- Step 2: `faceMap₁ ≫ j₁ = faceMap₂ ≫ j₂` since both extend `ι₀` on the dense torus and `Z₁` is separated.
  have hσ₁₂ : TauCeti.Toric.IsRegularCone i₀ (σ₁ ⊓ σ₂) := hσ₁.of_isFaceOf hface₁
  have hface_eq :
      TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₁ ≫ j₁ =
        TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₂ ≫ j₂ := by
    let f_bot : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ TauCeti.Toric.affineToricScheme hi₀ (σ₁ ⊓ σ₂) :=
      TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₁₂.toIsToricCone)
    have : IsOpenImmersion f_bot :=
      hσ₁₂.toIsToricCone.rational.isOpenImmersion_faceAffineToricSchemeMap hi₀ _
    have hcomp_eq : f_bot ≫ TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₁ ≫ j₁ =
        f_bot ≫ TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₂ ≫ j₂ := by
      rw [← Category.assoc, TauCeti.Toric.faceAffineToricSchemeMap_comp, hj₁_bot,
        ← Category.assoc, TauCeti.Toric.faceAffineToricSchemeMap_comp, hj₂_bot]
    have : IsIntegral (TauCeti.Toric.affineToricScheme hi₀ (σ₁ ⊓ σ₂)) :=
      (affine_isIntegral_iff _).mpr inferInstance
    have hdense : Dense (Set.range f_bot) := by
      have : Nonempty (TauCeti.Toric.affineToricScheme hi₀ ⊥) :=
        PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
      exact f_bot.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty f_bot)
    have : IsSeparated Z₁.X.hom := Z₁.separated
    have hover_eq : (TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₁ ≫ j₁) ≫ Z₁.X.hom =
        (TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₂ ≫ j₂) ≫ Z₁.X.hom := by
      rw [Category.assoc, hj₁_over, Category.assoc, hj₂_over,
        TauCeti.Toric.faceAffineToricSchemeMap_def, TauCeti.Toric.faceAffineToricSchemeMap_def,
        ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      exact (AlgHom.commutes _ a).trans (AlgHom.commutes _ a).symm
    exact ext_of_dense_iUnion_range_of_isSeparated Z₁.X.hom hover_eq
      (fun _ : Unit => f_bot) (by simpa [Set.iUnion_const] using hdense) (fun _ => hcomp_eq)
  -- Step 3: `Set.range j₁ ∩ Set.range j₂ = Set.range (faceMap₁ ≫ j₁)`.
  refine ⟨hface₁, hface₂, hface_eq, ?_⟩
  apply Set.Subset.antisymm
  · -- Consider `P := pullback j₁ j₂`, which is a closed subscheme of `Spec ℂ[S₁] ×_𝐒 Spec ℂ[S₂]`
    -- (base change of the diagonal of separated `Z₁.X.hom`), hence `IsAffine`!
    let P := pullback j₁ j₂
    let p₁ : P ⟶ TauCeti.Toric.affineToricScheme hi₀ σ₁ := pullback.fst j₁ j₂
    let p₂ : P ⟶ TauCeti.Toric.affineToricScheme hi₀ σ₂ := pullback.snd j₁ j₂
    have : IsOpenImmersion p₁ := MorphismProperty.pullback_fst j₁ j₂ inferInstance
    have : IsOpenImmersion p₂ := MorphismProperty.pullback_snd j₁ j₂ inferInstance
    let Q := pullback (j₁ ≫ Z₁.X.hom) (j₂ ≫ Z₁.X.hom)
    let δ : P ⟶ Q := pullback.lift p₁ p₂ (by rw [← Category.assoc, pullback.condition, Category.assoc])
    have : IsSeparated Z₁.X.hom := Z₁.separated
    have : IsClosedImmersion (pullback.diagonal Z₁.X.hom) := inferInstance
    have hpb_δ_comm : δ ≫ pullback.map (j₁ ≫ Z₁.X.hom) (j₂ ≫ Z₁.X.hom)
        Z₁.X.hom Z₁.X.hom j₁ j₂ (𝟙 𝐒) (by simp) (by simp) =
        (p₁ ≫ j₁) ≫ pullback.diagonal Z₁.X.hom := by
      apply pullback.hom_ext <;> simp [δ, p₁, p₂, pullback.condition]
    have hpb_δ : IsPullback δ (p₁ ≫ j₁) (pullback.map (j₁ ≫ Z₁.X.hom) (j₂ ≫ Z₁.X.hom)
        Z₁.X.hom Z₁.X.hom j₁ j₂ (𝟙 𝐒) (by simp) (by simp)) (pullback.diagonal Z₁.X.hom) := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
        (PullbackCone.mk δ (p₁ ≫ j₁) hpb_δ_comm) fun s => ?_)
      have h1 : s.fst ≫ pullback.fst _ _ ≫ j₁ = s.snd := by
        have := congrArg (fun m => m ≫ pullback.fst Z₁.X.hom Z₁.X.hom) s.condition
        simpa using this
      have h2 : s.fst ≫ pullback.snd _ _ ≫ j₂ = s.snd := by
        have := congrArg (fun m => m ≫ pullback.snd Z₁.X.hom Z₁.X.hom) s.condition
        simpa using this
      refine ⟨pullback.lift (s.fst ≫ pullback.fst _ _) (s.fst ≫ pullback.snd _ _)
          ((Category.assoc _ _ _).trans (h1.trans (h2.symm.trans (Category.assoc _ _ _).symm))),
        ?_, ?_, ?_⟩
      · apply pullback.hom_ext <;> simp [δ, p₁, p₂]
      · simpa [p₁] using h1
      · intro m hm₁ _
        refine @pullback.hom_ext _ _ _ _ _ j₁ j₂ _ _ m _ ?_ ?_
        · have := congrArg (fun k => k ≫ pullback.fst _ _) hm₁
          simpa [δ, p₁] using this
        · have := congrArg (fun k => k ≫ pullback.snd _ _) hm₁
          simpa [δ, p₂] using this
    have : IsClosedImmersion δ := MorphismProperty.of_isPullback hpb_δ.flip inferInstance
    have : IsAffine Q := inferInstance
    have : IsAffine P := (IsClosedImmersion.isAffine_surjective_of_isAffine δ).1
    -- Dense torus `u : Spec ℂ[M₀] ⟶ P`.
    let u : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ P :=
      pullback.lift
        (TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₁.toIsToricCone))
        (TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₂.toIsToricCone))
        (by rw [hj₁_bot, hj₂_bot])
    have hu_p₁ : u ≫ p₁ = TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₁.toIsToricCone) :=
      pullback.lift_fst _ _ _
    have hu_p₂ : u ≫ p₂ = TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₂.toIsToricCone) :=
      pullback.lift_snd _ _ _
    have : IsOpenImmersion u := by
      have : IsOpenImmersion (u ≫ p₁) := by
        rw [hu_p₁]; exact hσ₁.toIsToricCone.rational.isOpenImmersion_faceAffineToricSchemeMap hi₀ _
      exact IsOpenImmersion.of_comp u p₁
    -- Since `P` is a nonempty open subscheme of the integral scheme `Spec ℂ[S₁]`, `P` is integral,
    -- so `u.appTop : Γ(P, ⊤) ⟶ Γ(Spec ℂ[M₀], ⊤)` is injective!
    have : Nonempty (TauCeti.Toric.affineToricScheme hi₀ ⊥) :=
      PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
    have : Nonempty P := Nonempty.map u inferInstance
    have : IsIntegral (TauCeti.Toric.affineToricScheme hi₀ σ₁) :=
      (affine_isIntegral_iff _).mpr inferInstance
    have : IsIntegral P := isIntegral_of_isOpenImmersion p₁
    let A₀ := TauCeti.Toric.affineCoordinateRing hi₀ ⊥
    let uRing : Γ(P, ⊤) →+* A₀ := (u.appTop ≫ (Scheme.ΓSpecIso (.of A₀)).hom).hom
    have huRing_inj : Function.Injective uRing := by
      have hne_im : Nonempty ((u ''ᵁ (u ⁻¹ᵁ ⊤) : P.Opens)) :=
        ⟨⟨u (Classical.arbitrary _), Classical.arbitrary _, trivial, rfl⟩⟩
      have hle_im : u ''ᵁ (u ⁻¹ᵁ ⊤) ≤ (⊤ : P.Opens) := le_top
      have hres_inj := map_injective_of_isIntegral (X := P) (homOfLE hle_im)
      have happ_inj : Function.Injective (u.app ⊤) := by
        intro x y hxy
        apply hres_inj
        have h1 := ConcreteCategory.congr_hom (Scheme.Hom.app_appIso_inv u ⊤) x
        have h2 := ConcreteCategory.congr_hom (Scheme.Hom.app_appIso_inv u ⊤) y
        exact h1.symm.trans ((congrArg (u.appIso (u ⁻¹ᵁ ⊤)).inv hxy).trans h2)
      have htop_inj : Function.Injective u.appTop := by
        intro x y hxy
        apply happ_inj
        have heq : u.appTop = u.app ⊤ ≫
            (TauCeti.Toric.affineToricScheme hi₀ ⊥).presheaf.map (eqToHom (by simp)).op := rfl
        rw [heq] at hxy
        exact (ConcreteCategory.bijective_of_isIso
          ((TauCeti.Toric.affineToricScheme hi₀ ⊥).presheaf.map (eqToHom (by simp)).op)).1 hxy
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A₀)).hom).1.comp htop_inj
    -- Build `θ : ℂ[S₁ ⊓ S₂] →+* Γ(P, ⊤)` using `dualSemigroup_inf_eq_sup`!
    let p₁Ring : TauCeti.Toric.affineCoordinateRing hi₀ σ₁ →+* Γ(P, ⊤) :=
      ((Scheme.ΓSpecIso (.of (TauCeti.Toric.affineCoordinateRing hi₀ σ₁))).inv ≫ p₁.appTop).hom
    let p₂Ring : TauCeti.Toric.affineCoordinateRing hi₀ σ₂ →+* Γ(P, ⊤) :=
      ((Scheme.ΓSpecIso (.of (TauCeti.Toric.affineCoordinateRing hi₀ σ₂))).inv ≫ p₂.appTop).hom
    have hΓSpec_nat : ∀ {R S : CommRingCat} (φ : R ⟶ S),
        (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom = φ := by
      intro R S φ
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← Scheme.isoSpec_Spec_hom,
        Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hp₁_u : uRing.comp p₁Ring =
        (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₁.toIsToricCone)).toRingHom := by
      have h1 : (Scheme.ΓSpecIso (.of (TauCeti.Toric.affineCoordinateRing hi₀ σ₁))).inv ≫
          (u ≫ p₁).appTop ≫ (Scheme.ΓSpecIso (.of A₀)).hom =
          CommRingCat.ofHom (TauCeti.Toric.faceAffineCoordinateRingMap hi₀
            (bot_isFaceOf_toric hσ₁.toIsToricCone)).toRingHom := by
        rw [hu_p₁, TauCeti.Toric.faceAffineToricSchemeMap_def]
        exact hΓSpec_nat _
      apply RingHom.ext; intro x
      have h2 := ConcreteCategory.congr_hom h1 x
      rw [Scheme.Hom.comp_appTop] at h2
      exact h2
    have hp₂_u : uRing.comp p₂Ring =
        (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₂.toIsToricCone)).toRingHom := by
      have h1 : (Scheme.ΓSpecIso (.of (TauCeti.Toric.affineCoordinateRing hi₀ σ₂))).inv ≫
          (u ≫ p₂).appTop ≫ (Scheme.ΓSpecIso (.of A₀)).hom =
          CommRingCat.ofHom (TauCeti.Toric.faceAffineCoordinateRingMap hi₀
            (bot_isFaceOf_toric hσ₂.toIsToricCone)).toRingHom := by
        rw [hu_p₂, TauCeti.Toric.faceAffineToricSchemeMap_def]
        exact hΓSpec_nat _
      apply RingHom.ext; intro x
      have h2 := ConcreteCategory.congr_hom h1 x
      rw [Scheme.Hom.comp_appTop] at h2
      exact h2
    have hsup := TauCeti.Toric.dualSemigroup_inf_eq_sup hi₀ hσ₁.rational hσ₂.rational hface₁ hface₂
    have hdecomp : ∀ m : TauCeti.Toric.dualSemigroup hi₀ (σ₁ ⊓ σ₂),
        ∃ (m₁ : TauCeti.Toric.dualSemigroup hi₀ σ₁) (m₂ : TauCeti.Toric.dualSemigroup hi₀ σ₂),
          m₁.1 + m₂.1 = m.1 := fun m => by
      have hm : m.1 ∈ TauCeti.Toric.dualSemigroup hi₀ σ₁ ⊔ TauCeti.Toric.dualSemigroup hi₀ σ₂ :=
        hsup ▸ m.2
      obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := AddSubmonoid.mem_sup.mp hm
      exact ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hx⟩
    let val : TauCeti.Toric.dualSemigroup hi₀ (σ₁ ⊓ σ₂) → Γ(P, ⊤) := fun m =>
      let m₁ := (hdecomp m).choose
      let m₂ := (hdecomp m).choose_spec.choose
      p₁Ring (MonoidAlgebra.single (ofAdd m₁) (1 : ℂ)) *
        p₂Ring (MonoidAlgebra.single (ofAdd m₂) (1 : ℂ))
    have hu_val : ∀ m : TauCeti.Toric.dualSemigroup hi₀ (σ₁ ⊓ σ₂),
        uRing (val m) = MonoidAlgebra.single (ofAdd (⟨m.1, TauCeti.Toric.dualSemigroup_anti hi₀
          (bot_isFaceOf_toric hσ₁₂.toIsToricCone).le m.2⟩ :
          TauCeti.Toric.dualSemigroup hi₀ ⊥)) (1 : ℂ) := fun m => by
      dsimp only [val]
      rw [map_mul, show uRing (p₁Ring _) = (uRing.comp p₁Ring) _ from rfl,
        show uRing (p₂Ring _) = (uRing.comp p₂Ring) _ from rfl, hp₁_u, hp₂_u]
      change (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₁.toIsToricCone)) _ *
        (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₂.toIsToricCone)) _ = _
      rw [TauCeti.Toric.faceAffineCoordinateRingMap_single,
        TauCeti.Toric.faceAffineCoordinateRingMap_single,
        MonoidAlgebra.single_mul_single, one_mul]
      refine congrArg (fun k => MonoidAlgebra.single k (1 : ℂ))
        (congrArg ofAdd (Subtype.ext (hdecomp m).choose_spec.choose_spec))
    let : Algebra ℂ Γ(P, ⊤) := (p₁Ring.comp (algebraMap ℂ _)).toAlgebra
    have hθ_alg : ∀ a : ℂ, uRing (algebraMap ℂ Γ(P, ⊤) a) = algebraMap ℂ A₀ a := fun a => by
      change uRing (p₁Ring (algebraMap ℂ _ a)) = _
      rw [show uRing (p₁Ring (algebraMap ℂ _ a)) = (uRing.comp p₁Ring) (algebraMap ℂ _ a) from rfl,
        hp₁_u]
      exact AlgHom.commutes _ a
    let θ : TauCeti.Toric.affineCoordinateRing hi₀ (σ₁ ⊓ σ₂) →ₐ[ℂ] Γ(P, ⊤) :=
      MonoidAlgebra.lift ℂ Γ(P, ⊤) (Multiplicative (TauCeti.Toric.dualSemigroup hi₀ (σ₁ ⊓ σ₂)))
        { toFun := fun g => val (toAdd g)
          map_one' := huRing_inj (by
            change uRing (val (toAdd 1)) = uRing 1
            rw [toAdd_one, hu_val, map_one]; exact MonoidAlgebra.one_def.symm)
          map_mul' := fun g₁ g₂ => huRing_inj (by
            change uRing (val (toAdd (g₁ * g₂))) = uRing (val (toAdd g₁) * val (toAdd g₂))
            rw [toAdd_mul, hu_val, map_mul, hu_val, hu_val, MonoidAlgebra.single_mul_single, one_mul]
            rfl) }
    have hθ_comp : θ.toRingHom.comp
        (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ hface₁).toRingHom = p₁Ring := by
      apply RingHom.ext
      intro x
      apply huRing_inj
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
      | single g a =>
        have hsingle_eq : MonoidAlgebra.single g a = a • MonoidAlgebra.single g (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [hsingle_eq, Algebra.smul_def]
        simp only [RingHom.comp_apply, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [AlgHom.commutes, AlgHom.commutes, hθ_alg]
        congr 1
        · rw [show uRing (p₁Ring (algebraMap ℂ _ a)) = (uRing.comp p₁Ring) (algebraMap ℂ _ a) from rfl,
            hp₁_u]
          exact (AlgHom.commutes _ a).symm
        · obtain ⟨m, rfl⟩ := ofAdd.surjective g
          rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
          have hθs : θ (MonoidAlgebra.single (ofAdd (⟨m.1, TauCeti.Toric.dualSemigroup_anti hi₀ hface₁.le m.2⟩ :
              TauCeti.Toric.dualSemigroup hi₀ (σ₁ ⊓ σ₂))) 1) =
              val ⟨m.1, TauCeti.Toric.dualSemigroup_anti hi₀ hface₁.le m.2⟩ := by
            dsimp only [θ]
            rw [MonoidAlgebra.lift_single, one_smul]
            rfl
          rw [hθs, hu_val]
          change _ = (uRing.comp p₁Ring) (MonoidAlgebra.single (ofAdd m) 1)
          rw [hp₁_u]
          change _ = (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₁.toIsToricCone))
            (MonoidAlgebra.single (ofAdd m) 1)
          rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
    -- Form `q : P ⟶ Spec ℂ[S₁ ⊓ S₂]` with `q ≫ faceMap₁ = p₁`!
    let q : P ⟶ TauCeti.Toric.affineToricScheme hi₀ (σ₁ ⊓ σ₂) :=
      P.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom θ.toRingHom)
    have hq_p₁ : q ≫ TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₁ = p₁ := by
      dsimp only [q]
      rw [TauCeti.Toric.faceAffineToricSchemeMap_def, Category.assoc, ← Spec.map_comp,
        show CommRingCat.ofHom (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ hface₁).toRingHom ≫
          CommRingCat.ofHom θ.toRingHom =
          CommRingCat.ofHom (θ.toRingHom.comp (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ hface₁).toRingHom)
          from rfl, hθ_comp]
      rw [show CommRingCat.ofHom p₁Ring =
          (Scheme.ΓSpecIso (.of (TauCeti.Toric.affineCoordinateRing hi₀ σ₁))).inv ≫ p₁.appTop from rfl,
        Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
        ← Scheme.isoSpec_Spec_inv, Iso.hom_inv_id, Category.comp_id]
    -- Now every `z ∈ Set.range j₁ ∩ Set.range j₂` lies in `Set.range (p₁ ≫ j₁) = Set.range (q ≫ faceMap₁ ≫ j₁)`!
    rintro z ⟨⟨x₁, rfl⟩, ⟨x₂, hx₂⟩⟩
    have hrange_pb : ∃ w : P, p₁ w = x₁ := by
      have := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback x₁ x₂ hx₂.symm
      obtain ⟨w, hw₁, -⟩ := this
      exact ⟨w, hw₁⟩
    obtain ⟨w, hw⟩ := hrange_pb
    refine ⟨q w, ?_⟩
    have h1 := congrFun (congrArg (fun m => m.base)
      (show q ≫ TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₁ ≫ j₁ = p₁ ≫ j₁ by
        rw [← Category.assoc, hq_p₁])) w
    simpa [hw] using h1
  · rintro _ ⟨w, rfl⟩
    refine ⟨⟨TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₁ w, rfl⟩, ?_⟩
    have h1 := congrFun (congrArg (fun m => m.base) hface_eq) w
    exact ⟨TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface₂ w, h1.symm⟩

/-- Given a regular toric variety `Z₁` over `Spec ℂ`, a regular cone `σ₀` in a fixed integral lattice
`i₀ : N₀ →+ V₀`, a proper morphism `π : Z₁ ⟶ affineToricScheme hi₀ σ₀` over `Spec ℂ`, and an open
immersion `ι₀ : affineToricScheme hi₀ ⊥ ⟶ Z₁` whose range is the dense torus of `Z₁` and which
satisfies `ι₀ ≫ π = faceMap (⊥ ≤ σ₀)`, there is a regular finite fan `Φ₀` on `i₀` with support `σ₀`
and an isomorphism `Φ₀.algebraicRealization ≅ Z₁` compatible with `π` on every chart. -/
theorem reconstruct_regular_fan_over_cone
    (Z₁ : ToricVarietyOver 𝐒)
    (hregZ : ∀ z : Z₁.X.left, IsRegularLocalRing (Z₁.X.left.presheaf.stalk z))
    {N₀ V₀ : Type} [AddCommGroup N₀] [AddCommGroup V₀] [Module ℝ V₀]
    {i₀ : N₀ →+ V₀} (hi₀ : TauCeti.Toric.IsIntegralLattice i₀)
    {σ₀ : PointedCone ℝ V₀} (hσ₀ : TauCeti.Toric.IsRegularCone i₀ σ₀)
    (π : Z₁.X.left ⟶ TauCeti.Toric.affineToricScheme hi₀ σ₀) [IsProper π]
    (hπ_over : π ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ₀))) = Z₁.X.hom)
    (ι₀ : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ Z₁.X.left) [IsOpenImmersion ι₀]
    (hι₀_range : Set.range ι₀ = Set.range Z₁.embedding.left)
    (hι₀_π : ι₀ ≫ π = TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀.toIsToricCone)) :
    ∃ (Φ₀ : TauCeti.Toric.Fan i₀)
      (hΦ₀_le : ∀ σ ∈ Φ₀.cones, σ ≤ σ₀)
      (eZ : Φ₀.algebraicRealization ≅ Z₁.X.left),
      Φ₀.IsRegular ∧
      Φ₀.support = (σ₀ : Set V₀) ∧
      ∀ σ : Φ₀.cones,
        Φ₀.affineToricChartι σ ≫ eZ.hom ≫ π =
          TauCeti.Toric.affineToricSchemeMap hi₀ hi₀ (AddMonoidHom.id N₀) LinearMap.id
            (fun _ => rfl) (fun _ hx => hΦ₀_le σ.1 σ.2 hx) := by
  classical
  have hι₀_over : ι₀ ≫ Z₁.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ ⊥))) := by
    rw [← hπ_over, ← Category.assoc, hι₀_π, TauCeti.Toric.faceAffineToricSchemeMap_def,
      ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
    exact AlgHom.commutes _ a
  -- Step 1: Cover `Z₁` by finitely many aligned regular charts (using quasi-compactness of `π`).
  have hcover_pt : ∀ z : Z₁.X.left,
      ∃ (σ_z : PointedCone ℝ V₀) (hσ_z : TauCeti.Toric.IsRegularCone i₀ σ_z)
        (j_z : TauCeti.Toric.affineToricScheme hi₀ σ_z ⟶ Z₁.X.left)
        (_ : IsOpenImmersion j_z),
        z ∈ Set.range j_z ∧
        j_z ≫ Z₁.X.hom =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ_z))) ∧
        TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ_z.toIsToricCone) ≫ j_z = ι₀ :=
    fun z => align_toric_chart_to_fixed_lattice Z₁ hregZ hi₀ ι₀ hι₀_over hι₀_range z
  choose σ_pt hσ_pt j_pt hj_pt hz_mem hj_over hj_bot using hcover_pt
  have : QuasiCompact π := inferInstance
  have hZ_compact : CompactSpace Z₁.X.left := by
    constructor
    have hcomp := QuasiCompact.isCompact_preimage (f := π) (U := Set.univ) isOpen_univ isCompact_univ
    simpa using hcomp
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun z : Z₁.X.left => Set.range (j_pt z))
    (fun z => (hj_pt z).base_open.isOpen_range)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, hz_mem z⟩)
  -- Step 2: Form the finite fan `Φ₀` whose cones are all faces of `{σ_pt z | z ∈ s}`!
  let conesSet : Set (PointedCone ℝ V₀) := {τ | ∃ z ∈ s, τ.IsFaceOf (σ_pt z)}
  have hcones_finite : conesSet.Finite := by
    have hfaces_fin : ∀ z : Z₁.X.left, {τ : PointedCone ℝ V₀ | τ.IsFaceOf (σ_pt z)}.Finite := by
      intro z
      have : Finite (TauCeti.Toric.ToricRay (σ_pt z)) :=
        TauCeti.Toric.ToricRay.finite_of_fg (hσ_pt z).fg
      let v : TauCeti.Toric.ToricRay (σ_pt z) → V₀ := fun ρ =>
        i₀ (TauCeti.Toric.primitiveGenerator hi₀ (hσ_pt z).toIsToricCone ρ)
      have hsub : {τ : PointedCone ℝ V₀ | τ.IsFaceOf (σ_pt z)} ⊆
          Set.range (fun A : Set (TauCeti.Toric.ToricRay (σ_pt z)) => PointedCone.hull ℝ (v '' A)) := by
        intro τ hτ
        refine ⟨{ρ | v ρ ∈ τ}, ?_⟩
        have hhull : σ_pt z = PointedCone.hull ℝ (Set.range v) := by
          have h1 := ((hσ_pt z).toIsToricCone.hull_primitiveGenerator hi₀).symm
          convert h1 using 2
          ext x; simp [v]
        have h2 := PointedCone.IsFaceOf.eq_hull_inter_of_eq_hull hτ hhull
        have hset : v '' {ρ | v ρ ∈ τ} = Set.range v ∩ (τ : Set V₀) := by
          ext x
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_range,
            SetLike.mem_coe]
          constructor
          · rintro ⟨ρ, hρ, rfl⟩; exact ⟨⟨ρ, rfl⟩, hρ⟩
          · rintro ⟨⟨ρ, rfl⟩, hρ⟩; exact ⟨ρ, hρ, rfl⟩
        dsimp only
        rw [hset, ← h2]
      exact (Set.finite_range _).subset hsub
    have heq : conesSet = ⋃ z ∈ (s : Set Z₁.X.left), {τ : PointedCone ℝ V₀ | τ.IsFaceOf (σ_pt z)} := by
      ext τ; simp [conesSet]
    rw [heq]
    exact s.finite_toSet.biUnion fun z _ => hfaces_fin z
  have hcones_reg : ∀ ⦃τ⦄, τ ∈ conesSet → TauCeti.Toric.IsRegularCone i₀ τ := by
    rintro τ ⟨z, -, hface⟩
    exact (hσ_pt z).of_isFaceOf hface
  -- For each `τ ∈ conesSet`, attach an aligned open immersion `j_cone τ : affineToricScheme hi₀ τ ⟶ Z₁.X.left`.
  have hcone_chart : ∀ τ (hτ : τ ∈ conesSet),
      ∃ (j_τ : TauCeti.Toric.affineToricScheme hi₀ τ ⟶ Z₁.X.left) (_ : IsOpenImmersion j_τ),
        j_τ ≫ Z₁.X.hom =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ τ))) ∧
        TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric (hcones_reg hτ).toIsToricCone) ≫ j_τ = ι₀ := by
    rintro τ ⟨z, -, hface⟩
    have : IsOpenImmersion (j_pt z) := hj_pt z
    have : IsOpenImmersion (TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface) :=
      (hσ_pt z).toIsToricCone.rational.isOpenImmersion_faceAffineToricSchemeMap hi₀ hface
    refine ⟨TauCeti.Toric.faceAffineToricSchemeMap hi₀ hface ≫ j_pt z, inferInstance, ?_, ?_⟩
    · rw [Category.assoc, hj_over z, TauCeti.Toric.faceAffineToricSchemeMap_def, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro a
      exact AlgHom.commutes (TauCeti.Toric.faceAffineCoordinateRingMap hi₀ hface) a
    · rw [← Category.assoc, TauCeti.Toric.faceAffineToricSchemeMap_comp, hj_bot z]
  choose j_cone hj_cone_oi hj_cone_over hj_cone_bot using hcone_chart
  let Φ₀ : TauCeti.Toric.Fan i₀ :=
    { lattice := hi₀
      cones := conesSet
      finite_cones := hcones_finite
      isToricCone := fun _ hτ => (hcones_reg hτ).toIsToricCone
      mem_of_isFaceOf := fun _ _ ⟨z, hz, h1⟩ h2 => ⟨z, hz, h2.trans h1⟩
      inf_isFaceOf_left := fun τ₁ τ₂ hτ₁ hτ₂ => by
        have := hj_cone_oi τ₁ hτ₁
        have := hj_cone_oi τ₂ hτ₂
        exact (aligned_chart_inf_isFaceOf_and_range Z₁ hi₀ ι₀
          (hcones_reg hτ₁) (hcones_reg hτ₂) (j_cone τ₁ hτ₁) (j_cone τ₂ hτ₂)
          (hj_cone_over τ₁ hτ₁) (hj_cone_over τ₂ hτ₂) (hj_cone_bot τ₁ hτ₁) (hj_cone_bot τ₂ hτ₂)).1 }
  have hΦ₀_reg : Φ₀.IsRegular := TauCeti.Toric.Fan.isRegular_iff.mpr fun _ hτ => hcones_reg hτ
  -- Step 3: Build `eZ : Φ₀.algebraicRealization ≅ Z₁.X.left` from the cocone `{j_cone τ}`.
  have hj_compat : ∀ {τ σ : Φ₀.cones} (h : τ.val.IsFaceOf σ.val),
      TauCeti.Toric.faceAffineToricSchemeMap hi₀ h ≫ j_cone σ.val σ.property =
        j_cone τ.val τ.property := by
    intro τ σ h
    have := hj_cone_oi τ.val τ.property
    have := hj_cone_oi σ.val σ.property
    have hinf : τ.val ⊓ σ.val = τ.val := inf_eq_left.mpr h.le
    obtain ⟨h1, h2, heq, -⟩ := aligned_chart_inf_isFaceOf_and_range Z₁ hi₀ ι₀
      (hcones_reg τ.property) (hcones_reg σ.property)
      (j_cone τ.val τ.property) (j_cone σ.val σ.property)
      (hj_cone_over τ.val τ.property) (hj_cone_over σ.val σ.property)
      (hj_cone_bot τ.val τ.property) (hj_cone_bot σ.val σ.property)
    have hsubst : ∀ (τ' : PointedCone ℝ V₀) (heq_cone : τ' = τ.val) (hf₁ : τ'.IsFaceOf τ.val)
        (hf₂ : τ'.IsFaceOf σ.val),
        TauCeti.Toric.faceAffineToricSchemeMap hi₀ hf₁ ≫ j_cone τ.val τ.property =
          TauCeti.Toric.faceAffineToricSchemeMap hi₀ hf₂ ≫ j_cone σ.val σ.property →
        TauCeti.Toric.faceAffineToricSchemeMap hi₀ h ≫ j_cone σ.val σ.property =
          j_cone τ.val τ.property := by
      rintro _ rfl hf₁ hf₂ heq'
      rw [TauCeti.Toric.faceAffineToricSchemeMap_id, Category.id_comp] at heq'
      exact heq'.symm
    exact hsubst (τ.val ⊓ σ.val) hinf h1 h2 heq
  let coc : Limits.Cocone Φ₀.affineToricDiagram :=
    { pt := Z₁.X.left
      ι :=
        { app := fun σ => j_cone σ.val σ.property
          naturality := fun τ σ f => by
            simp only [Functor.const_obj_obj, Functor.const_obj_map,
              TauCeti.Toric.Fan.affineToricDiagram_map]
            exact hj_compat (Φ₀.isFaceOf_of_le σ.property τ.property (leOfHom f)) } }
  let eZ_hom : Φ₀.algebraicRealization ⟶ Z₁.X.left := Φ₀.isColimitAffineToricCocone.desc coc
  have heZ_chart : ∀ σ : Φ₀.cones, Φ₀.affineToricChartι σ ≫ eZ_hom = j_cone σ.val σ.property :=
    fun σ => by
      rw [← TauCeti.Toric.Fan.affineToricCocone_ι_app]
      exact Φ₀.isColimitAffineToricCocone.fac coc σ
  have heZ_inj : Function.Injective eZ_hom.base := by
    intro x₁ x₂ hx
    obtain ⟨σ₁, y₁, rfl⟩ := Φ₀.exists_affineToricChartι_apply_eq x₁
    obtain ⟨σ₂, y₂, rfl⟩ := Φ₀.exists_affineToricChartι_apply_eq x₂
    have := hj_cone_oi σ₁.val σ₁.property
    have := hj_cone_oi σ₂.val σ₂.property
    have hy : j_cone σ₁.val σ₁.property y₁ = j_cone σ₂.val σ₂.property y₂ := by
      have h1 := congrFun (congrArg (fun m => m.base) (heZ_chart σ₁)) y₁
      have h2 := congrFun (congrArg (fun m => m.base) (heZ_chart σ₂)) y₂
      exact h1.symm.trans (hx.trans h2)
    obtain ⟨hf₁, hf₂, hfeq, hrange⟩ := aligned_chart_inf_isFaceOf_and_range Z₁ hi₀ ι₀
      (hcones_reg σ₁.property) (hcones_reg σ₂.property)
      (j_cone σ₁.val σ₁.property) (j_cone σ₂.val σ₂.property)
      (hj_cone_over σ₁.val σ₁.property) (hj_cone_over σ₂.val σ₂.property)
      (hj_cone_bot σ₁.val σ₁.property) (hj_cone_bot σ₂.val σ₂.property)
    have hmem : j_cone σ₁.val σ₁.property y₁ ∈
        Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀ hf₁ ≫ j_cone σ₁.val σ₁.property) := by
      rw [← hrange]
      exact ⟨⟨y₁, rfl⟩, ⟨y₂, hy.symm⟩⟩
    obtain ⟨w, hw⟩ := hmem
    have hy₁ : TauCeti.Toric.faceAffineToricSchemeMap hi₀ hf₁ w = y₁ :=
      (hj_cone_oi σ₁.val σ₁.property).base_open.injective hw
    have hy₂ : TauCeti.Toric.faceAffineToricSchemeMap hi₀ hf₂ w = y₂ := by
      apply (hj_cone_oi σ₂.val σ₂.property).base_open.injective
      have h1 := congrFun (congrArg (fun m => m.base) hfeq) w
      exact h1.symm.trans (hw.trans hy)
    let σ₁₂ : Φ₀.cones := ⟨σ₁.val ⊓ σ₂.val, Φ₀.mem_of_isFaceOf σ₁.property hf₁⟩
    rw [← hy₁, ← hy₂]
    have h1 := congrFun (congrArg (fun m => m.base)
      (TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ₀) (τ := σ₁₂) (σ := σ₁) hf₁)) w
    have h2 := congrFun (congrArg (fun m => m.base)
      (TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι (Φ := Φ₀) (τ := σ₁₂) (σ := σ₂) hf₂)) w
    exact h1.trans h2.symm
  have heZ_open : IsOpenMap eZ_hom.base := by
    intro U hU
    have hU_eq : eZ_hom.base '' U =
        ⋃ σ : Φ₀.cones, (j_cone σ.val σ.property).base '' (Φ₀.affineToricChartι σ ⁻¹' U) := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · rintro ⟨x, hxU, rfl⟩
        obtain ⟨σ, w, rfl⟩ := Φ₀.exists_affineToricChartι_apply_eq x
        refine ⟨σ, w, hxU, ?_⟩
        exact (congrFun (congrArg (fun m => m.base) (heZ_chart σ)) w).symm
      · rintro ⟨σ, w, hwU, rfl⟩
        refine ⟨Φ₀.affineToricChartι σ w, hwU, ?_⟩
        exact congrFun (congrArg (fun m => m.base) (heZ_chart σ)) w
    rw [hU_eq]
    refine isOpen_iUnion fun σ => ?_
    exact (hj_cone_oi σ.val σ.property).base_open.isOpenMap _
      (hU.preimage (Φ₀.affineToricChartι σ).continuous)
  have heZ_stalk : ∀ x : Φ₀.algebraicRealization, IsIso (eZ_hom.stalkMap x) := by
    intro x
    obtain ⟨σ, w, rfl⟩ := Φ₀.exists_affineToricChartι_apply_eq x
    let : IsOpenImmersion (j_cone σ.val σ.property) := hj_cone_oi σ.val σ.property
    have h1 : IsIso ((Φ₀.affineToricChartι σ ≫ eZ_hom).stalkMap w) := by
      rw [heZ_chart σ]; infer_instance
    have hcomp := Scheme.Hom.stalkMap_comp (Φ₀.affineToricChartι σ) eZ_hom w
    have : IsIso ((Φ₀.affineToricChartι σ).stalkMap w) := inferInstance
    have : IsIso (eZ_hom.stalkMap (Φ₀.affineToricChartι σ w) ≫ (Φ₀.affineToricChartι σ).stalkMap w) := by
      rw [← hcomp]; exact h1
    exact IsIso.of_isIso_comp_right (eZ_hom.stalkMap (Φ₀.affineToricChartι σ w))
      ((Φ₀.affineToricChartι σ).stalkMap w)
  have heZ_oi : IsOpenImmersion eZ_hom :=
    @LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _ _ eZ_hom.toLRSHom
      (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap eZ_hom.continuous heZ_inj heZ_open)
      heZ_stalk
  have heZ_surj : Surjective eZ_hom := ⟨fun z => by
    have hz_in : z ∈ ⋃ w ∈ s, Set.range (j_pt w) := hs (Set.mem_univ z)
    simp only [Set.mem_iUnion, Set.mem_range] at hz_in
    obtain ⟨w, hws, y, rfl⟩ := hz_in
    have hw_mem : σ_pt w ∈ Φ₀.cones := ⟨w, hws, PointedCone.IsFaceOf.refl _⟩
    have := hj_pt w
    have := hj_cone_oi (σ_pt w) hw_mem
    -- `j_cone (σ_pt w) hw_mem` and `j_pt w` both extend `ι₀` on `Spec ℂ[S_{σ_pt w}]`, so they are equal!
    have hj_eq : j_cone (σ_pt w) hw_mem = j_pt w := by
      let f_bot := TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric (hσ_pt w).toIsToricCone)
      have : IsOpenImmersion f_bot :=
        (hσ_pt w).toIsToricCone.rational.isOpenImmersion_faceAffineToricSchemeMap hi₀ _
      have : IsIntegral (TauCeti.Toric.affineToricScheme hi₀ (σ_pt w)) :=
        (affine_isIntegral_iff _).mpr inferInstance
      have hdense : Dense (Set.range f_bot) := by
        have : Nonempty (TauCeti.Toric.affineToricScheme hi₀ ⊥) :=
          PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
        exact f_bot.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty f_bot)
      have : IsSeparated Z₁.X.hom := Z₁.separated
      exact ext_of_dense_iUnion_range_of_isSeparated Z₁.X.hom
        (by rw [hj_cone_over, hj_over])
        (fun _ : Unit => f_bot) (by simpa [Set.iUnion_const] using hdense)
        (fun _ => by rw [hj_cone_bot, hj_bot])
    refine ⟨Φ₀.affineToricChartι ⟨σ_pt w, hw_mem⟩ y, ?_⟩
    have h1 := congrFun (congrArg (fun m => m.base) (heZ_chart ⟨σ_pt w, hw_mem⟩)) y
    exact h1.trans (congrFun (congrArg (fun m => m.base) hj_eq) y)⟩
  have : IsIso eZ_hom := (isIso_iff_isOpenImmersion_and_surjective eZ_hom).mpr ⟨heZ_oi, heZ_surj⟩
  let eZ : Φ₀.algebraicRealization ≅ Z₁.X.left := asIso eZ_hom
  -- Step 4: Every cone of `Φ₀` satisfies `τ ≤ σ₀` and chart compatibility with `π`.
  have hΦ₀_le_and_pi : ∀ τ (hτ : τ ∈ Φ₀.cones),
      ∃ hle : τ ≤ σ₀,
        j_cone τ hτ ≫ π = TauCeti.Toric.affineToricSchemeMap hi₀ hi₀ (AddMonoidHom.id N₀)
          LinearMap.id (fun _ => rfl) (fun _ hx => hle hx) := fun τ hτ =>
    aligned_chart_le_base_cone Z₁.X.left hi₀ hσ₀ (hcones_reg hτ).toIsToricCone π ι₀ hι₀_π
      (j_cone τ hτ) (hj_cone_bot τ hτ)
  have hΦ₀_le : ∀ τ ∈ Φ₀.cones, τ ≤ σ₀ := fun τ hτ => (hΦ₀_le_and_pi τ hτ).1
  -- Step 5: `Φ₀.support = (σ₀ : Set V₀)` using the valuative criterion for `π` on lattice points!
  have hsupp_eq : Φ₀.support = (σ₀ : Set V₀) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨τ, hτ, hxτ⟩ := Φ₀.mem_support.mp hx
      exact hΦ₀_le τ hτ hxτ
    · -- First show every lattice point `i₀ v ∈ σ₀` lies in `Φ₀.support`.
      have hlat : ∀ v : N₀, i₀ v ∈ σ₀ → i₀ v ∈ Φ₀.support := by
        intro v hv
        have hprop : IsProper π := inferInstance
        rw [IsProper.eq_valuativeCriterion] at hprop
        have hval : ValuativeCriterion π := hprop.1.1.1
        have : ValuationRing (PowerSeries ℂ) := inferInstance
        let χ_vAlg : TauCeti.Toric.affineCoordinateRing hi₀ ⊥ →ₐ[ℂ] LaurentSeries ℂ :=
          MonoidAlgebra.lift ℂ (LaurentSeries ℂ) (Multiplicative (TauCeti.Toric.dualSemigroup hi₀ ⊥))
            { toFun := fun g => HahnSeries.single ((toAdd g).1 v) (1 : ℂ)
              map_one' := by
                simp only [toAdd_one, AddSubmonoid.coe_zero, AddMonoidHom.zero_apply,
                  HahnSeries.single_zero_one]
              map_mul' := fun g₁ g₂ => by
                simp only [toAdd_mul, AddSubmonoid.coe_add, AddMonoidHom.add_apply,
                  HahnSeries.single_mul_single, one_mul] }
        let χ_v : TauCeti.Toric.affineCoordinateRing hi₀ ⊥ →+* LaurentSeries ℂ := χ_vAlg.toRingHom
        let ψ_vAlg : TauCeti.Toric.affineCoordinateRing hi₀ σ₀ →ₐ[ℂ] PowerSeries ℂ :=
          MonoidAlgebra.lift ℂ (PowerSeries ℂ) (Multiplicative (TauCeti.Toric.dualSemigroup hi₀ σ₀))
            { toFun := fun g => PowerSeries.X ^ ((toAdd g).1 v).toNat
              map_one' := by
                simp only [toAdd_one, AddSubmonoid.coe_zero, AddMonoidHom.zero_apply,
                  Int.toNat_zero, pow_zero]
              map_mul' := fun g₁ g₂ => by
                have h1 : 0 ≤ (toAdd g₁).1 v := by
                  have := (TauCeti.Toric.mem_dualSemigroup hi₀ (toAdd g₁).1).mp (toAdd g₁).2 hv
                  rw [hi₀.realCharacter_apply] at this; exact_mod_cast this
                have h2 : 0 ≤ (toAdd g₂).1 v := by
                  have := (TauCeti.Toric.mem_dualSemigroup hi₀ (toAdd g₂).1).mp (toAdd g₂).2 hv
                  rw [hi₀.realCharacter_apply] at this; exact_mod_cast this
                simp only [toAdd_mul, AddSubmonoid.coe_add, AddMonoidHom.add_apply,
                  Int.toNat_add h1 h2, pow_add] }
        let ψ_v : TauCeti.Toric.affineCoordinateRing hi₀ σ₀ →+* PowerSeries ℂ := ψ_vAlg.toRingHom
        have hψ_comp : (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp ψ_v =
            χ_v.comp (TauCeti.Toric.faceAffineCoordinateRingMap hi₀
              (bot_isFaceOf_toric hσ₀.toIsToricCone)).toRingHom := by
          apply RingHom.ext
          intro x
          induction x using MonoidAlgebra.induction_linear with
          | zero => simp
          | add f₁ f₂ hf₁ hf₂ => simp only [map_add, hf₁, hf₂]
          | single g a =>
            have hpos : 0 ≤ (toAdd g).1 v := by
              have := (TauCeti.Toric.mem_dualSemigroup hi₀ (toAdd g).1).mp (toAdd g).2 hv
              rw [hi₀.realCharacter_apply] at this; exact_mod_cast this
            have hsingle_eq : MonoidAlgebra.single g a = a • MonoidAlgebra.single g (1 : ℂ) := by
              rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [hsingle_eq, Algebra.smul_def, RingHom.comp_apply, RingHom.comp_apply,
              map_mul, map_mul, map_mul, map_mul]
            congr 1
            · change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (ψ_vAlg (algebraMap ℂ _ a)) =
                χ_vAlg ((TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₀.toIsToricCone))
                  (algebraMap ℂ _ a))
              rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
              exact (HahnSeries.algebraMap_apply' (S := ℂ) (R := ℂ) (Γ := ℤ) a).symm
            · change algebraMap (PowerSeries ℂ) (LaurentSeries ℂ) (ψ_vAlg (MonoidAlgebra.single g 1)) =
                χ_vAlg ((TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₀.toIsToricCone))
                  (MonoidAlgebra.single g 1))
              dsimp only [ψ_vAlg]
              rw [MonoidAlgebra.lift_single, one_smul]
              simp only [MonoidHom.coe_mk, OneHom.coe_mk]
              rw [LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X_pow,
                Int.toNat_of_nonneg hpos]
              obtain ⟨m, rfl⟩ := ofAdd.surjective g
              rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
              dsimp only [χ_vAlg]
              conv_rhs => rw [MonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
              rfl
        let S : ValuativeCommSq π :=
          { R := PowerSeries ℂ
            K := LaurentSeries ℂ
            i₁ := Spec.map (CommRingCat.ofHom χ_v) ≫ ι₀
            i₂ := Spec.map (CommRingCat.ofHom ψ_v)
            commSq := ⟨by
              rw [Category.assoc, hι₀_π, TauCeti.Toric.faceAffineToricSchemeMap_def,
                ← Spec.map_comp, ← Spec.map_comp]
              congr 1; apply CommRingCat.hom_ext
              exact hψ_comp.symm⟩ }
        obtain ⟨uVal⟩ := hval S
        let lStruct : S.commSq.LiftStruct := uVal.default
        let l : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ Z₁.X.left := lStruct.l
        let cPt : Spec (CommRingCat.of (PowerSeries ℂ)) :=
          ⟨IsLocalRing.maximalIdeal (PowerSeries ℂ), inferInstance⟩
        have hc_in : l cPt ∈ ⋃ w ∈ s, Set.range (j_pt w) := hs (Set.mem_univ (l cPt))
        simp only [Set.mem_iUnion, Set.mem_range] at hc_in
        obtain ⟨w, hws, y, hy⟩ := hc_in
        have := hj_pt w
        have hl_in_w : Set.range l ⊆ Set.range (j_pt w) := by
          rintro _ ⟨x, rfl⟩
          have hx_spec : x ⤳ cPt :=
            (PrimeSpectrum.le_iff_specializes _ _).mp (IsLocalRing.le_maximalIdeal x.isPrime.ne_top)
          exact (hx_spec.map l.continuous).mem_open (hj_pt w).base_open.isOpen_range ⟨y, hy⟩
        let lw : Spec (CommRingCat.of (PowerSeries ℂ)) ⟶ TauCeti.Toric.affineToricScheme hi₀ (σ_pt w) :=
          IsOpenImmersion.lift (j_pt w) l hl_in_w
        have hlw_fac : lw ≫ j_pt w = l := IsOpenImmersion.lift_fac _ _ _
        let rw_hom : TauCeti.Toric.affineCoordinateRing hi₀ (σ_pt w) →+* PowerSeries ℂ :=
          (Spec.preimage lw).hom
        have hrw_spec : Spec.map (CommRingCat.ofHom rw_hom) = lw := Spec.map_preimage lw
        have hrw_comp : (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp rw_hom =
            χ_v.comp (TauCeti.Toric.faceAffineCoordinateRingMap hi₀
              (bot_isFaceOf_toric (hσ_pt w).toIsToricCone)).toRingHom := by
          have hspec : Spec.map (CommRingCat.ofHom ((algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp rw_hom)) =
              Spec.map (CommRingCat.ofHom (χ_v.comp (TauCeti.Toric.faceAffineCoordinateRingMap hi₀
                (bot_isFaceOf_toric (hσ_pt w).toIsToricCone)).toRingHom)) := by
            refine (cancel_mono (j_pt w)).mp ?_
            rw [show CommRingCat.ofHom ((algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)).comp rw_hom) =
                CommRingCat.ofHom rw_hom ≫ CommRingCat.ofHom (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ))
                from rfl, Spec.map_comp, hrw_spec, Category.assoc, hlw_fac, lStruct.fac_left]
            rw [show CommRingCat.ofHom (χ_v.comp _) = CommRingCat.ofHom _ ≫ CommRingCat.ofHom χ_v from rfl,
              Spec.map_comp, ← TauCeti.Toric.faceAffineToricSchemeMap_def, Category.assoc, hj_bot w]
          apply RingHom.ext; intro x
          exact ConcreteCategory.congr_hom (Spec.map_injective hspec) x
        have hv_in_w : i₀ v ∈ σ_pt w := by
          refine ((hσ_pt w).mem_iff_forall_realCharacter_nonneg hi₀).mpr fun m hmw => ?_
          rw [hi₀.realCharacter_apply]
          suffices hge : (0 : ℤ) ≤ m v by exact_mod_cast hge
          by_contra hlt
          push Not at hlt
          let mw : TauCeti.Toric.dualSemigroup hi₀ (σ_pt w) := ⟨m, hmw⟩
          have h1 := RingHom.congr_fun hrw_comp (MonoidAlgebra.single (ofAdd mw) (1 : ℂ))
          have h1' : HahnSeries.ofPowerSeries ℤ ℂ (rw_hom (MonoidAlgebra.single (ofAdd mw) 1)) =
              HahnSeries.single (m v) (1 : ℂ) := by
            rw [RingHom.comp_apply, RingHom.comp_apply, LaurentSeries.coe_algebraMap] at h1
            refine h1.trans ?_
            change χ_vAlg ((TauCeti.Toric.faceAffineCoordinateRingMap hi₀
              (bot_isFaceOf_toric (hσ_pt w).toIsToricCone)) (MonoidAlgebra.single (ofAdd mw) 1)) = _
            rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
            dsimp only [χ_vAlg]
            rw [MonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
            rfl
          have hcoeff := congrArg (fun s : LaurentSeries ℂ => s.coeff (m v)) h1'
          rw [HahnSeries.coeff_single_same] at hcoeff
          have hzero : (HahnSeries.ofPowerSeries ℤ ℂ (rw_hom (MonoidAlgebra.single (ofAdd mw) 1))).coeff
              (m v) = 0 := by
            rw [HahnSeries.ofPowerSeries_apply]
            apply HahnSeries.embDomain_of_notMem_range
            rintro ⟨k, hk⟩
            have : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
            change (k : ℤ) = m v at hk
            omega
          rw [hzero] at hcoeff
          exact zero_ne_one hcoeff
        exact Φ₀.mem_support.mpr ⟨σ_pt w, ⟨w, hws, PointedCone.IsFaceOf.refl _⟩, hv_in_w⟩
      -- Now extend from lattice points `i₀ v ∈ σ₀` to all `x ∈ σ₀` by rational approximation + pigeonhole!
      intro x hx
      obtain ⟨n₀, b₀, r₀, hb₀⟩ := hσ₀.exists_basis
      have : Finite (TauCeti.Toric.ToricRay σ₀) := TauCeti.Toric.ToricRay.finite_of_fg hσ₀.fg
      let : Fintype (TauCeti.Toric.ToricRay σ₀) :=
        Fintype.ofFinite (TauCeti.Toric.ToricRay σ₀)
      let B₀ := hi₀.isBaseChange.basis b₀
      have hcoord_nonneg : ∀ ρ : TauCeti.Toric.ToricRay σ₀, 0 ≤ B₀.repr x (r₀ ρ) := fun ρ => by
        have hm_dual : (b₀.coord (r₀ ρ)).toAddMonoidHom ∈ TauCeti.Toric.dualSemigroup hi₀ σ₀ := by
          rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hσ₀.toIsToricCone
            hb₀.isPrimitiveGenerator_apply]
          intro ρ'
          change b₀.coord (r₀ ρ) (b₀ (r₀ ρ')) ≥ 0
          rw [Module.Basis.coord_apply, Module.Basis.repr_self]
          by_cases h : r₀ ρ' = r₀ ρ
          · rw [h, Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
        have hge := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_dual hx
        rwa [hi₀.realCharacter_coord, Module.Basis.coord_apply] at hge
      have hcoord_zero : ∀ k : Fin n₀, (∀ ρ, r₀ ρ ≠ k) → B₀.repr x k = 0 := fun k hk => by
        have hm_pos : (b₀.coord k).toAddMonoidHom ∈ TauCeti.Toric.dualSemigroup hi₀ σ₀ := by
          rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hσ₀.toIsToricCone
            hb₀.isPrimitiveGenerator_apply]
          intro ρ'
          change b₀.coord k (b₀ (r₀ ρ')) ≥ 0
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm (hk ρ'))]
        have hm_neg : (-(b₀.coord k).toAddMonoidHom) ∈ TauCeti.Toric.dualSemigroup hi₀ σ₀ := by
          rw [TauCeti.Toric.mem_dualSemigroup_iff_of_isPrimitiveGenerator hi₀ hσ₀.toIsToricCone
            hb₀.isPrimitiveGenerator_apply]
          intro ρ'
          change -(b₀.coord k (b₀ (r₀ ρ'))) ≥ 0
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm (hk ρ')), neg_zero]
        have hge := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_pos hx
        have hle := (TauCeti.Toric.mem_dualSemigroup hi₀ _).mp hm_neg hx
        rw [hi₀.realCharacter_coord, Module.Basis.coord_apply] at hge
        have hneg_eq : hi₀.realCharacter (-(b₀.coord k).toAddMonoidHom) x = -(B₀.repr x k) := by
          rw [map_neg, LinearMap.neg_apply, hi₀.realCharacter_coord, Module.Basis.coord_apply]
        rw [hneg_eq] at hle
        linarith
      have hx_sum : x = ∑ ρ : TauCeti.Toric.ToricRay σ₀, B₀.repr x (r₀ ρ) • i₀ (b₀ (r₀ ρ)) := by
        conv_lhs => rw [← B₀.sum_repr x]
        have hsub_sum : ∑ k ∈ (Finset.univ : Finset (Fin n₀)), B₀.repr x k • B₀ k =
            ∑ k ∈ Finset.univ.image r₀, B₀.repr x k • B₀ k := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hk
          rw [hcoord_zero k hk, zero_smul]
        rw [hsub_sum, Finset.sum_image (fun a _ b _ h => r₀.injective h)]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [hi₀.isBaseChange.basis_apply]
        rfl
      let w : ℕ → N₀ := fun n =>
        ∑ ρ : TauCeti.Toric.ToricRay σ₀, ⌊((n + 1 : ℕ) : ℝ) * B₀.repr x (r₀ ρ)⌋₊ • b₀ (r₀ ρ)
      have hw_in_σ₀ : ∀ n : ℕ, i₀ (w n) ∈ σ₀ := fun n => by
        dsimp only [w]
        rw [map_sum]
        refine sum_mem fun ρ _ => ?_
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
        have hmem_ray : i₀ (b₀ (r₀ ρ)) ∈ σ₀ := by
          refine ρ.val.isFaceOf.le ?_
          rw [(hb₀.isPrimitiveGenerator_apply ρ).eq_primitiveGenerator hi₀ hσ₀.toIsToricCone]
          exact TauCeti.Toric.primitiveGenerator_mem hi₀ hσ₀.toIsToricCone ρ
        exact PointedCone.smul_mem _ (Nat.cast_nonneg _) hmem_ray
      have hw_in_supp : ∀ n : ℕ, ∃ τ : Φ₀.cones, i₀ (w n) ∈ τ.val := fun n => by
        obtain ⟨τ, hτ, hmem⟩ := Φ₀.mem_support.mp (hlat (w n) (hw_in_σ₀ n))
        exact ⟨⟨τ, hτ⟩, hmem⟩
      choose τ_seq hτ_seq using hw_in_supp
      have : Finite Φ₀.cones := Φ₀.finite_cones.to_subtype
      obtain ⟨τ, hτ_inf_coe⟩ := Finite.exists_infinite_fiber τ_seq
      have hτ_inf : (τ_seq ⁻¹' {τ}).Infinite := Set.infinite_coe_iff.mp hτ_inf_coe
      have hτ_mem : ∀ n : ℕ, τ_seq n = τ →
          (((n + 1 : ℕ) : ℝ)⁻¹) • i₀ (w n) ∈ τ.val := fun n hn => by
        have hpos : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ)⁻¹) := by positivity
        exact PointedCone.smul_mem _ hpos (hn ▸ hτ_seq n)
      -- By `IsRegularCone.mem_iff_forall_realCharacter_nonneg`, show `x ∈ τ.val` via `ℝ`-limits!
      have hx_in_τ : x ∈ τ.val := by
        refine (((TauCeti.Toric.Fan.isRegular_iff.mp hΦ₀_reg) τ.val τ.property).mem_iff_forall_realCharacter_nonneg hi₀).mpr fun m hm => ?_
        have htend_coord : ∀ ρ : TauCeti.Toric.ToricRay σ₀,
            Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹) *
              (⌊((n + 1 : ℕ) : ℝ) * B₀.repr x (r₀ ρ)⌋₊ : ℝ))
              Filter.atTop (nhds (B₀.repr x (r₀ ρ))) := by
          intro ρ
          have hc := hcoord_nonneg ρ
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (g := fun n : ℕ => B₀.repr x (r₀ ρ) - (((n + 1 : ℕ) : ℝ)⁻¹))
            (h := fun _ : ℕ => B₀.repr x (r₀ ρ)) ?_ tendsto_const_nhds ?_ ?_
          · have hinv : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
              simpa [one_div, Nat.cast_add, Nat.cast_one] using
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            simpa using tendsto_const_nhds.sub hinv
          · intro n
            have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hfl : ((n + 1 : ℕ) : ℝ) * B₀.repr x (r₀ ρ) - 1 <
                (⌊((n + 1 : ℕ) : ℝ) * B₀.repr x (r₀ ρ)⌋₊ : ℝ) :=
              Nat.sub_one_lt_floor _
            have h1 := mul_le_mul_of_nonneg_left hfl.le (inv_nonneg.mpr hn_pos.le)
            rw [mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h1
            exact h1
          · intro n
            have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hfl : (⌊((n + 1 : ℕ) : ℝ) * B₀.repr x (r₀ ρ)⌋₊ : ℝ) ≤
                ((n + 1 : ℕ) : ℝ) * B₀.repr x (r₀ ρ) :=
              Nat.floor_le (mul_nonneg hn_pos.le hc)
            have h1 := mul_le_mul_of_nonneg_left hfl (inv_nonneg.mpr hn_pos.le)
            rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul] at h1
            exact h1
        have htend : Filter.Tendsto
            (fun n : ℕ => hi₀.realCharacter m ((((n + 1 : ℕ) : ℝ)⁻¹) • i₀ (w n)))
            Filter.atTop (nhds (hi₀.realCharacter m x)) := by
          have heq_fn : (fun n : ℕ => hi₀.realCharacter m ((((n + 1 : ℕ) : ℝ)⁻¹) • i₀ (w n))) =
              (fun n : ℕ => ∑ ρ : TauCeti.Toric.ToricRay σ₀,
                ((((n + 1 : ℕ) : ℝ)⁻¹) * (⌊((n + 1 : ℕ) : ℝ) * B₀.repr x (r₀ ρ)⌋₊ : ℝ)) *
                  hi₀.realCharacter m (i₀ (b₀ (r₀ ρ)))) := by
            funext n
            dsimp only [w]
            rw [map_smul, map_sum, map_sum, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro ρ _
            rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul, smul_eq_mul, mul_assoc]
          have hlim_eq : hi₀.realCharacter m x =
              ∑ ρ : TauCeti.Toric.ToricRay σ₀, B₀.repr x (r₀ ρ) * hi₀.realCharacter m (i₀ (b₀ (r₀ ρ))) := by
            conv_lhs => rw [hx_sum]
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro ρ _
            rw [map_smul, smul_eq_mul]
          rw [heq_fn, hlim_eq]
          exact tendsto_finsetSum _ fun ρ _ => (htend_coord ρ).mul_const _
        exact ge_of_tendsto' (htend.comp (Nat.nth_strictMono hτ_inf).tendsto_atTop) fun k =>
          (TauCeti.Toric.mem_dualSemigroup hi₀ m).mp hm
            (hτ_mem (Nat.nth (fun n => τ_seq n = τ) k) (Nat.nth_mem_of_infinite hτ_inf k))
      exact Φ₀.mem_support.mpr ⟨τ.val, τ.property, hx_in_τ⟩
  refine ⟨Φ₀, hΦ₀_le, eZ, hΦ₀_reg, hsupp_eq, ?_⟩
  intro σ
  rw [← Category.assoc, show eZ.hom = eZ_hom from rfl, heZ_chart σ]
  exact (hΦ₀_le_and_pi σ.val σ.property).2

/-! ### Helper 10: Splitting a regular fan supported on `σ₁ × ⊥` into a factor fan times the zero cone -/

/-- A regular fan `Φ₀` on a product lattice `i₁.prodMap i₂` whose support equals `(σ₁ : Set V₁) ×ˢ {0}`
splits as `Φ.prod (Fan.ofCone hi₂ (isToricCone_bot i₂))` for a regular fan `Φ` on `i₁` with
support `σ₁`. -/
theorem split_fan_prod_bot
    {N₁ N₂ V₁ V₂ : Type} [AddCommGroup N₁] [AddCommGroup N₂]
    [AddCommGroup V₁] [AddCommGroup V₂] [Module ℝ V₁] [Module ℝ V₂]
    {i₁ : N₁ →+ V₁} {i₂ : N₂ →+ V₂}
    (hi₁ : TauCeti.Toric.IsIntegralLattice i₁) (hi₂ : TauCeti.Toric.IsIntegralLattice i₂)
    {σ₁ : PointedCone ℝ V₁}
    (Φ₀ : TauCeti.Toric.Fan (i₁.prodMap i₂))
    (hΦ₀_reg : Φ₀.IsRegular)
    (hΦ₀_supp : Φ₀.support = (σ₁.prod (⊥ : PointedCone ℝ V₂) : Set (V₁ × V₂))) :
    ∃ (Φ : TauCeti.Toric.Fan i₁),
      Φ.IsRegular ∧
      Φ.support = (σ₁ : Set V₁) ∧
      Φ.prod (TauCeti.Toric.Fan.ofCone hi₂ (TauCeti.Toric.isToricCone_bot i₂)) = Φ₀ := by
  classical
  have hcone_prod : ∀ σ' ∈ Φ₀.cones,
      σ' = (PointedCone.map (LinearMap.fst ℝ V₁ V₂) σ').prod (⊥ : PointedCone ℝ V₂) := by
    intro σ' hσ'
    ext ⟨v₁, v₂⟩
    simp only [Submodule.mem_prod, PointedCone.mem_map, LinearMap.fst_apply, Submodule.mem_bot]
    constructor
    · intro hv
      have hsupp : (v₁, v₂) ∈ Φ₀.support := Φ₀.mem_support.mpr ⟨σ', hσ', hv⟩
      rw [hΦ₀_supp] at hsupp
      have hv₂ : v₂ = 0 := by simpa using hsupp.2
      exact ⟨⟨(v₁, v₂), hv, rfl⟩, hv₂⟩
    · rintro ⟨⟨⟨u₁, u₂⟩, hu, rfl⟩, rfl⟩
      have hsupp : (u₁, u₂) ∈ Φ₀.support := Φ₀.mem_support.mpr ⟨σ', hσ', hu⟩
      rw [hΦ₀_supp] at hsupp
      have hu₂ : u₂ = 0 := by simpa using hsupp.2
      simpa [hu₂] using hu
  have hface_prod : ∀ (τ σ : PointedCone ℝ V₁),
      τ.IsFaceOf σ ↔ PointedCone.IsFaceOf (τ.prod (⊥ : PointedCone ℝ V₂)) (σ.prod (⊥ : PointedCone ℝ V₂)) := by
    intro τ σ
    constructor
    · intro h
      refine ⟨fun p hp => ⟨h.le hp.1, hp.2⟩, ?_⟩
      intro x y a hx hy ha hxy
      have hx₂ : x.2 = 0 := by simpa using hx.2
      exact ⟨h.2 hx.1 hy.1 ha hxy.1, by simp [hx₂]⟩
    · intro h
      refine ⟨fun v hv => (h.le (show (v, (0 : V₂)) ∈ τ.prod (⊥ : PointedCone ℝ V₂) from
        ⟨hv, zero_mem _⟩)).1, ?_⟩
      intro x y a hx hy ha hxy
      exact (h.2 (x := (x, 0)) (y := (y, 0)) ⟨hx, zero_mem _⟩ ⟨hy, zero_mem _⟩ ha
        ⟨hxy, by simp⟩).1
  have hfactor_reg : ∀ σ' ∈ Φ₀.cones,
      TauCeti.Toric.IsRegularCone i₁ (PointedCone.map (LinearMap.fst ℝ V₁ V₂) σ') := by
    intro σ' hσ'
    let σ := PointedCone.map (LinearMap.fst ℝ V₁ V₂) σ'
    have hσ'_eq : σ' = σ.prod (⊥ : PointedCone ℝ V₂) := hcone_prod σ' hσ'
    have hreg : TauCeti.Toric.IsRegularCone (i₁.prodMap i₂) (σ.prod (⊥ : PointedCone ℝ V₂)) :=
      hσ'_eq ▸ (TauCeti.Toric.Fan.isRegular_iff.mp hΦ₀_reg) σ' hσ'
    have hσ_toric : TauCeti.Toric.IsToricCone i₁ σ := by
      have hrat : TauCeti.Toric.IsLatticeRational i₁ σ := by
        obtain ⟨S, hS⟩ := TauCeti.Toric.isLatticeRational_iff.mp hreg.rational
        rw [TauCeti.Toric.isLatticeRational_iff]
        refine ⟨S.image Prod.fst, ?_⟩
        apply le_antisymm
        · intro v hv
          have hv' : (v, (0 : V₂)) ∈ PointedCone.hull ℝ ((i₁.prodMap i₂) '' (S : Set (N₁ × N₂))) :=
            hS ▸ ⟨hv, zero_mem _⟩
          have hmap : v ∈ PointedCone.map (LinearMap.fst ℝ V₁ V₂)
              (PointedCone.hull ℝ ((i₁.prodMap i₂) '' (S : Set (N₁ × N₂)))) :=
            PointedCone.mem_map.mpr ⟨(v, 0), hv', rfl⟩
          have hmap_le : PointedCone.map (LinearMap.fst ℝ V₁ V₂)
              (PointedCone.hull ℝ ((i₁.prodMap i₂) '' (S : Set (N₁ × N₂)))) ≤
              PointedCone.hull ℝ (i₁ '' (S.image Prod.fst : Set N₁)) := by
            rintro u hu
            obtain ⟨w, hw, rfl⟩ := PointedCone.mem_map.mp hu
            have hle_comap : PointedCone.hull ℝ ((i₁.prodMap i₂) '' (S : Set (N₁ × N₂))) ≤
                (PointedCone.hull ℝ (i₁ '' (S.image Prod.fst : Set N₁))).comap
                  (LinearMap.fst ℝ V₁ V₂) := by
              rw [PointedCone.hull, Submodule.span_le]
              rintro _ ⟨⟨a, b⟩, hab, rfl⟩
              exact PointedCone.subset_hull ⟨a, Finset.mem_image_of_mem Prod.fst hab, rfl⟩
            exact hle_comap hw
          exact hmap_le hmap
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨n₁, hn₁, rfl⟩
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hn₁
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := hn₁
          have hmem : (i₁ a, i₂ b) ∈ σ.prod (⊥ : PointedCone ℝ V₂) :=
            hS.symm ▸ PointedCone.subset_hull ⟨(a, b), hab, rfl⟩
          exact hmem.1
      have hsal : (σ : ConvexCone ℝ V₁).Salient := by
        intro v hv hv0 hneg
        exact hreg.salient (v, 0) ⟨hv, zero_mem _⟩ (by simp [hv0]) ⟨hneg, by simp⟩
      exact { rational := hrat, salient := hsal }
    obtain ⟨n, b, r, hb⟩ := hreg.exists_basis
    have hsal_bot : ((⊥ : PointedCone ℝ V₂) : ConvexCone ℝ V₂).Salient :=
      (TauCeti.Toric.isToricCone_bot i₂).salient
    let rayInl : TauCeti.Toric.ToricRay σ → TauCeti.Toric.ToricRay (σ.prod (⊥ : PointedCone ℝ V₂)) :=
      TauCeti.Toric.ToricRay.prodInl hsal_bot
    have hrayInl_inj : Function.Injective rayInl := fun ρ₁ ρ₂ h => by
      have h2 := TauCeti.Toric.ToricRay.prodSplit_symm_inl hσ_toric.salient hsal_bot ρ₁
      have h3 := TauCeti.Toric.ToricRay.prodSplit_symm_inl hσ_toric.salient hsal_bot ρ₂
      let e := TauCeti.Toric.ToricRay.prodSplit hσ_toric.salient hsal_bot
      have heq : e.symm (Sum.inl ρ₁) = e.symm (Sum.inl ρ₂) := h2.trans (h.trans h3.symm)
      exact Sum.inl.inj (e.symm.injective heq)
    let r₁ : TauCeti.Toric.ToricRay σ ↪ Fin n := ⟨fun ρ => r (rayInl ρ), r.injective.comp hrayInl_inj⟩
    have hb_snd : ∀ ρ : TauCeti.Toric.ToricRay σ, (b (r₁ ρ)).2 = 0 := fun ρ => by
      have hprim := hb.isPrimitiveGenerator_apply (rayInl ρ)
      have hmem : (i₁.prodMap i₂) (b (r₁ ρ)) ∈ σ.prod (⊥ : PointedCone ℝ V₂) :=
        (rayInl ρ).val.isFaceOf.le hprim.mem
      have h0 : i₂ (b (r₁ ρ)).2 = 0 := by simpa using hmem.2
      exact hi₂.injective (h0.trans (map_zero i₂).symm)
    let v : TauCeti.Toric.ToricRay σ → N₁ := fun ρ => (b (r₁ ρ)).1
    have hv_eq : ∀ ρ, (v ρ, (0 : N₂)) = b (r₁ ρ) := fun ρ =>
      Prod.ext rfl (hb_snd ρ).symm
    have hv_prim : ∀ ρ : TauCeti.Toric.ToricRay σ, TauCeti.Toric.IsPrimitiveGenerator i₁ ρ (v ρ) := by
      intro ρ
      have hprim := hb.isPrimitiveGenerator_apply (rayInl ρ)
      rw [TauCeti.Toric.isPrimitiveGenerator_iff] at hprim ⊢
      refine ⟨?_, ?_⟩
      · have hmem : (i₁ (v ρ), i₂ (b (r₁ ρ)).2) ∈ (rayInl ρ).toPointedCone := hprim.1
        rw [TauCeti.Toric.ToricRay.toPointedCone_prodInl] at hmem
        exact hmem.1
      · rw [TauCeti.isPrimitive_def] at hprim ⊢
        obtain ⟨f, hf⟩ := hprim.2
        refine ⟨f.comp (LinearMap.inl ℤ N₁ N₂), ?_⟩
        change f (v ρ, 0) = 1
        rw [hv_eq ρ]
        exact hf
    -- Split `N₁ = M ⊕ L` where `M = span ℤ (range v)` and `L = {x : N₁ | (x, 0) ∈ span ℤ (b '' (range r₁)ᶜ)}`.
    let M : Submodule ℤ N₁ := Submodule.span ℤ (Set.range v)
    let L_prod : Submodule ℤ (N₁ × N₂) := Submodule.span ℤ (b '' (Set.range r₁)ᶜ)
    let L : Submodule ℤ N₁ := L_prod.comap (LinearMap.inl ℤ N₁ N₂)
    have hcompl : IsCompl M L := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      constructor
      · rw [eq_bot_iff]
        intro x ⟨hxM, hxL⟩
        have hx1 : (x, (0 : N₂)) ∈ Submodule.span ℤ (b '' Set.range r₁) := by
          have hmap : LinearMap.inl ℤ N₁ N₂ x ∈ Submodule.map (LinearMap.inl ℤ N₁ N₂) M :=
            Submodule.mem_map_of_mem hxM
          rw [Submodule.map_span] at hmap
          have hset : (LinearMap.inl ℤ N₁ N₂ : N₁ → N₁ × N₂) '' Set.range v = b '' Set.range r₁ := by
            ext p
            simp only [Set.mem_image, Set.mem_range, LinearMap.inl_apply]
            constructor
            · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩; exact ⟨r₁ ρ, ⟨ρ, rfl⟩, (hv_eq ρ).symm⟩
            · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩; exact ⟨v ρ, ⟨ρ, rfl⟩, hv_eq ρ⟩
          rw [hset] at hmap
          exact hmap
        have hx2 : (x, (0 : N₂)) ∈ L_prod := hxL
        have hzero_pair : (x, (0 : N₂)) = 0 := by
          apply b.repr.injective
          ext k
          by_cases hk : k ∈ Set.range r₁
          · have hsupp := (b.mem_span_image (s := (Set.range r₁)ᶜ) (m := (x, 0))).mp hx2
            have hnot : k ∉ (Set.range r₁)ᶜ := fun h => h hk
            have : k ∉ (b.repr (x, 0)).support := fun hmem => hnot (hsupp hmem)
            simpa using Finsupp.notMem_support_iff.mp this
          · have hsupp := (b.mem_span_image (s := Set.range r₁) (m := (x, 0))).mp hx1
            have : k ∉ (b.repr (x, 0)).support := fun hmem => hk (hsupp hmem)
            simpa using Finsupp.notMem_support_iff.mp this
        exact congrArg Prod.fst hzero_pair
      · rw [eq_top_iff]
        intro x _
        let u : N₁ × N₂ := ∑ k ∈ Finset.univ.filter (· ∈ Set.range r₁), b.repr (x, 0) k • b k
        let w : N₁ × N₂ := ∑ k ∈ Finset.univ.filter (· ∉ Set.range r₁), b.repr (x, 0) k • b k
        have huw : u + w = (x, (0 : N₂)) := by
          dsimp only [u, w]
          rw [Finset.sum_filter_add_sum_filter_not]
          exact b.sum_repr (x, 0)
        have hu_snd : u.2 = 0 := by
          dsimp only [u]
          rw [Prod.snd_sum]
          apply Finset.sum_eq_zero
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hk
          obtain ⟨ρ, rfl⟩ := hk
          simp [hb_snd ρ]
        have hu_mem : u.1 ∈ M := by
          dsimp only [u]
          rw [Prod.fst_sum]
          refine Submodule.sum_mem M fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range] at hk
          obtain ⟨ρ, rfl⟩ := hk
          exact Submodule.smul_mem M _ (Submodule.subset_span ⟨ρ, rfl⟩)
        have hw_snd : w.2 = 0 := by
          have := congrArg Prod.snd huw
          simp only [Prod.snd_add, hu_snd, zero_add] at this
          exact this
        have hw_mem : w.1 ∈ L := by
          change (w.1, (0 : N₂)) ∈ L_prod
          rw [← hw_snd, Prod.mk.eta]
          refine Submodule.sum_mem L_prod fun k hk => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Submodule.smul_mem L_prod _ (Submodule.subset_span ⟨k, hk, rfl⟩)
        have hx_eq : x = u.1 + w.1 := (congrArg Prod.fst huw).symm
        rw [hx_eq]
        exact Submodule.add_mem_sup hu_mem hw_mem
    have := hi₁.free
    have := hi₁.finite
    have : Module.Free ℤ L := Submodule.free_of_isPrincipalIdealRing L
    have : Module.Finite ℤ L := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    have : Finite (TauCeti.Toric.ToricRay σ) :=
      TauCeti.Toric.ToricRay.finite_of_fg hσ_toric.fg
    let : Fintype (TauCeti.Toric.ToricRay σ) :=
      Fintype.ofFinite (TauCeti.Toric.ToricRay σ)
    have hv_li : LinearIndependent ℤ v := by
      have hli_prod : LinearIndependent ℤ (fun ρ : TauCeti.Toric.ToricRay σ => (v ρ, (0 : N₂))) := by
        have heq : (fun ρ : TauCeti.Toric.ToricRay σ => (v ρ, (0 : N₂))) = b ∘ r₁ :=
          funext fun ρ => hv_eq ρ
        rw [heq]
        exact b.linearIndependent.comp r₁ r₁.injective
      rw [Fintype.linearIndependent_iff] at hli_prod ⊢
      intro g hg
      apply hli_prod g
      ext
      · simpa [Prod.fst_sum] using hg
      · simp [Prod.snd_sum]
    let bM : Module.Basis (TauCeti.Toric.ToricRay σ) ℤ M := Module.Basis.span hv_li
    let bL : Module.Basis (Fin (Module.finrank ℤ L)) ℤ L := Module.finBasis ℤ L
    let eML : (↥M × ↥L) ≃ₗ[ℤ] N₁ := Submodule.prodEquivOfIsCompl M L hcompl
    let eIdx : TauCeti.Toric.ToricRay σ ⊕ Fin (Module.finrank ℤ L) ≃
        Fin (Fintype.card (TauCeti.Toric.ToricRay σ) + Module.finrank ℤ L) :=
      (Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _)).trans finSumFinEquiv
    let b₁ : Module.Basis (Fin (Fintype.card (TauCeti.Toric.ToricRay σ) + Module.finrank ℤ L)) ℤ N₁ :=
      ((bM.prod bL).map eML).reindex eIdx
    let r_new : TauCeti.Toric.ToricRay σ ↪
        Fin (Fintype.card (TauCeti.Toric.ToricRay σ) + Module.finrank ℤ L) :=
      ⟨fun ρ => eIdx (Sum.inl ρ), eIdx.injective.comp Sum.inl_injective⟩
    refine ⟨hσ_toric, Fintype.card (TauCeti.Toric.ToricRay σ) + Module.finrank ℤ L, b₁, r_new,
      ⟨fun ρ => ?_⟩⟩
    have hb₁_apply : b₁ (r_new ρ) = v ρ := by
      simp only [b₁, r_new, Function.Embedding.coeFn_mk, Module.Basis.reindex_apply,
        Equiv.symm_apply_apply, Module.Basis.map_apply, Module.Basis.prod_apply,
        Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl, eML,
        Submodule.prodEquivOfIsCompl, bM]
      change (M.subtype.coprod L.subtype) (Module.Basis.span hv_li ρ, 0) = v ρ
      simp [Module.Basis.span_apply]
    rw [hb₁_apply]
    exact hv_prim ρ
  -- Assemble `Φ : TauCeti.Toric.Fan i₁`!
  let Φ : TauCeti.Toric.Fan i₁ :=
    { lattice := hi₁
      cones := (PointedCone.map (LinearMap.fst ℝ V₁ V₂)) '' Φ₀.cones
      finite_cones := Φ₀.finite_cones.image _
      isToricCone := by rintro _ ⟨σ', hσ', rfl⟩; exact (hfactor_reg σ' hσ').toIsToricCone
      mem_of_isFaceOf := by
        rintro _ τ ⟨σ', hσ', rfl⟩ hface
        have hτ_face : PointedCone.IsFaceOf (τ.prod (⊥ : PointedCone ℝ V₂)) σ' := by
          rw [hcone_prod σ' hσ']
          exact (hface_prod τ _).mp hface
        refine ⟨τ.prod (⊥ : PointedCone ℝ V₂), Φ₀.mem_of_isFaceOf hσ' hτ_face, ?_⟩
        ext v
        simp only [PointedCone.mem_map, Submodule.mem_prod, LinearMap.fst_apply, Submodule.mem_bot]
        exact ⟨fun ⟨⟨u, _⟩, ⟨hu, _⟩, h⟩ => h ▸ hu, fun hv => ⟨(v, 0), ⟨hv, rfl⟩, rfl⟩⟩
      inf_isFaceOf_left := by
        rintro _ _ ⟨σ'₁, hσ'₁, rfl⟩ ⟨σ'₂, hσ'₂, rfl⟩
        have hinf_prod : ((PointedCone.map (LinearMap.fst ℝ V₁ V₂) σ'₁ ⊓
            PointedCone.map (LinearMap.fst ℝ V₁ V₂) σ'₂).prod (⊥ : PointedCone ℝ V₂)) = σ'₁ ⊓ σ'₂ := by
          rw [hcone_prod σ'₁ hσ'₁, hcone_prod σ'₂ hσ'₂]
          ext ⟨v₁, v₂⟩
          simp [Submodule.mem_prod]
        rw [hface_prod, hinf_prod, ← hcone_prod σ'₁ hσ'₁]
        exact Φ₀.inf_isFaceOf_left hσ'₁ hσ'₂ }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · exact TauCeti.Toric.Fan.isRegular_iff.mpr (by rintro _ ⟨σ', hσ', rfl⟩; exact hfactor_reg σ' hσ')
  · ext v
    rw [Φ.mem_support]
    constructor
    · rintro ⟨_, ⟨σ', hσ', rfl⟩, hv'⟩
      have hmem : (v, (0 : V₂)) ∈ σ' := (hcone_prod σ' hσ') ▸ ⟨hv', zero_mem _⟩
      have hsupp : (v, (0 : V₂)) ∈ Φ₀.support := Φ₀.mem_support.mpr ⟨σ', hσ', hmem⟩
      rw [hΦ₀_supp] at hsupp
      exact hsupp.1
    · intro hv
      have hsupp : (v, (0 : V₂)) ∈ Φ₀.support := by
        rw [hΦ₀_supp]; exact ⟨hv, zero_mem _⟩
      obtain ⟨σ', hσ', hmem⟩ := Φ₀.mem_support.mp hsupp
      exact ⟨PointedCone.map (LinearMap.fst ℝ V₁ V₂) σ', ⟨σ', hσ', rfl⟩,
        PointedCone.mem_map.mpr ⟨(v, 0), hmem, rfl⟩⟩
  · apply TauCeti.Toric.Fan.ext
    ext σ'
    rw [TauCeti.Toric.Fan.mem_prod_cones]
    constructor
    · rintro ⟨_, ⟨τ', hτ', rfl⟩, τ₂, hτ₂, rfl⟩
      have hτ₂_bot : τ₂ = ⊥ := by
        have hle := ((TauCeti.Toric.Fan.mem_ofCone_cones hi₂ (TauCeti.Toric.isToricCone_bot i₂)).mp hτ₂).le
        exact le_bot_iff.mp hle
      rw [hτ₂_bot, ← hcone_prod τ' hτ']
      exact hτ'
    · intro hσ'
      exact ⟨PointedCone.map (LinearMap.fst ℝ V₁ V₂) σ', ⟨σ', hσ', rfl⟩, ⊥,
        (TauCeti.Toric.Fan.mem_ofCone_cones hi₂ (TauCeti.Toric.isToricCone_bot i₂)).mpr
          (PointedCone.IsFaceOf.refl _), hcone_prod σ' hσ'⟩


end HodgeAtoms.ChartLocalSubdivision

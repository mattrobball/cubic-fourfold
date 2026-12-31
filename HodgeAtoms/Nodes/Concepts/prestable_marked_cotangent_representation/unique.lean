module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along.api

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
import HodgeAtoms.Nodes.Concepts.marked_curve_infinitesimal_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.pullback_sections_bijective
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Sites.Big.Zariski
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.CategoryTheory.Yoneda
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Uniqueness of a line representing the marked cotangent bundle

Two `StackFiniteLocallyFreeModule` objects on `markedCurveStack n` that both satisfy
`IsPrestableMarkedCotangentRepresentation` have isomorphic big fppf carriers.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

section CarrierHelpers

/-- On affine test schemes, the restriction map of the big fppf carrier of a
`StackFiniteLocallyFreeModule` exhibits the target global sections as the base change
of the source global sections along the induced ring map. -/
private theorem stackFiniteLocallyFree_carrier_map_isBaseChange
    {X : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule X)
    {w z : X.toSchPseudofunctor.CoGrothendieck} (t : w ⟶ z)
    [IsAffine w.base] [IsAffine z.base] :
    letI : Algebra Γ(z.base, ⊤) Γ(w.base, ⊤) := (Scheme.Γ.map t.base.op).hom.toAlgebra
    letI : Module Γ(z.base, ⊤) (L.carrier.val.obj (op w)) :=
      Module.compHom (L.carrier.val.obj (op w)) (Scheme.Γ.map t.base.op).hom
    letI : IsScalarTower Γ(z.base, ⊤) Γ(w.base, ⊤) (L.carrier.val.obj (op w)) :=
      IsScalarTower.of_compHom _ _ _
    let φ : (L.carrier.val.obj (op z)) →ₗ[Γ(z.base, ⊤)] (L.carrier.val.obj (op w)) :=
      { toFun := fun s => L.carrier.val.map t.op s
        map_add' := fun s₁ s₂ => map_add (L.carrier.val.map t.op).hom s₁ s₂
        map_smul' := fun r s => (L.carrier.val.map t.op).hom.map_smul r s }
    IsBaseChange Γ(w.base, ⊤) φ := by
  let : Algebra Γ(z.base, ⊤) Γ(w.base, ⊤) := (Scheme.Γ.map t.base.op).hom.toAlgebra
  let : Module Γ(z.base, ⊤) (L.carrier.val.obj (op w)) :=
    Module.compHom (L.carrier.val.obj (op w)) (Scheme.Γ.map t.base.op).hom
  have : IsScalarTower Γ(z.base, ⊤) Γ(w.base, ⊤) (L.carrier.val.obj (op w)) :=
    IsScalarTower.of_compHom _ _ _
  let M : z.base.Modules := (L.pullback z).obj
  have : M.IsLocallyFree := (L.pullback z).property.1
  have : M.IsQuasicoherent := inferInstance
  let : Module Γ(z.base, ⊤) Γ((Scheme.Modules.pullback t.base).obj M, ⊤) :=
    Module.compHom Γ((Scheme.Modules.pullback t.base).obj M, ⊤) (algebraMap Γ(z.base, ⊤) Γ(w.base, ⊤))
  have : IsScalarTower Γ(z.base, ⊤) Γ(w.base, ⊤) Γ((Scheme.Modules.pullback t.base).obj M, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let hA : ∀ r : Γ(z.base, ⊤), algebraMap Γ(z.base, ⊤) Γ(w.base, ⊤) r =
      t.base.appLE ⊤ ⊤ le_top r := by
    intro r
    have h : t.base.app ⊤ = t.base.appLE ⊤ ⊤ le_top := (Scheme.Hom.appLE_eq_app t.base (U := ⊤)).symm
    exact congrArg (fun m => m.hom r) h
  let ψ : Γ(M, ⊤) →ₗ[Γ(z.base, ⊤)] Γ((Scheme.Modules.pullback t.base).obj M, ⊤) :=
    { toFun := t.base.pullbackSectionsLE M ⊤ ⊤ le_top
      map_add' := map_add _
      map_smul' := fun r s =>
        ((t.base.pullbackSectionsLE M ⊤ ⊤ le_top).map_smulₛₗ r s).trans
          (congrArg (· • _) (hA r).symm) }
  have hbc : IsBaseChange Γ(w.base, ⊤) ψ :=
    t.base.isBaseChange_pullbackSectionsLE M (isAffineOpen_top z.base) (isAffineOpen_top w.base)
      le_top hA ψ (fun _ => rfl)
  let hbij0 := bijective_pullbackSectionsLE_top (𝟙 z.base) M le_top
  let e0Lin : Γ(M, ⊤) →ₗ[Γ(z.base, ⊤)] Γ((Scheme.Modules.pullback (𝟙 z.base)).obj M, ⊤) :=
    { toFun := Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top
      map_add' := map_add _
      map_smul' := fun r s => by
        have h1 := (Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top).map_smulₛₗ r s
        have h2 : (Scheme.Hom.appLE (𝟙 z.base) ⊤ ⊤ le_top).hom r = r := by
          rw [Scheme.Hom.appLE_eq_id_of_eq_id rfl ⊤ le_top]
          rfl
        exact h1.trans (congrArg (· • _) h2) }
  let e0 : Γ(M, ⊤) ≃ₗ[Γ(z.base, ⊤)] Γ((Scheme.Modules.pullback (𝟙 z.base)).obj M, ⊤) :=
    LinearEquiv.ofBijective e0Lin hbij0
  let isoZHom := (L.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))
  let isoZInv := (L.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
  let isoWHom := (L.pullbackIso z).hom.app (op (Over.mk t))
  let isoWInv := (L.pullbackIso z).inv.app (op (Over.mk t))
  let eZ : Γ((Scheme.Modules.pullback (𝟙 z.base)).obj M, ⊤) ≃ₗ[Γ(z.base, ⊤)]
      L.carrier.val.obj (op z) :=
    { toFun := isoZInv.hom
      invFun := isoZHom.hom
      map_add' := isoZInv.hom.map_add
      map_smul' := isoZInv.hom.map_smul
      left_inv := fun s => congrArg (fun η => (η.app (op (Over.mk (𝟙 z)))).hom s)
        (L.pullbackIso z).inv_hom_id
      right_inv := fun s => congrArg (fun η => (η.app (op (Over.mk (𝟙 z)))).hom s)
        (L.pullbackIso z).hom_inv_id }
  let eW : Γ((Scheme.Modules.pullback t.base).obj M, ⊤) ≃ₗ[Γ(w.base, ⊤)]
      L.carrier.val.obj (op w) :=
    { toFun := isoWInv.hom
      invFun := isoWHom.hom
      map_add' := isoWInv.hom.map_add
      map_smul' := isoWInv.hom.map_smul
      left_inv := fun s => congrArg (fun η => (η.app (op (Over.mk t))).hom s)
        (L.pullbackIso z).inv_hom_id
      right_inv := fun s => congrArg (fun η => (η.app (op (Over.mk t))).hom s)
        (L.pullbackIso z).hom_inv_id }
  let e₁ : Γ(M, ⊤) ≃ₗ[Γ(z.base, ⊤)] L.carrier.val.obj (op z) := e0.trans eZ
  let φ : (L.carrier.val.obj (op z)) →ₗ[Γ(z.base, ⊤)] (L.carrier.val.obj (op w)) :=
    { toFun := fun s => L.carrier.val.map t.op s
      map_add' := fun s₁ s₂ => map_add (L.carrier.val.map t.op).hom s₁ s₂
      map_smul' := fun r s => (L.carrier.val.map t.op).hom.map_smul r s }
  have hcomm : φ.comp e₁.toLinearMap =
      (eW.toLinearMap.restrictScalars Γ(z.base, ⊤)).comp ψ := by
    ext s
    change (L.carrier.val.map t.op).hom
        (isoZInv.hom (Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top s)) =
      isoWInv.hom (t.base.pullbackSectionsLE M ⊤ ⊤ le_top s)
    let fOver : Over.mk t ⟶ Over.mk (𝟙 z) := Over.homMk t (Category.comp_id t)
    have hnat := (L.pullbackIso z).inv.naturality fOver.op
    have happ := congrArg (fun k => k.hom (Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top s)) hnat
    have hrestrict : M.bigPresheaf.map
        ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map fOver).op
        (Scheme.Hom.pullbackSectionsLE (𝟙 z.base) M ⊤ ⊤ le_top s) =
        t.base.pullbackSectionsLE M ⊤ ⊤ le_top s := by
      rw [Scheme.Modules.bigPresheaf_map_apply]
      exact Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE M _ ⊤ le_top le_top s
    exact happ.symm.trans (congrArg isoWInv.hom hrestrict)

  exact (IsBaseChange.iff_of_equiv_comm e₁ eW hcomm).mp hbc

theorem stackFiniteLocallyFree_affineBasis
    {X : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule X)
    {w z : X.toSchPseudofunctor.CoGrothendieck} (t : w ⟶ z)
    [IsAffine w.base] [IsAffine z.base] {σ : Type*}
    (b : Module.Basis σ Γ(z.base, ⊤) (L.carrier.val.obj (op z))) :
    ∃ c : Module.Basis σ Γ(w.base, ⊤) (L.carrier.val.obj (op w)),
      ∀ i, c i = L.carrier.val.map t.op (b i) := by
  let : Algebra Γ(z.base, ⊤) Γ(w.base, ⊤) := (Scheme.Γ.map t.base.op).hom.toAlgebra
  let : Module Γ(z.base, ⊤) (L.carrier.val.obj (op w)) :=
    Module.compHom (L.carrier.val.obj (op w)) (Scheme.Γ.map t.base.op).hom
  have : IsScalarTower Γ(z.base, ⊤) Γ(w.base, ⊤) (L.carrier.val.obj (op w)) :=
    IsScalarTower.of_compHom _ _ _
  have h := stackFiniteLocallyFree_carrier_map_isBaseChange L t
  exact ⟨IsBaseChange.basis b h, IsBaseChange.basis_apply b h⟩

/-- Extend a linear map uniquely to the carrier on an affine test over its base. -/
theorem markedLift_carrier_extend {X : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule X)
    {R A : CommRingCat.{u}} (f : R ⟶ A)
    (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
    (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
    (t : (⟨Spec A, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩)
    (ht : t.base = Spec.map f) (P : ModuleCat.{u} A) :
    let sections {B : CommRingCat.{u}} (z : X.toSchPseudofunctor.obj ⟨op (Spec B)⟩) :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso B).inv.hom).obj
        (L.carrier.val.obj (op ⟨Spec B, z⟩))
    ∀ b : sections y ⟶ (ModuleCat.restrictScalars f.hom).obj P,
      ∃! c : sections x ⟶ P, ∀ s : sections y, c (L.carrier.val.map t.op s) = b s := by
  intro sections b
  let w : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec A, x⟩
  let z : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, y⟩
  let : Algebra Γ(Spec R, ⊤) Γ(Spec A, ⊤) := (Scheme.Γ.map t.base.op).hom.toAlgebra
  let : Module Γ(Spec R, ⊤) (L.carrier.val.obj (op w)) :=
    Module.compHom (L.carrier.val.obj (op w)) (Scheme.Γ.map t.base.op).hom
  have : IsScalarTower Γ(Spec R, ⊤) Γ(Spec A, ⊤) (L.carrier.val.obj (op w)) :=
    IsScalarTower.of_compHom _ _ _
  let : Module Γ(Spec A, ⊤) P := Module.compHom P (Scheme.ΓSpecIso A).hom.hom
  let : Module Γ(Spec R, ⊤) P := Module.compHom P (algebraMap Γ(Spec R, ⊤) Γ(Spec A, ⊤))
  have : IsScalarTower Γ(Spec R, ⊤) Γ(Spec A, ⊤) P := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hbc := stackFiniteLocallyFree_carrier_map_isBaseChange L t
  have hsm {B : CommRingCat.{u}} (r : Γ(Spec B, ⊤)) :
      (Scheme.ΓSpecIso B).inv.hom ((Scheme.ΓSpecIso B).hom.hom r) = r :=
    congrArg (fun m => m.hom r) (Scheme.ΓSpecIso B).hom_inv_id
  let ψ : L.carrier.val.obj (op z) →ₗ[Γ(Spec R, ⊤)] P :=
    { toFun := fun s => b s
      map_add' := fun s u => b.hom.map_add s u
      map_smul' := fun r s => by
        have h := b.hom.map_smul ((Scheme.ΓSpecIso R).hom.hom r) s
        change b ((Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom r) • s) =
          f ((Scheme.ΓSpecIso R).hom.hom r) • (b s : P) at h
        rw [hsm] at h
        refine h.trans ?_
        have he : Scheme.Γ.map t.base.op ≫ (Scheme.ΓSpecIso A).hom = (Scheme.ΓSpecIso R).hom ≫ f := by
          rw [ht]
          exact Scheme.ΓSpecIso_naturality f
        exact congrArg (fun m => m.hom r • (b s : P)) he.symm }
  let l := hbc.lift ψ
  let c : sections x ⟶ P := ModuleCat.ofHom (X := sections x) (Y := P)
    { toFun := fun s => l s
      map_add' := fun s u => l.map_add s u
      map_smul' := fun a s => by
        refine (l.map_smul ((Scheme.ΓSpecIso A).inv.hom a) s).trans ?_
        exact congrArg (fun m => m.hom a • l s) (Scheme.ΓSpecIso A).inv_hom_id }
  have hc : ∀ s : sections y, c (L.carrier.val.map t.op s) = b s :=
    fun s => LinearMap.congr_fun (hbc.lift_comp ψ) s
  refine ⟨c, hc, fun d hd => ?_⟩
  let d' : L.carrier.val.obj (op w) →ₗ[Γ(Spec A, ⊤)] P :=
    { toFun := fun s => d s
      map_add' := fun s u => d.hom.map_add s u
      map_smul' := fun r s => by
        have h := d.hom.map_smul ((Scheme.ΓSpecIso A).hom.hom r) s
        change d ((Scheme.ΓSpecIso A).inv.hom ((Scheme.ΓSpecIso A).hom.hom r) • s) = _ at h
        rw [hsm] at h
        exact h }
  have he := hbc.algHom_ext d' l (fun s => (hd s).trans (hc s).symm)
  ext s
  exact LinearMap.congr_fun he s

/-- For a `StackFiniteLocallyFreeModule` and any object `z` of the big fppf site, the Zariski
sheaf condition holds along the lifted affine cover of `z.base`. -/
private theorem stackFiniteLocallyFree_isSheafFor_affineCover
    {X : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule X)
    (z : X.toSchPseudofunctor.CoGrothendieck) :
    let 𝒰 := z.base.affineCover
    let g (k : 𝒰.I₀) : Spec Γ(𝒰.X k, ⊤) ⟶ z.base := (𝒰.X k).isoSpec.inv ≫ 𝒰.f k
    Presieve.IsSheafFor
      ((L.pullback z).obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (Presieve.ofArrows (fun k => Over.mk (g k))
        (fun k => (Over.homMk (g k) (Category.comp_id _) :
          Over.mk (g k) ⟶ Over.mk (𝟙 z.base)))) := by
  intro 𝒰 g
  let M : z.base.Modules := (L.pullback z).obj
  let U (k : 𝒰.I₀) : z.base.Opens := (𝒰.f k).opensRange
  have hU : TopologicalSpace.IsOpenCover U := 𝒰.isOpenCover_opensRange
  have hsh := Scheme.Modules.isSheafFor_bigPresheaf_ofArrows_ι M (Over.mk (𝟙 z.base)) hU
  let e (k : 𝒰.I₀) : Over.mk (g k) ≅ Over.mk ((U k).ι ≫ 𝟙 z.base) :=
    Over.isoMk ((𝒰.X k).isoSpec.symm ≪≫ (𝒰.f k).isoOpensRange) (by
      simp [g, U])
  have harrows : (fun k => (Over.homMk (g k) (Category.comp_id _) :
      Over.mk (g k) ⟶ Over.mk (𝟙 z.base))) =
      (fun k => (e k).hom ≫
        (Over.homMk (U k).ι (by simp) : Over.mk ((U k).ι ≫ 𝟙 z.base) ⟶ Over.mk (𝟙 z.base))) := by
    funext k
    ext
    simp [e, g, U]
  rw [harrows]
  exact (Presieve.isSheafFor_ofArrows_comp_iff _ e).mpr hsh

/-- Two sections of a `StackFiniteLocallyFreeModule` over `z` agree if their restrictions to
all affine test objects `⟨Spec R, x⟩ ⟶ z` agree. -/
private theorem stackFiniteLocallyFree_carrier_ext_affine
    {X : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule X)
    (z : X.toSchPseudofunctor.CoGrothendieck) (s₁ s₂ : L.carrier.val.obj (op z))
    (h : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (t : (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z),
      L.carrier.val.map t.op s₁ = L.carrier.val.map t.op s₂) :
    s₁ = s₂ := by
  let 𝒰 := z.base.affineCover
  let g (k : 𝒰.I₀) : Spec Γ(𝒰.X k, ⊤) ⟶ z.base := (𝒰.X k).isoSpec.inv ≫ 𝒰.f k
  have hsh := (Presieve.isSheafFor_arrows_iff _ _).mp
    (stackFiniteLocallyFree_isSheafFor_affineCover L z)
  let isoZHom := (L.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))
  let isoZInv := (L.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
  let a₁ := isoZHom.hom s₁
  let a₂ := isoZHom.hom s₂
  have hcompat : Presieve.Arrows.Compatible
      ((L.pullback z).obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
      (fun k => (Over.homMk (g k) (Category.comp_id _) : Over.mk (g k) ⟶ Over.mk (𝟙 z.base)))
      (fun k => ((L.pullback z).obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        (Over.homMk (g k) (Category.comp_id _) : Over.mk (g k) ⟶ Over.mk (𝟙 z.base)).op a₁) := by
    intro i j W gi gj hcomp
    simp only [← Functor.map_comp_apply, ← op_comp, hcomp]
  obtain ⟨_, _, huniq⟩ := hsh _ hcompat
  have ha : a₁ = a₂ := by
    have h1 := huniq a₁ (fun _ => rfl)
    have h2 := huniq a₂ (fun k => by
      let xk : X.toSchPseudofunctor.obj ⟨op (Spec Γ(𝒰.X k, ⊤))⟩ :=
        (X.toSchPseudofunctor.map (g k).op.toLoc).toFunctor.obj z.fiber
      let tk : (⟨Spec Γ(𝒰.X k, ⊤), xk⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z := ⟨g k, 𝟙 _⟩
      let fOver : Over.mk tk ⟶ Over.mk (𝟙 z) := Over.homMk tk (Category.comp_id tk)
      have hnat := (L.pullbackIso z).hom.naturality fOver.op
      have e1 := congrArg (fun m => m.hom s₁) hnat
      have e2 := congrArg (fun m => m.hom s₂) hnat
      have htk := h Γ(𝒰.X k, ⊤) xk tk
      exact e2.symm.trans ((congrArg ((L.pullbackIso z).hom.app (op (Over.mk tk))).hom htk.symm).trans e1))
    exact h1.trans h2.symm
  have hinv := congrArg isoZInv.hom ha
  exact (congrArg (fun η => (η.app (op (Over.mk (𝟙 z)))).hom s₁) (L.pullbackIso z).hom_inv_id).symm.trans
    (hinv.trans (congrArg (fun η => (η.app (op (Over.mk (𝟙 z)))).hom s₂) (L.pullbackIso z).hom_inv_id))

/-- A natural family of linear maps on affine tests extends to a morphism of the big fppf carriers with the specified affine components. -/
theorem stackFiniteLocallyFree_carrier_map_of_affine {X : StackInGroupoids.{u}} :
    ∀ {M₁ M₂ : StackFiniteLocallyFreeModule X}
      (w : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
        M₂.carrier.val.obj (op ⟨Spec R, x⟩) ⟶ M₁.carrier.val.obj (op ⟨Spec R, x⟩))
      (_hw : ∀ {R A : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
        (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
        (t : (⟨Spec A, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩)
        (s : M₂.carrier.val.obj (op ⟨Spec R, y⟩)),
        w A x (M₂.carrier.val.map t.op s) = M₁.carrier.val.map t.op (w R y s)),
      ∃ φ : M₂.carrier ⟶ M₁.carrier,
        ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
          (s : M₂.carrier.val.obj (op ⟨Spec R, x⟩)),
          φ.val.app (op ⟨Spec R, x⟩) s = w R x s := by
  intro M₁ M₂ w hw
  have hexists : ∀ (z : X.toSchPseudofunctor.CoGrothendieck) (s : M₂.carrier.val.obj (op z)),
      ∃ y : M₁.carrier.val.obj (op z),
        ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
          (q : (⟨Spec R, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z),
          M₁.carrier.val.map q.op y = w R x (M₂.carrier.val.map q.op s) := by
    intro z s
    let 𝒰 := z.base.affineCover
    let g (k : 𝒰.I₀) : Spec Γ(𝒰.X k, ⊤) ⟶ z.base := (𝒰.X k).isoSpec.inv ≫ 𝒰.f k
    let xk (k : 𝒰.I₀) : X.toSchPseudofunctor.obj ⟨op (Spec Γ(𝒰.X k, ⊤))⟩ :=
      (X.toSchPseudofunctor.map (g k).op.toLoc).toFunctor.obj z.fiber
    let tk (k : 𝒰.I₀) : (⟨Spec Γ(𝒰.X k, ⊤), xk k⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z :=
      ⟨g k, 𝟙 _⟩
    let fam (k : 𝒰.I₀) : ((M₁.pullback z).obj.bigPresheaf.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat).obj (op (Over.mk (g k))) :=
      ((M₁.pullbackIso z).hom.app (op (Over.mk (tk k)))).hom
        (w Γ(𝒰.X k, ⊤) (xk k) (M₂.carrier.val.map (tk k).op s))
    have hcompat : Presieve.Arrows.Compatible
        ((M₁.pullback z).obj.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
        (fun k => (Over.homMk (g k) (Category.comp_id _) : Over.mk (g k) ⟶ Over.mk (𝟙 z.base)))
        fam := by
      intro i j W pi pj _
      let xW : X.toSchPseudofunctor.obj ⟨op W.left⟩ :=
        (X.toSchPseudofunctor.map W.hom.op.toLoc).toFunctor.obj z.fiber
      let tW : (⟨W.left, xW⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z := ⟨W.hom, 𝟙 _⟩
      have hp_i : pi.left ≫ g i = W.hom := Over.w pi
      have hp_j : pj.left ≫ g j = W.hom := Over.w pj
      obtain ⟨bi, hbi_base, hbi_comp⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor
        X.isGroupoid tW (tk i) pi.left hp_i
      obtain ⟨bj, hbj_base, hbj_comp⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor
        X.isGroupoid tW (tk j) pj.left hp_j
      let isoWHom := (M₁.pullbackIso z).hom.app (op (Over.mk tW))
      let s_i : M₁.carrier.val.obj (op ⟨W.left, xW⟩) :=
        M₁.carrier.val.map bi.op (w Γ(𝒰.X i, ⊤) (xk i) (M₂.carrier.val.map (tk i).op s))
      let s_j : M₁.carrier.val.obj (op ⟨W.left, xW⟩) :=
        M₁.carrier.val.map bj.op (w Γ(𝒰.X j, ⊤) (xk j) (M₂.carrier.val.map (tk j).op s))
      have hsi_eq : s_i = s_j := by
        apply stackFiniteLocallyFree_carrier_ext_affine M₁ ⟨W.left, xW⟩
        intro R x q
        have h1 : M₁.carrier.val.map q.op s_i =
            w R x (M₂.carrier.val.map (q ≫ tW).op s) := by
          dsimp only [s_i]
          rw [← PresheafOfModules.map_comp_apply, ← op_comp, ← hw x (xk i) (q ≫ bi),
            ← PresheafOfModules.map_comp_apply, ← op_comp, Category.assoc, hbi_comp]
        have h2 : M₁.carrier.val.map q.op s_j =
            w R x (M₂.carrier.val.map (q ≫ tW).op s) := by
          dsimp only [s_j]
          rw [← PresheafOfModules.map_comp_apply, ← op_comp, ← hw x (xk j) (q ≫ bj),
            ← PresheafOfModules.map_comp_apply, ← op_comp, Category.assoc, hbj_comp]
        exact h1.trans h2.symm
      let f_i : Over.mk tW ⟶ Over.mk (tk i) := Over.homMk bi hbi_comp
      let f_j : Over.mk tW ⟶ Over.mk (tk j) := Over.homMk bj hbj_comp
      have hfi : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map f_i =
          pi := by
        ext; exact hbi_base
      have hfj : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map f_j =
          pj := by
        ext; exact hbj_base
      have hnat_i := congrArg
        (fun m => m.hom (w Γ(𝒰.X i, ⊤) (xk i) (M₂.carrier.val.map (tk i).op s)))
        ((M₁.pullbackIso z).hom.naturality f_i.op)
      have hnat_j := congrArg
        (fun m => m.hom (w Γ(𝒰.X j, ⊤) (xk j) (M₂.carrier.val.map (tk j).op s)))
        ((M₁.pullbackIso z).hom.naturality f_j.op)
      rw [← hfi, ← hfj]
      exact hnat_i.symm.trans ((congrArg isoWHom.hom hsi_eq).trans hnat_j)
    have hsh := (Presieve.isSheafFor_arrows_iff _ _).mp
      (stackFiniteLocallyFree_isSheafFor_affineCover M₁ z)
    obtain ⟨t0, ht0, _⟩ := hsh fam hcompat
    let isoZInv := (M₁.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
    let y : M₁.carrier.val.obj (op z) := isoZInv.hom t0
    refine ⟨y, ?_⟩
    have hy_tk : ∀ k : 𝒰.I₀,
        M₁.carrier.val.map (tk k).op y =
          w Γ(𝒰.X k, ⊤) (xk k) (M₂.carrier.val.map (tk k).op s) := by
      intro k
      let fOver : Over.mk (tk k) ⟶ Over.mk (𝟙 z) := Over.homMk (tk k) (Category.comp_id _)
      have hnat := congrArg (fun m => m.hom t0) ((M₁.pullbackIso z).inv.naturality fOver.op)
      have hstep : M₁.carrier.val.map (tk k).op y =
          ((M₁.pullbackIso z).inv.app (op (Over.mk (tk k)))).hom (fam k) :=
        hnat.symm.trans (congrArg ((M₁.pullbackIso z).inv.app (op (Over.mk (tk k)))).hom (ht0 k))
      have hcancel : ((M₁.pullbackIso z).inv.app (op (Over.mk (tk k)))).hom (fam k) =
          w Γ(𝒰.X k, ⊤) (xk k) (M₂.carrier.val.map (tk k).op s) :=
        congrArg (fun η => (η.app (op (Over.mk (tk k)))).hom
          (w Γ(𝒰.X k, ⊤) (xk k) (M₂.carrier.val.map (tk k).op s))) (M₁.pullbackIso z).hom_inv_id
      exact hstep.trans hcancel
    intro R x q
    let zq : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
    let Mq := (M₁.pullback zq).obj
    have hV_ex : ∀ p : Spec R, ∃ (k : 𝒰.I₀) (V : (Spec R).Opens),
        IsAffineOpen V ∧ p ∈ V ∧ V ≤ q.base ⁻¹ᵁ (𝒰.f k).opensRange := by
      intro p
      obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp
        (by rw [𝒰.iSup_opensRange]; exact Set.mem_univ (q.base p))
      obtain ⟨V, hVaff, hpV, hVsub⟩ := exists_isAffineOpen_mem_and_subset
        (U := q.base ⁻¹ᵁ (𝒰.f k).opensRange) hk
      exact ⟨k, V, hVaff, hpV, hVsub⟩
    choose kOf VOf hVaff hpV hVsub using hV_ex
    have hVcov : TopologicalSpace.IsOpenCover VOf :=
      TopologicalSpace.IsOpenCover.mk (top_le_iff.mp fun p _ =>
        TopologicalSpace.Opens.mem_iSup.mpr ⟨p, hpV p⟩)
    have hshq := (Presieve.isSheafFor_arrows_iff _ _).mp
      (Scheme.Modules.isSheafFor_bigPresheaf_ofArrows_ι Mq (Over.mk (𝟙 (Spec R))) hVcov)
    let isoZqHom := (M₁.pullbackIso zq).hom.app (op (Over.mk (𝟙 zq)))
    let isoZqInv := (M₁.pullbackIso zq).inv.app (op (Over.mk (𝟙 zq)))
    let lhs := M₁.carrier.val.map q.op y
    let rhs := w R x (M₂.carrier.val.map q.op s)
    have heq_img : isoZqHom.hom lhs = isoZqHom.hom rhs := by
      have hcomp_q : Presieve.Arrows.Compatible
          (Mq.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
          (fun p => (Over.homMk (VOf p).ι (by simp) :
            Over.mk ((VOf p).ι ≫ 𝟙 (Spec R)) ⟶ Over.mk (𝟙 (Spec R))))
          (fun p => (Mq.bigPresheaf.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
            (Over.homMk (VOf p).ι (by simp) :
              Over.mk ((VOf p).ι ≫ 𝟙 (Spec R)) ⟶ Over.mk (𝟙 (Spec R))).op
            (isoZqHom.hom lhs)) := by
        intro i j W gi gj hcomp
        simp only [← Functor.map_comp_apply, ← op_comp, hcomp]
      obtain ⟨_, _, huniq⟩ := hshq _ hcomp_q
      refine (huniq (isoZqHom.hom lhs) (fun _ => rfl)).trans
        (huniq (isoZqHom.hom rhs) (fun p => ?_)).symm
      let : IsAffine (VOf p).toScheme := hVaff p
      let eV : (VOf p).toScheme ≅ Spec Γ((VOf p).toScheme, ⊤) := (VOf p).toScheme.isoSpec
      let fV : Spec Γ((VOf p).toScheme, ⊤) ⟶ Spec R := eV.inv ≫ (VOf p).ι
      let xV : X.toSchPseudofunctor.obj ⟨op (Spec Γ((VOf p).toScheme, ⊤))⟩ :=
        (X.toSchPseudofunctor.map fV.op.toLoc).toFunctor.obj x
      let tV : (⟨Spec Γ((VOf p).toScheme, ⊤), xV⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ zq :=
        ⟨fV, 𝟙 _⟩
      have hrange : Set.range (fV ≫ q.base) ⊆ Set.range (g (kOf p)) := by
        rintro _ ⟨a, rfl⟩
        have hmem : (fV ≫ q.base) a ∈ (𝒰.f (kOf p)).opensRange := hVsub p (eV.inv a).2
        obtain ⟨b, hb⟩ := hmem
        exact ⟨(𝒰.X (kOf p)).isoSpec.hom b, by
          change ((𝒰.X (kOf p)).isoSpec.inv ≫ 𝒰.f (kOf p)) ((𝒰.X (kOf p)).isoSpec.hom b) = _
          have hinv : (𝒰.X (kOf p)).isoSpec.inv ((𝒰.X (kOf p)).isoSpec.hom b) = b := by
            change ((𝒰.X (kOf p)).isoSpec.hom ≫ (𝒰.X (kOf p)).isoSpec.inv) b = b
            simp
          simpa only [Scheme.Hom.comp_apply, hinv] using hb⟩
      have : IsOpenImmersion (g (kOf p)) := by
        dsimp only [g]
        infer_instance
      let liftBase : Spec Γ((VOf p).toScheme, ⊤) ⟶ Spec Γ(𝒰.X (kOf p), ⊤) :=
        IsOpenImmersion.lift (g (kOf p)) (fV ≫ q.base) hrange
      have hlift_fac : liftBase ≫ g (kOf p) = fV ≫ q.base :=
        IsOpenImmersion.lift_fac (g (kOf p)) (fV ≫ q.base) hrange
      obtain ⟨bV, _, hbV_comp⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor
        X.isGroupoid (tV ≫ q) (tk (kOf p)) liftBase hlift_fac
      have hagree : M₁.carrier.val.map tV.op lhs = M₁.carrier.val.map tV.op rhs := by
        dsimp only [lhs, rhs]
        rw [← PresheafOfModules.map_comp_apply, ← op_comp, ← hbV_comp,
          op_comp, PresheafOfModules.map_comp_apply, hy_tk (kOf p),
          ← hw xV (xk (kOf p)) bV, ← PresheafOfModules.map_comp_apply, ← op_comp, hbV_comp,
          op_comp, PresheafOfModules.map_comp_apply, hw xV x tV]
      let fOverV : Over.mk tV ⟶ Over.mk (𝟙 zq) := Over.homMk tV (Category.comp_id tV)
      have hnat_l := congrArg (fun m => m.hom lhs) ((M₁.pullbackIso zq).hom.naturality fOverV.op)
      have hnat_r := congrArg (fun m => m.hom rhs) ((M₁.pullbackIso zq).hom.naturality fOverV.op)
      have hbig_eq : Mq.bigPresheaf.map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map fOverV).op
          (isoZqHom.hom rhs) =
          Mq.bigPresheaf.map
          ((Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map fOverV).op
          (isoZqHom.hom lhs) :=
        hnat_r.symm.trans
          ((congrArg ((M₁.pullbackIso zq).hom.app (op (Over.mk tV))).hom hagree.symm).trans hnat_l)
      let isoOver : Over.mk fV ≅ Over.mk ((VOf p).ι ≫ 𝟙 (Spec R)) :=
        Over.isoMk eV.symm (by simp [fV])
      let ιOver : Over.mk ((VOf p).ι ≫ 𝟙 (Spec R)) ⟶ Over.mk (𝟙 (Spec R)) :=
        Over.homMk (VOf p).ι (by simp)
      have hfac : (Over.post (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).map fOverV =
          isoOver.hom ≫ ιOver := by
        ext; simp [isoOver, ιOver, fOverV, tV, fV]
      rw [hfac, op_comp] at hbig_eq
      have hsplit : Mq.bigPresheaf.map isoOver.hom.op (Mq.bigPresheaf.map ιOver.op (isoZqHom.hom rhs)) =
          Mq.bigPresheaf.map isoOver.hom.op (Mq.bigPresheaf.map ιOver.op (isoZqHom.hom lhs)) := by
        rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
        exact hbig_eq
      have hinv := congrArg (Mq.bigPresheaf.map isoOver.inv.op) hsplit
      have hcancel : ∀ a : Mq.bigPresheaf.obj (op (Over.mk ((VOf p).ι ≫ 𝟙 (Spec R)))),
          Mq.bigPresheaf.map isoOver.inv.op (Mq.bigPresheaf.map isoOver.hom.op a) = a := by
        intro a
        rw [← PresheafOfModules.map_comp_apply, ← op_comp, isoOver.inv_hom_id, op_id]
        exact congrArg (fun m => m.hom a) (Mq.bigPresheaf.map_id (op (Over.mk ((VOf p).ι ≫ 𝟙 (Spec R)))))
      rw [hcancel, hcancel] at hinv
      exact hinv
    exact (congrArg (fun η => (η.app (op (Over.mk (𝟙 zq)))).hom lhs) (M₁.pullbackIso zq).hom_inv_id).symm.trans
      ((congrArg isoZqInv.hom heq_img).trans
        (congrArg (fun η => (η.app (op (Over.mk (𝟙 zq)))).hom rhs) (M₁.pullbackIso zq).hom_inv_id))
  choose fMap hfMap using hexists
  let φPre : M₂.carrier.val ⟶ M₁.carrier.val :=
    { app := fun z => ModuleCat.ofHom
        { toFun := fMap z.unop
          map_add' := fun s₁ s₂ => by
            apply stackFiniteLocallyFree_carrier_ext_affine M₁ z.unop
            intro R x q
            rw [hfMap, map_add (M₁.carrier.val.map q.op).hom, hfMap, hfMap,
              map_add (M₂.carrier.val.map q.op).hom, map_add (w R x).hom]
          map_smul' := fun r s => by
            apply stackFiniteLocallyFree_carrier_ext_affine M₁ z.unop
            intro R x q
            have h1 := (M₁.carrier.val.map q.op).hom.map_smul r (fMap z.unop s)
            have h2 := (M₂.carrier.val.map q.op).hom.map_smul r s
            have h3 := (w R x).hom.map_smul
              ((TauCeti.SheafOfModules.ringCatSheaf
                (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.map q.op r)
              (M₂.carrier.val.map q.op s)
            change (M₁.carrier.val.map q.op).hom (fMap z.unop (r • s)) =
              (M₁.carrier.val.map q.op).hom (r • fMap z.unop s)
            rw [hfMap, h2]
            exact (h3.trans (congrArg _ (hfMap z.unop s R x q).symm)).trans h1.symm }
      naturality := fun {z₁ z₂} g => by
        ext s
        apply stackFiniteLocallyFree_carrier_ext_affine M₁ z₂.unop
        intro R x q
        change (M₁.carrier.val.map q.op).hom (fMap z₂.unop (M₂.carrier.val.map g s)) =
          (M₁.carrier.val.map q.op).hom (M₁.carrier.val.map g (fMap z₁.unop s))
        rw [hfMap z₂.unop (M₂.carrier.val.map g s) R x q,
          ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
        have hcomp : g ≫ q.op = (q ≫ g.unop).op := rfl
        rw [hcomp, hfMap z₁.unop s R x (q ≫ g.unop)] }
  refine ⟨(⟨φPre⟩ : M₂.carrier ⟶ M₁.carrier), fun R x s => ?_⟩
  let zx : X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
  have h1 := hfMap zx s R x (𝟙 zx)
  have hid1 : M₁.carrier.val.map (𝟙 zx).op (fMap zx s) = fMap zx s := by
    rw [op_id]
    exact congrArg (fun m => m.hom (fMap zx s)) (M₁.carrier.val.map_id (op zx))
  have hid2 : M₂.carrier.val.map (𝟙 zx).op s = s := by
    rw [op_id]
    exact congrArg (fun m => m.hom s) (M₂.carrier.val.map_id (op zx))
  exact hid1.symm.trans (h1.trans (congrArg (w R x) hid2))

/-- A natural family of isomorphisms on affine test objects `⟨Spec R, x⟩` between the big fppf
carriers of two `StackFiniteLocallyFreeModule` objects glues to an isomorphism of
sheaves of modules on the whole big fppf site. -/
private theorem stackFiniteLocallyFree_carrier_iso_of_affine
    {X : StackInGroupoids.{u}} {L₁ L₂ : StackFiniteLocallyFreeModule X}
    (u : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      L₂.carrier.val.obj (op ⟨Spec R, x⟩) ≅ L₁.carrier.val.obj (op ⟨Spec R, x⟩))
    (hu : ∀ {R A : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
      (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (t : (⟨Spec A, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩)
      (s : L₂.carrier.val.obj (op ⟨Spec R, y⟩)),
      (u A x).hom (L₂.carrier.val.map t.op s) = L₁.carrier.val.map t.op ((u R y).hom s)) :
    Nonempty (L₂.carrier ≅ L₁.carrier) := by
  have hu_inv : ∀ {R A : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
      (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (t : (⟨Spec A, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩)
      (s : L₁.carrier.val.obj (op ⟨Spec R, y⟩)),
      (u A x).inv (L₁.carrier.val.map t.op s) = L₂.carrier.val.map t.op ((u R y).inv s) := by
    intro R A x y t s
    have h1 := hu x y t ((u R y).inv s)
    have h2 : (u R y).hom ((u R y).inv s) = s :=
      congrArg (fun m : L₁.carrier.val.obj (op ⟨Spec R, y⟩) ⟶ L₁.carrier.val.obj (op ⟨Spec R, y⟩) =>
        m.hom s) (u R y).inv_hom_id
    rw [h2] at h1
    have h3 := congrArg (u A x).inv h1
    have h4 : (u A x).inv ((u A x).hom (L₂.carrier.val.map t.op ((u R y).inv s))) =
        L₂.carrier.val.map t.op ((u R y).inv s) :=
      congrArg (fun m : L₂.carrier.val.obj (op ⟨Spec A, x⟩) ⟶ L₂.carrier.val.obj (op ⟨Spec A, x⟩) =>
        m.hom (L₂.carrier.val.map t.op ((u R y).inv s))) (u A x).hom_inv_id
    exact h3.symm.trans h4
  obtain ⟨φ, hφ⟩ := stackFiniteLocallyFree_carrier_map_of_affine (M₁ := L₁) (M₂ := L₂)
    (fun R x => (u R x).hom) hu
  obtain ⟨ψ, hψ⟩ := stackFiniteLocallyFree_carrier_map_of_affine (M₁ := L₂) (M₂ := L₁)
    (fun R x => (u R x).inv) hu_inv
  refine ⟨⟨φ, ψ, ?_, ?_⟩⟩
  · apply SheafOfModules.hom_ext
    ext z s
    apply stackFiniteLocallyFree_carrier_ext_affine L₂ z.unop
    intro R x q
    have hn1 : (φ.val.app (op ⟨Spec R, x⟩)).hom ((L₂.carrier.val.map q.op).hom s) =
        (L₁.carrier.val.map q.op).hom ((φ.val.app z).hom s) :=
      congrArg (fun m => m.hom s) (φ.val.naturality q.op)
    have hn2 : (ψ.val.app (op ⟨Spec R, x⟩)).hom ((L₁.carrier.val.map q.op).hom ((φ.val.app z).hom s)) =
        (L₂.carrier.val.map q.op).hom ((ψ.val.app z).hom ((φ.val.app z).hom s)) :=
      congrArg (fun m => m.hom ((φ.val.app z).hom s)) (ψ.val.naturality q.op)
    calc (L₂.carrier.val.map q.op).hom ((ψ.val.app z).hom ((φ.val.app z).hom s))
        = (ψ.val.app (op ⟨Spec R, x⟩)).hom ((L₁.carrier.val.map q.op).hom ((φ.val.app z).hom s)) :=
          hn2.symm
      _ = (ψ.val.app (op ⟨Spec R, x⟩)).hom ((φ.val.app (op ⟨Spec R, x⟩)).hom ((L₂.carrier.val.map q.op).hom s)) :=
          congrArg (ψ.val.app (op ⟨Spec R, x⟩)).hom hn1.symm
      _ = (u R x).inv ((u R x).hom (L₂.carrier.val.map q.op s)) := by rw [hφ, hψ]
      _ = L₂.carrier.val.map q.op s :=
          congrArg (fun m : L₂.carrier.val.obj (op ⟨Spec R, x⟩) ⟶ L₂.carrier.val.obj (op ⟨Spec R, x⟩) =>
            m.hom (L₂.carrier.val.map q.op s)) (u R x).hom_inv_id
  · apply SheafOfModules.hom_ext
    ext z s
    apply stackFiniteLocallyFree_carrier_ext_affine L₁ z.unop
    intro R x q
    have hn1 : (ψ.val.app (op ⟨Spec R, x⟩)).hom ((L₁.carrier.val.map q.op).hom s) =
        (L₂.carrier.val.map q.op).hom ((ψ.val.app z).hom s) :=
      congrArg (fun m => m.hom s) (ψ.val.naturality q.op)
    have hn2 : (φ.val.app (op ⟨Spec R, x⟩)).hom ((L₂.carrier.val.map q.op).hom ((ψ.val.app z).hom s)) =
        (L₁.carrier.val.map q.op).hom ((φ.val.app z).hom ((ψ.val.app z).hom s)) :=
      congrArg (fun m => m.hom ((ψ.val.app z).hom s)) (φ.val.naturality q.op)
    calc (L₁.carrier.val.map q.op).hom ((φ.val.app z).hom ((ψ.val.app z).hom s))
        = (φ.val.app (op ⟨Spec R, x⟩)).hom ((L₂.carrier.val.map q.op).hom ((ψ.val.app z).hom s)) :=
          hn2.symm
      _ = (φ.val.app (op ⟨Spec R, x⟩)).hom ((ψ.val.app (op ⟨Spec R, x⟩)).hom ((L₁.carrier.val.map q.op).hom s)) :=
          congrArg (φ.val.app (op ⟨Spec R, x⟩)).hom hn1.symm
      _ = (u R x).hom ((u R x).inv (L₁.carrier.val.map q.op s)) := by rw [hψ, hφ]
      _ = L₁.carrier.val.map q.op s :=
          congrArg (fun m : L₁.carrier.val.obj (op ⟨Spec R, x⟩) ⟶ L₁.carrier.val.obj (op ⟨Spec R, x⟩) =>
            m.hom (L₁.carrier.val.map q.op s)) (u R x).inv_hom_id

end CarrierHelpers

section Uniqueness

variable {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)

set_option quotPrecheck false in
local notation "Curves" => (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)

/-- On infinitesimal relative lifts of a marking, the map `arrow` induced by any morphism of
affine test families in `markedCurveStack n` is injective. -/
private theorem markedCurveInfinitesimalLifts_arrow_injective
    {R A : CommRingCat.{u}} (x : Family n (Spec A)) (y : Family n (Spec R))
    (t : (⟨Spec A, x⟩ : (markedCurveStack n).CoGrothendieck) ⟶ ⟨Spec R, y⟩)
    (P : ModuleCat.{u} A)
    (v₁ v₂ : markedCurveInfinitesimalLifts (familyOf x) i P)
    (hEq :
      letI : Module (MulOpposite A) P :=
        Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
      letI : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
      ((familyHom t.fiber).left.hom ≫
        pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app
          (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) v₁.val =
      ((familyHom t.fiber).left.hom ≫
        pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app
          (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) v₂.val) :
    v₁ = v₂ := by
  let : Module (MulOpposite A) P :=
    Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
  let : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
  let T := Spec (CommRingCat.of (TrivSqZeroExt A P))
  let w₁ := (familyHom t.fiber).left.hom.app (op T) v₁.val
  let w₂ := (familyHom t.fiber).left.hom.app (op T) v₂.val
  have hfst : (pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₁ =
      (pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₂ :=
    hEq
  have hw_over : (familyHom t.fiber).left.hom ≫
      pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom =
      (familyOf x).space.hom.hom :=
    congrArg (·.hom) (Over.w (familyHom t.fiber))
  have hsnd : (pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₁ =
      (pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₂ := by
    have h1 : (pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₁ =
        (familyOf x).space.hom.hom.app (op T) v₁.val :=
      congrArg (fun m => m.app (op T) v₁.val) hw_over
    have h2 : (pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₂ =
        (familyOf x).space.hom.hom.app (op T) v₂.val :=
      congrArg (fun m => m.app (op T) v₂.val) hw_over
    exact h1.trans (v₁.2.1.trans (v₂.2.1.symm.trans h2.symm))
  have hw : w₁ = w₂ := by
    apply yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply yonedaEquiv.injective
      have h1 : yonedaEquiv (yonedaEquiv.symm w₁ ≫
          pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom) =
          (pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₁ :=
        (yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply yonedaEquiv w₁))
      have h2 : yonedaEquiv (yonedaEquiv.symm w₂ ≫
          pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom) =
          (pullback.fst (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₂ :=
        (yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply yonedaEquiv w₂))
      exact h1.trans (hfst.trans h2.symm)
    · apply yonedaEquiv.injective
      have h1 : yonedaEquiv (yonedaEquiv.symm w₁ ≫
          pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom) =
          (pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₁ :=
        (yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply yonedaEquiv w₁))
      have h2 : yonedaEquiv (yonedaEquiv.symm w₂ ≫
          pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom) =
          (pullback.snd (familyOf y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom).app (op T) w₂ :=
        (yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply yonedaEquiv w₂))
      exact h1.trans (hsnd.trans h2.symm)
  let invHom := ((ShrinkHoms.inverse _).map t.fiber).hom.iso.inv.1.left.hom
  have hcomp_id : (familyHom t.fiber).left.hom ≫ invHom = 𝟙 _ :=
    congrArg (fun k => k.1.left.hom) ((ShrinkHoms.inverse _).map t.fiber).hom.iso.hom_inv_id
  have hv : v₁.val = v₂.val := by
    have h1 := congrArg (invHom.app (op T)) hw
    have hl : invHom.app (op T) w₁ = v₁.val :=
      congrArg (fun m => m.app (op T) v₁.val) hcomp_id
    have hr : invHom.app (op T) w₂ = v₂.val :=
      congrArg (fun m => m.app (op T) v₂.val) hcomp_id
    exact hl.symm.trans (h1.trans hr)
  exact Subtype.ext hv

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- A marked cotangent representation along a family may be chosen to reflect as well as preserve compatibility with arbitrary affine split square-zero base change. -/
theorem markedLift_arrow_iff {X : StackInGroupoids.{u}}
    (b : X.toSchPseudofunctor ⟶ markedCurveStack n)
    {L : StackFiniteLocallyFreeModule X}
    (h : IsMarkedCotangentRepresentationAlong i b L) :
      let obj {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
          X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
      let sections {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{u} R :=
        (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
        Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
      letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
      ∃ e : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (N : ModuleCat.{u} R),
            (sections x ⟶ N) ≃ markedCurveInfinitesimalLifts (familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj x)) i N,
          ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩) (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
            (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
            (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
            (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
            (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
            ∀ (ω : sections y ⟶ N) (ω' : sections x ⟶ P),
              (∀ a, ω' (L.carrier.val.map t.op a) = (g (TrivSqZeroExt.inr (ω a))).snd) ↔
              let arrow := (familyHom ((Pseudofunctor.CoGrothendieck.map b).map t).fiber).left.hom ≫
                pullback.fst (familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
              arrow.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) (e A x P ω').val =
                (familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj y)).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op (e R y N ω).val := by
  intro obj sections
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  obtain ⟨e, he⟩ := (isMarkedCotangentRepresentationAlong_iff i b).mp h
  refine ⟨e, ?_⟩
  intro R A f x y t ht N P g hl hr ω ω'
  refine ⟨he f x y t ht N P g hl hr ω ω', ?_⟩
  intro hw
  let linear : sections y ⟶ (ModuleCat.restrictScalars f.hom).obj P :=
    ModuleCat.ofHom (X := sections y) (Y := (ModuleCat.restrictScalars f.hom).obj P)
      { toFun := fun a => (g (TrivSqZeroExt.inr (ω a))).snd
        map_add' := fun a b => by
          change (g (TrivSqZeroExt.inr (ω (a + b)))).snd = _
          rw [map_add ω.hom, TrivSqZeroExt.inr_add, map_add, TrivSqZeroExt.snd_add]
        map_smul' := fun r a => by
          change (g (TrivSqZeroExt.inr (ω (r • a)))).snd =
            f r • (g (TrivSqZeroExt.inr (ω a))).snd
          have he : g (TrivSqZeroExt.inr (ω a)) =
              TrivSqZeroExt.inr (g (TrivSqZeroExt.inr (ω a))).snd :=
            TrivSqZeroExt.ext (hr _) rfl
          rw [map_smul ω.hom, ← TrivSqZeroExt.inl_mul_inr, map_mul, hl]
          conv_lhs => rw [he, TrivSqZeroExt.inl_mul_inr]
          rfl }
  obtain ⟨c,hc,-⟩ := markedLift_carrier_extend L f x y t ht P linear
  have hc' := he f x y t ht N P g hl hr ω c hc
  have eq : ω' = c := by
    apply (e A x P).injective
    apply markedCurveInfinitesimalLifts_arrow_injective i _ _
      ((Pseudofunctor.CoGrothendieck.map b).map t) P
    exact hw.trans hc'.symm
  subst ω'
  exact hc

open scoped Bicategory Pseudofunctor.StrongTrans in
/-- Uniqueness of the marked cotangent representation after any change of parameter stack. -/
theorem isMarkedCotangentRepresentationAlong_unique
    {X : StackInGroupoids.{u}} (b₀ : X.toSchPseudofunctor ⟶ markedCurveStack n)
    {L₁ L₂ : StackFiniteLocallyFreeModule X}
    (h₁ : IsMarkedCotangentRepresentationAlong i b₀ L₁)
    (h₂ : IsMarkedCotangentRepresentationAlong i b₀ L₂) :
    Nonempty (L₁.carrier ≅ L₂.carrier) := by
  let obj {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
      X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
  let sections₁ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L₁.carrier.val.obj (op (obj x)))
  let sections₂ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L₂.carrier.val.obj (op (obj x)))
  obtain ⟨e₁, he₁⟩ := (isMarkedCotangentRepresentationAlong_iff i b₀).mp h₁
  obtain ⟨e₂, he₂⟩ := (isMarkedCotangentRepresentationAlong_iff i b₀).mp h₂
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  -- Step 1: Naturality in the coefficient module `N` for fixed `(R, x)`.
  have hnatN : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) {N P : ModuleCat.{u} R}
      (φ : N ⟶ P) (ω₁ : sections₁ x ⟶ N) (ω₂ : sections₂ x ⟶ N),
      e₁ R x N ω₁ = e₂ R x N ω₂ →
      e₁ R x P (ω₁ ≫ φ) = e₂ R x P (ω₂ ≫ φ) := by
    intro R x N P φ ω₁ ω₂ hEq
    let g : TrivSqZeroExt R N →+* TrivSqZeroExt R P := (TrivSqZeroExt.map φ.hom).toRingHom
    have hgl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (𝟙 R r) := fun r =>
      TrivSqZeroExt.map_inl φ.hom r
    have hgr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0 := fun s => by
      simp [g]
    have h1 := he₁ (𝟙 R) x x (𝟙 (obj x)) (by simp [obj]) N P g hgl hgr ω₁ (ω₁ ≫ φ) (fun a => by
      have hid : L₁.carrier.val.map (𝟙 (obj x)).op a = a := by
        rw [op_id]
        exact congrArg (fun m => m.hom a) (L₁.carrier.val.map_id (op (obj x)))
      rw [hid]
      simp [g])
    have h2 := he₂ (𝟙 R) x x (𝟙 (obj x)) (by simp [obj]) N P g hgl hgr ω₂ (ω₂ ≫ φ) (fun a => by
      have hid : L₂.carrier.val.map (𝟙 (obj x)).op a = a := by
        rw [op_id]
        exact congrArg (fun m => m.hom a) (L₂.carrier.val.map_id (op (obj x)))
      rw [hid]
      simp [g])
    apply markedCurveInfinitesimalLifts_arrow_injective i _ _
      ((Pseudofunctor.CoGrothendieck.map b₀).map (𝟙 (obj x))) P
    erw [h1, h2, hEq]
  let Φ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (N : ModuleCat.{u} R) :
      (sections₁ x ⟶ N) ≃ (sections₂ x ⟶ N) :=
    (e₁ R x N).trans (e₂ R x N).symm
  let uR (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : sections₂ x ⟶ sections₁ x :=
    Φ R x (sections₁ x) (𝟙 (sections₁ x))
  let vR (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : sections₁ x ⟶ sections₂ x :=
    (Φ R x (sections₂ x)).symm (𝟙 (sections₂ x))
  have hΦ_eq : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (N : ModuleCat.{u} R)
      (ω₁ : sections₁ x ⟶ N),
      e₂ R x N (uR R x ≫ ω₁) = e₁ R x N ω₁ := by
    intro R x N ω₁
    have h0 : e₁ R x (sections₁ x) (𝟙 (sections₁ x)) = e₂ R x (sections₁ x) (uR R x) :=
      ((e₂ R x (sections₁ x)).apply_symm_apply _).symm
    have hstep := hnatN R x ω₁ (𝟙 (sections₁ x)) (uR R x) h0
    rw [Category.id_comp] at hstep
    exact hstep.symm
  have hΦsymm_eq : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (N : ModuleCat.{u} R)
      (ω₂ : sections₂ x ⟶ N),
      e₁ R x N (vR R x ≫ ω₂) = e₂ R x N ω₂ := by
    intro R x N ω₂
    have h0 : e₁ R x (sections₂ x) (vR R x) = e₂ R x (sections₂ x) (𝟙 (sections₂ x)) :=
      (e₁ R x (sections₂ x)).apply_symm_apply _
    have hstep := hnatN R x ω₂ (vR R x) (𝟙 (sections₂ x)) h0
    rw [Category.id_comp] at hstep
    exact hstep
  have huv : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      uR R x ≫ vR R x = 𝟙 (sections₂ x) := by
    intro R x
    apply (e₂ R x (sections₂ x)).injective
    rw [hΦ_eq]
    have h0 := hΦsymm_eq R x (sections₂ x) (𝟙 (sections₂ x))
    rw [Category.comp_id] at h0
    exact h0
  have hvu : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      vR R x ≫ uR R x = 𝟙 (sections₁ x) := by
    intro R x
    apply (e₁ R x (sections₁ x)).injective
    rw [hΦsymm_eq]
    have h0 := hΦ_eq R x (sections₁ x) (𝟙 (sections₁ x))
    rw [Category.comp_id] at h0
    exact h0
  -- Step 2: Naturality in any affine arrow `t : obj x ⟶ obj y`.
  have hnat_aff : ∀ {R A : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩) (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (t : obj x ⟶ obj y) (b : L₂.carrier.val.obj (op (obj y))),
      uR A x (L₂.carrier.val.map t.op b) = L₁.carrier.val.map t.op (uR R y b) := by
    intro R A x y t b
    let f : R ⟶ A := Spec.preimage t.base
    have ht : t.base = Spec.map f := (Spec.map_preimage t.base).symm
    have hΓf : ∀ r : R, (Scheme.Γ.map t.base.op).hom ((Scheme.ΓSpecIso R).inv.hom r) =
        (Scheme.ΓSpecIso A).inv.hom (f r) := by
      intro r
      have hnat := Scheme.ΓSpecIso_inv_naturality f
      have h1 : (f ≫ (Scheme.ΓSpecIso A).inv).hom r =
          ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom r :=
        congrArg (fun m => m.hom r) hnat
      rw [← ht] at h1
      exact h1.symm
    let N : ModuleCat.{u} R := sections₁ y
    let P : ModuleCat.{u} A := sections₁ x
    let map₁ : N → P := fun s => L₁.carrier.val.map t.op s
    have hmap₁_zero : map₁ 0 = 0 := map_zero (L₁.carrier.val.map t.op).hom
    have hmap₁_add : ∀ s₁ s₂ : N, map₁ (s₁ + s₂) = map₁ s₁ + map₁ s₂ :=
      fun s₁ s₂ => map_add (L₁.carrier.val.map t.op).hom s₁ s₂
    have hmap₁_smul : ∀ (r : R) (s : N), map₁ (r • s) = f r • map₁ s := by
      intro r s
      have h1 := (L₁.carrier.val.map t.op).hom.map_smul ((Scheme.ΓSpecIso R).inv.hom r) s
      change map₁ ((Scheme.ΓSpecIso R).inv.hom r • s) =
        (Scheme.ΓSpecIso A).inv.hom (f r) • map₁ s
      have h1' : map₁ ((Scheme.ΓSpecIso R).inv.hom r • s) =
          (Scheme.Γ.map t.base.op).hom ((Scheme.ΓSpecIso R).inv.hom r) • map₁ s := h1
      rw [h1', hΓf r]
    let g : TrivSqZeroExt R N →+* TrivSqZeroExt A P :=
      { toFun := fun z => TrivSqZeroExt.inl (f z.fst) + TrivSqZeroExt.inr (map₁ z.snd)
        map_one' := by
          apply TrivSqZeroExt.ext
          · simp
          · simp [hmap₁_zero]
        map_mul' := fun z₁ z₂ => by
          apply TrivSqZeroExt.ext
          · simp
          · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, hmap₁_add]
            change map₁ (z₁.fst • z₂.snd) + map₁ (z₂.fst • z₁.snd) =
              f z₁.fst • map₁ z₂.snd + f z₂.fst • map₁ z₁.snd
            rw [hmap₁_smul, hmap₁_smul]
        map_zero' := by
          apply TrivSqZeroExt.ext
          · simp
          · simp [hmap₁_zero]
        map_add' := fun z₁ z₂ => by
          apply TrivSqZeroExt.ext
          · simp
          · simp [hmap₁_add] }
    have hgl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r) := fun r => by
      apply TrivSqZeroExt.ext
      · simp [g]
      · simp [g, hmap₁_zero]
    have hgr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0 := fun s => by
      simp [g]
    have hgr_snd : ∀ s, (g (TrivSqZeroExt.inr s)).snd = map₁ s := fun s => by
      simp [g]
    -- Construct `ω₂' : sections₂ x ⟶ P` via base change of `L₂.carrier.val.map t.op`.
    let : Algebra Γ(Spec R, ⊤) Γ(Spec A, ⊤) := (Scheme.Γ.map t.base.op).hom.toAlgebra
    let : Module Γ(Spec R, ⊤) (L₂.carrier.val.obj (op (obj x))) :=
      Module.compHom (L₂.carrier.val.obj (op (obj x))) (Scheme.Γ.map t.base.op).hom
    have : IsScalarTower Γ(Spec R, ⊤) Γ(Spec A, ⊤) (L₂.carrier.val.obj (op (obj x))) :=
      IsScalarTower.of_compHom _ _ _
    let : Module Γ(Spec R, ⊤) (L₁.carrier.val.obj (op (obj x))) :=
      Module.compHom (L₁.carrier.val.obj (op (obj x))) (Scheme.Γ.map t.base.op).hom
    have : IsScalarTower Γ(Spec R, ⊤) Γ(Spec A, ⊤) (L₁.carrier.val.obj (op (obj x))) :=
      IsScalarTower.of_compHom _ _ _
    have hbc := stackFiniteLocallyFree_carrier_map_isBaseChange L₂ t
    let ψ_base : L₂.carrier.val.obj (op (obj y)) →ₗ[Γ(Spec R, ⊤)] L₁.carrier.val.obj (op (obj x)) :=
      { toFun := fun s => L₁.carrier.val.map t.op (uR R y s)
        map_add' := fun s₁ s₂ => by
          rw [map_add (uR R y).hom, map_add (L₁.carrier.val.map t.op).hom]
        map_smul' := fun r s => by
          have hr : r = (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom r) :=
            (congrArg (fun m => m.hom r) (Scheme.ΓSpecIso R).hom_inv_id).symm
          have hu_smul : uR R y (r • s) = r • uR R y s := by
            conv_lhs => rw [hr]
            conv_rhs => rw [hr]
            exact (uR R y).hom.map_smul ((Scheme.ΓSpecIso R).hom.hom r) s
          rw [hu_smul]
          exact (L₁.carrier.val.map t.op).hom.map_smul r (uR R y s) }
    let liftLin := hbc.lift ψ_base
    let ω₂' : sections₂ x ⟶ P :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso A).inv.hom).map
        (ModuleCat.ofHom (X := L₂.carrier.val.obj (op (obj x)))
          (Y := L₁.carrier.val.obj (op (obj x))) liftLin)
    have hω₂'_eq : ∀ s : sections₂ y, ω₂' (L₂.carrier.val.map t.op s) = map₁ (uR R y s) :=
      fun s => LinearMap.congr_fun (hbc.lift_comp ψ_base) s
    have h1 := he₁ f x y t ht N P g hgl hgr (𝟙 N) (𝟙 P) (fun a => (hgr_snd a).symm)
    have h2 := he₂ f x y t ht N P g hgl hgr (uR R y) ω₂' (fun a => by
      rw [hgr_snd, hω₂'_eq])
    have h1_u : e₁ R y N (𝟙 N) = e₂ R y N (uR R y) := by
      have h0 := hΦ_eq R y N (𝟙 N)
      rw [Category.comp_id] at h0
      exact h0.symm
    have h2_u : e₁ A x P (𝟙 P) = e₂ A x P (uR A x) := by
      have h0 := hΦ_eq A x P (𝟙 P)
      rw [Category.comp_id] at h0
      exact h0.symm
    have hEq_lift : e₂ A x P ω₂' = e₂ A x P (uR A x) := by
      apply markedCurveInfinitesimalLifts_arrow_injective i _ _
        ((Pseudofunctor.CoGrothendieck.map b₀).map t) P
      erw [h2, ← h1_u, ← h1, h2_u]
      rfl
    have hω₂'_u : ω₂' = uR A x := (e₂ A x P).injective hEq_lift
    have hb := congrArg (fun m : sections₂ x ⟶ P => m (L₂.carrier.val.map t.op b)) hω₂'_u
    exact hb.symm.trans (hω₂'_eq b)
  -- Step 3: Lift `uR` to `Γ(Spec R, ⊤)`-linear isomorphisms and glue to `L₂.carrier ≅ L₁.carrier`.
  let uAff (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
      L₂.carrier.val.obj (op (obj x)) ≅ L₁.carrier.val.obj (op (obj x)) :=
    { hom := ModuleCat.ofHom
        { toFun := uR R x
          map_add' := (uR R x).hom.map_add
          map_smul' := fun r s => by
            have hr : r = (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom r) :=
              (congrArg (fun m => m.hom r) (Scheme.ΓSpecIso R).hom_inv_id).symm
            conv_lhs => rw [hr]
            conv_rhs => rw [hr]
            exact (uR R x).hom.map_smul ((Scheme.ΓSpecIso R).hom.hom r) s }
      inv := ModuleCat.ofHom
        { toFun := vR R x
          map_add' := (vR R x).hom.map_add
          map_smul' := fun r s => by
            have hr : r = (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom r) :=
              (congrArg (fun m => m.hom r) (Scheme.ΓSpecIso R).hom_inv_id).symm
            conv_lhs => rw [hr]
            conv_rhs => rw [hr]
            exact (vR R x).hom.map_smul ((Scheme.ΓSpecIso R).hom.hom r) s }
      hom_inv_id := by
        ext s
        exact congrArg (fun m : sections₂ x ⟶ sections₂ x => m s) (huv R x)
      inv_hom_id := by
        ext s
        exact congrArg (fun m : sections₁ x ⟶ sections₁ x => m s) (hvu R x) }
  obtain ⟨e⟩ := stackFiniteLocallyFree_carrier_iso_of_affine (X := X) (L₁ := L₁) (L₂ := L₂)
    uAff (fun {R A} x y t s => hnat_aff x y t s)
  exact ⟨e.symm⟩

/-- Any two Cartesian finite locally free modules on `markedCurveStack n` that represent the
marked cotangent line at marking `i` have isomorphic big fppf carriers. -/
theorem isPrestableMarkedCotangentRepresentation_unique
    {L₁ L₂ : StackFiniteLocallyFreeModule Curves}
    (h₁ : IsPrestableMarkedCotangentRepresentation i hG hS L₁)
    (h₂ : IsPrestableMarkedCotangentRepresentation i hG hS L₂) :
    Nonempty (L₁.carrier ≅ L₂.carrier) := by
  exact isMarkedCotangentRepresentationAlong_unique i _
    (isMarkedCotangentRepresentationAlong_id i hG hS h₁)
    (isMarkedCotangentRepresentationAlong_id i hG hS h₂)

end Uniqueness

end HodgeAtoms.Stack

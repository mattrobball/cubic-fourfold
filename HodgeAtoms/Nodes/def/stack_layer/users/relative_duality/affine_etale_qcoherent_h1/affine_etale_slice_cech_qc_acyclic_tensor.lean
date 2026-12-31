module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import StacksFrontier.AlgebraicGeometry.Topologies.AmbientTensorPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.qcoh_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_cech_qc_acyclic_charts

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct IsMulCommutative

namespace HodgeAtoms.Stack

universe u

local notation "Charts(" W ")" =>
  ObjectProperty.FullSubcategory (fun Z : Over W => IsAffineEtaleObject Z.left.left)
local notation "Γ₀(" B ")" => (AlgebraicGeometry.Scheme.Γ.obj (op B))

/-- Transport the tensor formula along a commuting square of ring isomorphisms. -/
private theorem chartTensorTransport {R S R' S' M N : Type*}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    [Algebra R S] [Algebra R' S'] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R' M] [Module R' N] [Module S' N] [IsScalarTower R' S' N]
    (σ : R ≃+* R') (τ : S ≃+* S')
    (hτ : ∀ r, τ (algebraMap R S r) = algebraMap R' S' (σ r))
    (hσ : ∀ (r : R) (x : M), r • x = σ r • x)
    (f : M →ₗ[R'] N) (hf : IsBaseChange S' f) :
    ∃ E : (S ⊗[R] M) ≃+ N, ∀ s x, E (s ⊗ₜ[R] x) = τ s • f x := by
  let _ : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  let _ : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv_symm σ
  let e₁ : LinearEquiv σ.toRingHom (σ' := σ.symm.toRingHom) S S' :=
    { τ.toAddEquiv with
      map_smul' := fun r s => by
        show τ (r • s) = σ r • τ s
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, hτ] }
  let e₂ : LinearEquiv σ.toRingHom (σ' := σ.symm.toRingHom) M M :=
    { AddEquiv.refl M with map_smul' := hσ }
  exact ⟨(TensorProduct.congr e₁ e₂).toAddEquiv.trans hf.equiv.toAddEquiv,
    fun s x => hf.equiv_tmul (τ s) x⟩

/-- In scheme coordinates, the inverse section identifications respect restriction. -/
private theorem chartSectionsMap {X : SchPseudofunctor.{u}}
    {V U : AlgebraicSpaceEtaleObject X} {A B : Scheme.{u}}
    (e : V.V ≅ AlgSpace.ofScheme.obj A) (d : U.V ≅ AlgSpace.ofScheme.obj B)
    (f : V ⟶ U) (g : A ⟶ B)
    (h : f.φ ≫ d.hom = e.hom ≫ AlgSpace.ofScheme.map g)
    (s : Γ₀(B)) :
    (assocSecS_structureSheafEquivOfIso X V e).symm (g.appTop.hom s) =
      (structureSheaf X).obj.map f.op ((assocSecS_structureSheafEquivOfIso X U d).symm s) := by
  apply (RingEquiv.symm_apply_eq _).mpr
  have hnat := assocSecS_structureSheafEquiv_natural X e d f
    ((assocSecS_structureSheafEquivOfIso X U d).symm s)
  rw [affineChartMap_eq e d f g h] at hnat
  exact (congrArg g.appTop.hom ((assocSecS_structureSheafEquivOfIso X U d).apply_symm_apply s)).symm.trans hnat.symm

/-- The base change equivalence at one chart, in the coordinates used by the
Amitsur coefficient functor (whose scalar ring is universe lifted). -/
private theorem chartTensorComponent {X : SchPseudofunctor.{u}}
    {U : AlgebraicSpaceEtaleObject X} {W : Over U}
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (hW : IsAffineEtaleObject W.left) (hF : Nonempty (F.over W).Presentation)
    {B : Scheme.{u}} (d : W.left.V ≅ AlgSpace.ofScheme.obj B)
    (Z : Charts(W)) (Y : Over B) (e : Z.obj.left.left.V ≅ AlgSpace.ofScheme.obj Y.left)
    (h : Z.obj.hom.left.φ ≫ d.hom = e.hom ≫ AlgSpace.ofScheme.map Y.hom) :
    let _ : Module Γ₀(B) (F.val.obj (op W)) :=
      Module.compHom (R := ((structureSheaf X).over U).obj.obj (op W)) _
        (assocSecS_structureSheafEquivOfIso X W.left d).symm.toRingHom
    ∃ E : (((Stacks.AlgebraicGeometry.overGammaAlg B).obj (op (Y)) : Type u) ⊗[ULift.{u} Γ₀(B)] (F.val.obj (op W))) ≃+ F.val.obj (op Z.obj.left),
      ∀ (s : ((Stacks.AlgebraicGeometry.overGammaAlg B).obj (op Y) : Type u)) x,
        E (s ⊗ₜ[ULift.{u} Γ₀(B)] x) =
        (show ((structureSheaf X).over U).obj.obj (op Z.obj.left) from
          (assocSecS_structureSheafEquivOfIso X Z.obj.left.left e).symm s) •
          (show F.val.obj (op Z.obj.left) from F.val.map Z.obj.hom.op x) := by
  let O := (structureSheaf X).over U
  let _ : IsMulCommutative (O.obj.obj (op W)) := assocSec_sectionsCommutative X W
  let _ : IsMulCommutative (O.obj.obj (op Z.obj.left)) :=
    assocSec_sectionsCommutative X Z.obj.left
  let _ : Algebra (O.obj.obj (op W)) (O.obj.obj (op Z.obj.left)) :=
    (O.obj.map Z.obj.hom.op).hom.toAlgebra
  let _ : Module (O.obj.obj (op W)) (F.val.obj (op Z.obj.left)) :=
    Module.compHom _ (O.obj.map Z.obj.hom.op).hom
  have tower : IsScalarTower (O.obj.obj (op W)) (O.obj.obj (op Z.obj.left))
      (F.val.obj (op Z.obj.left)) := ⟨fun _ _ _ => mul_smul _ _ _⟩
  let σ : Γ₀(B) ≃+* O.obj.obj (op W) := (assocSecS_structureSheafEquivOfIso X W.left d).symm
  let τ : ((Stacks.AlgebraicGeometry.overGammaAlg B).obj (op (Y)) : Type u) ≃+* O.obj.obj (op Z.obj.left) :=
    (assocSecS_structureSheafEquivOfIso X Z.obj.left.left e).symm
  let _ : Module Γ₀(B) (F.val.obj (op W)) := Module.compHom _ σ.toRingHom
  let f : F.val.obj (op W) →ₗ[O.obj.obj (op W)] F.val.obj (op Z.obj.left) :=
    (F.val.map Z.obj.hom.op).hom
  have hf : IsBaseChange (O.obj.obj (op Z.obj.left)) f :=
    @affineSlice_presentedSections_isBaseChange X U W Z.obj.left Z.obj.hom hW Z.property F hF
      _ _ tower
  exact chartTensorTransport (M := F.val.obj (op W)) (N := F.val.obj (op Z.obj.left))
    (ULift.ringEquiv.trans σ : ULift.{u} Γ₀(B) ≃+* _) τ
    (fun r => chartSectionsMap e d Z.obj.hom.left Y.hom h r.down) (fun _ _ => rfl) f hf

/-- The sectionwise base change formulas assemble into a presheaf isomorphism. -/
theorem affineChartTensorIso {X : SchPseudofunctor.{u}}
    {U : AlgebraicSpaceEtaleObject X} {W : Over U}
    (F : SheafOfModules.{u + 1} ((structureSheaf X).over U))
    (hW : IsAffineEtaleObject W.left) (hF : Nonempty (F.over W).Presentation)
    {B : Scheme.{u}} (Φ : Charts(W) ⥤ Over B)
    (e : ∀ Z : Charts(W), Z.obj.left.left.V ≅ AlgSpace.ofScheme.obj (Φ.obj Z).left)
    (d : W.left.V ≅ AlgSpace.ofScheme.obj B)
    (hd : ∀ Z, Z.obj.hom.left.φ ≫ d.hom = (e Z).hom ≫ AlgSpace.ofScheme.map (Φ.obj Z).hom)
    (he : ∀ {Y Z : Charts(W)} (f : Y ⟶ Z),
      f.hom.left.left.φ ≫ (e Z).hom = (e Y).hom ≫ AlgSpace.ofScheme.map (Φ.map f).left) :
    ∃ inst : Module Γ₀(B) (F.val.obj (op W)),
      letI := inst
      Nonempty (Φ.op ⋙ Stacks.AlgebraicGeometry.overTensorPresheaf B (F.val.obj (op W)) ≅
        (ObjectProperty.ι (fun Z : Over W => IsAffineEtaleObject Z.left.left) ⋙
          Over.forget W).op ⋙ ((SheafOfModules.toSheaf _).obj F).obj) := by
  let m : Module Γ₀(B) (F.val.obj (op W)) :=
    Module.compHom (R := ((structureSheaf X).over U).obj.obj (op W)) _
        (assocSecS_structureSheafEquivOfIso X W.left d).symm.toRingHom
  let P := Φ.op ⋙ Stacks.AlgebraicGeometry.overTensorPresheaf B (F.val.obj (op W))
  let Q := (ObjectProperty.ι (fun Z : Over W => IsAffineEtaleObject Z.left.left) ⋙
    Over.forget W).op ⋙ ((SheafOfModules.toSheaf _).obj F).obj
  choose E hE using fun Z => chartTensorComponent F hW hF d Z (Φ.obj Z) (e Z) (hd Z)
  let τ (Z : Charts(W)ᵒᵖ) : P.obj Z ≅ Q.obj Z := AddEquiv.toAddCommGrpIso (E Z.unop)
  refine ⟨m, ⟨NatIso.ofComponents (F := P) (G := Q) τ ?_⟩⟩
  intro Z Y f
  apply ConcreteCategory.hom_ext
  intro t
  let L := (P.map f ≫ (τ Y).hom).hom
  let R := ((τ Z).hom ≫ Q.map f).hom
  change L t = R t
  change ((Stacks.AlgebraicGeometry.overGammaAlg B).obj (op (Φ.obj Z.unop)) : Type u)
    ⊗[ULift.{u} Γ₀(B)] (F.val.obj (op W)) at t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (map_add L x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add R x y).symm)
  | tmul s x =>
    let g := (Φ.map f.unop).left
    refine (hE Y.unop (g.appTop.hom s) x).trans ?_
    refine Eq.trans ?_ (congrArg (fun v : F.val.obj (op Z.unop.obj.left) =>
      (F.val.map f.unop.hom.left.op v : F.val.obj (op Y.unop.obj.left)))
      (hE Z.unop s x)).symm
    refine Eq.trans ?_ (F.val.map_smul f.unop.hom.left.op
      ((assocSecS_structureSheafEquivOfIso X Z.unop.obj.left.left (e Z.unop)).symm s)
      (F.val.map Z.unop.obj.hom.op x)).symm
    have hs := chartSectionsMap (e Y.unop) (e Z.unop) f.unop.hom.left.left g (he f.unop) s
    have hx : F.val.map Y.unop.obj.hom.op x =
        F.val.map f.unop.hom.left.op (F.val.map Z.unop.obj.hom.op x) := by
      exact (congrArg (fun a : Y.unop.obj.left ⟶ W =>
        (F.val.map a.op x : F.val.obj (op Y.unop.obj.left))) f.unop.hom.w.symm).trans
          (F.val.map_comp_apply Z.unop.obj.hom.op f.unop.hom.left.op x)
    exact congrArg₂ (fun (r : ((structureSheaf X).over U).obj.obj (op Y.unop.obj.left))
      (y : F.val.obj (op Y.unop.obj.left)) => r • y) hs hx

end HodgeAtoms.Stack
